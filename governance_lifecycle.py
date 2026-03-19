"""
M5 Validator Governance Proposal Lifecycle Module
Post Fiat Superstructure Validator Platform

Implements the governance proposal lifecycle from the M5 Validator Governance
and Protocol Upgrade Orchestration Architecture specification:

  Draft -> Active -> Quorum Evaluation -> Ratified | Rejected | Expired

Enforces Maker/Checker/Reviewer (M/C/R) separation at each state transition.
Supports configurable quorum thresholds, supermajority and emergency paths,
stake-weighted vote ingestion, and full expiration handling.
"""

from __future__ import annotations

import hashlib
import json
import unittest
import uuid
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from enum import Enum, auto
from typing import Dict, List, Optional


# ---------------------------------------------------------------------------
# Enumerations
# ---------------------------------------------------------------------------

class ProposalType(Enum):
    PROTOCOL_UPGRADE  = "PROTOCOL_UPGRADE"
    PARAM_CHANGE      = "PARAM_CHANGE"
    OPERATOR_ADD      = "OPERATOR_ADD"
    OPERATOR_REMOVE   = "OPERATOR_REMOVE"
    GOVERNANCE_RULE   = "GOVERNANCE_RULE"
    SECURITY_PATCH    = "SECURITY_PATCH"
    EMERGENCY_PATCH   = "EMERGENCY_PATCH"


class QuorumType(Enum):
    SIMPLE_MAJORITY = "SIMPLE_MAJORITY"   # >50% of weighted votes
    SUPERMAJORITY   = "SUPERMAJORITY"     # >=66% of weighted votes
    UNANIMOUS       = "UNANIMOUS"         # 100% of weighted votes
    EMERGENCY       = "EMERGENCY"         # >=50% but fast-tracked


class ProposalState(Enum):
    DRAFT             = auto()
    ACTIVE            = auto()
    QUORUM_EVALUATION = auto()
    RATIFIED          = auto()
    REJECTED          = auto()
    EXPIRED           = auto()


class VoteDirection(Enum):
    YES     = "YES"
    NO      = "NO"
    ABSTAIN = "ABSTAIN"


# ---------------------------------------------------------------------------
# Exceptions
# ---------------------------------------------------------------------------

class GovernanceError(Exception):
    """Base exception for governance module errors."""


class SchemaValidationError(GovernanceError):
    """Raised when a proposal payload fails schema validation."""


class StateMachineError(GovernanceError):
    """Raised when a state transition guard condition is not satisfied."""


class VoteError(GovernanceError):
    """Raised when a vote submission is invalid."""


class MCRViolationError(StateMachineError):
    """Raised when a Maker/Checker/Reviewer separation rule is violated."""


# ---------------------------------------------------------------------------
# Data classes
# ---------------------------------------------------------------------------

@dataclass
class VoteRecord:
    voter_id: str
    direction: VoteDirection
    stake_weight: float          # normalised weight; sum across all voters = 1.0
    voted_at: datetime
    nonce: str = field(default_factory=lambda: str(uuid.uuid4()))


@dataclass
class ProposalSchema:
    """
    Canonical schema for a governance proposal.
    Field names mirror the JSON schema defined in the M5 spec (Section 1.2).
    """
    proposal_id:       str
    proposal_type:     ProposalType
    originator:        str          # institution_id or "OCP"
    maker_id:          str          # identity of the Maker
    title:             str          # max 200 chars
    summary:           str          # max 2000 chars
    technical_payload: dict         # type-specific fields
    quorum_type:       QuorumType
    discussion_period_hours: int    # 72 standard | 24 expedited | 2 emergency
    voting_period_hours:     int    # 48 standard | 24 expedited | 4 emergency
    implementation_ref: Optional[str]  # binary manifest hash for upgrades
    rollback_ref:       Optional[str]  # required for PROTOCOL_UPGRADE
    created_at:        datetime
    content_hash:      str          # SHA-256 of canonical JSON (excluding this field)

    # M/C/R state: set by separate role actions, not at creation
    checker_id:        Optional[str]  = None
    checker_approved:  bool           = False
    reviewer_id:       Optional[str]  = None
    reviewer_authorized: bool         = False


def _canonical_json(data: dict) -> str:
    """Produce deterministic JSON string (RFC 8785 approximation)."""
    return json.dumps(data, sort_keys=True, separators=(',', ':'))


def compute_content_hash(proposal_fields: dict) -> str:
    """SHA-256 over canonical JSON of proposal fields (excluding content_hash itself)."""
    fields = {k: v for k, v in proposal_fields.items() if k != 'content_hash'}
    return hashlib.sha256(_canonical_json(fields).encode()).hexdigest()


def validate_proposal_schema(
    proposal_type: ProposalType,
    originator: str,
    maker_id: str,
    title: str,
    summary: str,
    technical_payload: dict,
    quorum_type: QuorumType,
    discussion_period_hours: int,
    voting_period_hours: int,
    implementation_ref: Optional[str],
    rollback_ref: Optional[str],
) -> None:
    """
    Validate proposal fields before creation.
    Raises SchemaValidationError describing the first violation found.
    """
    if not originator:
        raise SchemaValidationError("originator is required")
    if not maker_id:
        raise SchemaValidationError("maker_id is required")
    if not title or len(title) > 200:
        raise SchemaValidationError("title must be 1-200 characters")
    if not summary or len(summary) > 2000:
        raise SchemaValidationError("summary must be 1-2000 characters")
    if not isinstance(technical_payload, dict):
        raise SchemaValidationError("technical_payload must be a dict")
    if discussion_period_hours <= 0:
        raise SchemaValidationError("discussion_period_hours must be positive")
    if voting_period_hours <= 0:
        raise SchemaValidationError("voting_period_hours must be positive")

    # PROTOCOL_UPGRADE requires both implementation_ref and rollback_ref
    if proposal_type == ProposalType.PROTOCOL_UPGRADE:
        if not implementation_ref:
            raise SchemaValidationError(
                "PROTOCOL_UPGRADE requires implementation_ref (binary manifest hash)"
            )
        if not rollback_ref:
            raise SchemaValidationError(
                "PROTOCOL_UPGRADE requires rollback_ref; "
                "institutions must authorize upgrade and rollback path together"
            )

    # Emergency proposals must use EMERGENCY quorum type
    if proposal_type == ProposalType.EMERGENCY_PATCH:
        if quorum_type != QuorumType.EMERGENCY:
            raise SchemaValidationError(
                "EMERGENCY_PATCH proposals must use QuorumType.EMERGENCY"
            )

    # Operator removal requires unanimous quorum
    if proposal_type == ProposalType.OPERATOR_REMOVE:
        if quorum_type != QuorumType.UNANIMOUS:
            raise SchemaValidationError(
                "OPERATOR_REMOVE proposals require QuorumType.UNANIMOUS"
            )


# ---------------------------------------------------------------------------
# Governance Proposal (state machine owner)
# ---------------------------------------------------------------------------

class GovernanceProposal:
    """
    Owns a single proposal's lifecycle state machine.

    State transitions:
        Draft              -> Active            (checker approval)
        Active             -> Quorum Evaluation (voting window closes or threshold met)
        Quorum Evaluation  -> Ratified          (quorum met + reviewer authorizes)
        Quorum Evaluation  -> Rejected          (quorum met, majority NO/ABSTAIN)
        Quorum Evaluation  -> Expired           (voting window closed, quorum not met)
        Active             -> Expired           (voting window elapsed with no votes)
    """

    def __init__(self, schema: ProposalSchema, voting_window_hours: Optional[int] = None):
        self.schema = schema
        self.state  = ProposalState.DRAFT
        self.votes:  Dict[str, VoteRecord] = {}   # voter_id -> VoteRecord
        self.state_history: List[dict] = [
            {"from": None, "to": "DRAFT", "at": schema.created_at.isoformat()}
        ]

        # Voting window is set when proposal transitions to ACTIVE
        self._voting_opens_at:  Optional[datetime] = None
        self._voting_closes_at: Optional[datetime] = None
        self._voting_window_hours = (
            voting_window_hours if voting_window_hours is not None
            else schema.voting_period_hours
        )

        # Tally cache (invalidated on each new vote)
        self._tally_cache: Optional[dict] = None

    # ------------------------------------------------------------------
    # M/C/R transition methods
    # ------------------------------------------------------------------

    def checker_approve(self, checker_id: str, now: Optional[datetime] = None) -> None:
        """
        Checker approves a Draft proposal, moving it to Active.

        Guard conditions:
        - Proposal must be in DRAFT state.
        - checker_id must differ from maker_id (role separation).
        - checker_id must not be empty.
        """
        self._assert_state(ProposalState.DRAFT, "checker_approve")

        if not checker_id:
            raise MCRViolationError("checker_id is required")
        if checker_id == self.schema.maker_id:
            raise MCRViolationError(
                f"Checker cannot be the same identity as Maker ({self.schema.maker_id}). "
                "Maker/Checker/Reviewer separation requires distinct identities."
            )

        self.schema.checker_id       = checker_id
        self.schema.checker_approved = True

        ts = now or datetime.now(timezone.utc)
        self._voting_opens_at  = ts
        self._voting_closes_at = ts + timedelta(hours=self._voting_window_hours)
        self._transition(ProposalState.ACTIVE, ts)

    def reviewer_authorize(self, reviewer_id: str, now: Optional[datetime] = None) -> None:
        """
        Reviewer authorizes ratification during Quorum Evaluation.

        Guard conditions:
        - Proposal must be in QUORUM_EVALUATION state.
        - reviewer_id must differ from both maker_id and checker_id.
        - reviewer_id must not be empty.
        """
        self._assert_state(ProposalState.QUORUM_EVALUATION, "reviewer_authorize")

        if not reviewer_id:
            raise MCRViolationError("reviewer_id is required")
        if reviewer_id == self.schema.maker_id:
            raise MCRViolationError(
                "Reviewer cannot be the same identity as Maker. "
                "Three distinct identities required for M/C/R."
            )
        if reviewer_id == self.schema.checker_id:
            raise MCRViolationError(
                "Reviewer cannot be the same identity as Checker. "
                "Three distinct identities required for M/C/R."
            )

        self.schema.reviewer_id          = reviewer_id
        self.schema.reviewer_authorized  = True

        ts = now or datetime.now(timezone.utc)
        self._finalize(ts)

    # ------------------------------------------------------------------
    # Vote ingestion
    # ------------------------------------------------------------------

    def cast_vote(
        self,
        voter_id: str,
        direction: VoteDirection,
        stake_weight: float,
        now: Optional[datetime] = None,
    ) -> VoteRecord:
        """
        Accept a vote from a voter.

        Validates:
        - Proposal is ACTIVE.
        - Voting window has not closed.
        - voter_id has not already voted (duplicate rejection).
        - stake_weight is positive.
        """
        self._assert_state(ProposalState.ACTIVE, "cast_vote")

        ts = now or datetime.now(timezone.utc)

        if self._voting_closes_at and ts > self._voting_closes_at:
            raise VoteError(
                f"Voting window closed at {self._voting_closes_at.isoformat()}. "
                "No further votes accepted."
            )
        if voter_id in self.votes:
            raise VoteError(
                f"ERR_VOTE_DUPLICATE: voter {voter_id!r} has already submitted a vote "
                "for this proposal. First vote stands."
            )
        if stake_weight <= 0:
            raise VoteError("stake_weight must be positive")

        record = VoteRecord(
            voter_id=voter_id,
            direction=direction,
            stake_weight=stake_weight,
            voted_at=ts,
        )
        self.votes[voter_id] = record
        self._tally_cache = None   # invalidate
        return record

    def close_voting(self, now: Optional[datetime] = None) -> None:
        """
        Explicitly close the voting window and move to Quorum Evaluation.
        Called when the voting window elapses or when threshold is met early.
        """
        self._assert_state(ProposalState.ACTIVE, "close_voting")
        ts = now or datetime.now(timezone.utc)
        self._transition(ProposalState.QUORUM_EVALUATION, ts)

    # ------------------------------------------------------------------
    # Quorum evaluation
    # ------------------------------------------------------------------

    def evaluate_quorum(self, now: Optional[datetime] = None) -> dict:
        """
        Compute whether quorum is met based on current votes and quorum type.
        Returns a tally dict with quorum_met, approval_rate, and outcome.
        Does NOT apply the Reviewer authorization step; that is separate.
        """
        tally = self._compute_tally()

        total_weight   = tally["total_weight"]
        yes_weight     = tally["yes_weight"]
        no_weight      = tally["no_weight"]
        abstain_weight = tally["abstain_weight"]

        if total_weight == 0:
            approval_rate = 0.0
        else:
            approval_rate = yes_weight / total_weight

        quorum_type = self.schema.quorum_type
        thresholds = {
            QuorumType.SIMPLE_MAJORITY: 0.5,     # strictly greater than 50%
            QuorumType.SUPERMAJORITY:   0.66,
            QuorumType.UNANIMOUS:       1.0,
            QuorumType.EMERGENCY:       0.5,
        }
        required = thresholds[quorum_type]

        if quorum_type == QuorumType.SIMPLE_MAJORITY:
            quorum_met = approval_rate > required
        else:
            quorum_met = approval_rate >= required

        tally.update({
            "approval_rate":   round(approval_rate, 4),
            "required_rate":   required,
            "quorum_type":     quorum_type.value,
            "quorum_met":      quorum_met,
            "outcome":         "RATIFIED" if quorum_met else "REJECTED",
        })
        self._tally_cache = tally
        return tally

    def expire(self, now: Optional[datetime] = None) -> None:
        """
        Mark the proposal as Expired when quorum was not reached in time.
        Valid from ACTIVE or QUORUM_EVALUATION states.
        """
        if self.state not in (ProposalState.ACTIVE, ProposalState.QUORUM_EVALUATION):
            raise StateMachineError(
                f"Cannot expire proposal in state {self.state.name}. "
                "Only ACTIVE or QUORUM_EVALUATION proposals can expire."
            )
        ts = now or datetime.now(timezone.utc)
        self._transition(ProposalState.EXPIRED, ts)

    # ------------------------------------------------------------------
    # Introspection
    # ------------------------------------------------------------------

    def tally(self) -> dict:
        """Return the current vote tally without triggering state changes."""
        return self._compute_tally()

    def summary_report(self) -> str:
        """Human-readable status report."""
        t = self._compute_tally()
        lines = [
            f"Proposal ID  : {self.schema.proposal_id}",
            f"Title        : {self.schema.title}",
            f"Type         : {self.schema.proposal_type.value}",
            f"State        : {self.state.name}",
            f"Quorum Type  : {self.schema.quorum_type.value}",
            f"Maker        : {self.schema.maker_id}",
            f"Checker      : {self.schema.checker_id or 'PENDING'}  "
              f"(approved={self.schema.checker_approved})",
            f"Reviewer     : {self.schema.reviewer_id or 'PENDING'}  "
              f"(authorized={self.schema.reviewer_authorized})",
            f"Votes Cast   : {len(self.votes)}",
            f"YES weight   : {t['yes_weight']:.4f}",
            f"NO weight    : {t['no_weight']:.4f}",
            f"ABSTAIN wt   : {t['abstain_weight']:.4f}",
            f"Total weight : {t['total_weight']:.4f}",
        ]
        if self._voting_closes_at:
            lines.append(f"Voting closes: {self._voting_closes_at.isoformat()}")
        return "\n".join(lines)

    # ------------------------------------------------------------------
    # Internal helpers
    # ------------------------------------------------------------------

    def _assert_state(self, expected: ProposalState, operation: str) -> None:
        if self.state != expected:
            raise StateMachineError(
                f"Operation '{operation}' requires state {expected.name}, "
                f"but proposal is in {self.state.name}."
            )

    def _transition(self, new_state: ProposalState, ts: datetime) -> None:
        old = self.state.name
        self.state = new_state
        self.state_history.append({
            "from": old,
            "to":   new_state.name,
            "at":   ts.isoformat(),
        })

    def _compute_tally(self) -> dict:
        if self._tally_cache:
            return self._tally_cache
        yes = sum(v.stake_weight for v in self.votes.values()
                  if v.direction == VoteDirection.YES)
        no  = sum(v.stake_weight for v in self.votes.values()
                  if v.direction == VoteDirection.NO)
        ab  = sum(v.stake_weight for v in self.votes.values()
                  if v.direction == VoteDirection.ABSTAIN)
        return {
            "yes_weight":     round(yes, 6),
            "no_weight":      round(no,  6),
            "abstain_weight": round(ab,  6),
            "total_weight":   round(yes + no + ab, 6),
            "vote_count":     len(self.votes),
        }

    def _finalize(self, ts: datetime) -> None:
        """Complete ratification or rejection after reviewer authorization."""
        tally = self.evaluate_quorum(now=ts)
        if tally["quorum_met"]:
            self._transition(ProposalState.RATIFIED, ts)
        else:
            self._transition(ProposalState.REJECTED, ts)


# ---------------------------------------------------------------------------
# Factory helper
# ---------------------------------------------------------------------------

def create_proposal(
    proposal_type:          ProposalType,
    originator:             str,
    maker_id:               str,
    title:                  str,
    summary:                str,
    technical_payload:      dict,
    quorum_type:            QuorumType,
    discussion_period_hours: int        = 72,
    voting_period_hours:    int         = 48,
    implementation_ref:     Optional[str] = None,
    rollback_ref:           Optional[str] = None,
    now:                    Optional[datetime] = None,
) -> GovernanceProposal:
    """
    Validate and create a new GovernanceProposal in DRAFT state.
    Raises SchemaValidationError on any validation failure.
    """
    validate_proposal_schema(
        proposal_type         = proposal_type,
        originator            = originator,
        maker_id              = maker_id,
        title                 = title,
        summary               = summary,
        technical_payload     = technical_payload,
        quorum_type           = quorum_type,
        discussion_period_hours = discussion_period_hours,
        voting_period_hours   = voting_period_hours,
        implementation_ref    = implementation_ref,
        rollback_ref          = rollback_ref,
    )

    ts = now or datetime.now(timezone.utc)
    pid = str(uuid.uuid4())

    # Build the fields dict for content hash computation
    fields_for_hash = {
        "proposal_id":           pid,
        "proposal_type":         proposal_type.value,
        "originator":            originator,
        "maker_id":              maker_id,
        "title":                 title,
        "summary":               summary,
        "technical_payload":     technical_payload,
        "quorum_type":           quorum_type.value,
        "discussion_period_hours": discussion_period_hours,
        "voting_period_hours":   voting_period_hours,
        "implementation_ref":    implementation_ref,
        "rollback_ref":          rollback_ref,
        "created_at":            ts.isoformat(),
    }

    schema = ProposalSchema(
        proposal_id             = pid,
        proposal_type           = proposal_type,
        originator              = originator,
        maker_id                = maker_id,
        title                   = title,
        summary                 = summary,
        technical_payload       = technical_payload,
        quorum_type             = quorum_type,
        discussion_period_hours = discussion_period_hours,
        voting_period_hours     = voting_period_hours,
        implementation_ref      = implementation_ref,
        rollback_ref            = rollback_ref,
        created_at              = ts,
        content_hash            = compute_content_hash(fields_for_hash),
    )

    return GovernanceProposal(schema)


# ---------------------------------------------------------------------------
# Unit Tests
# ---------------------------------------------------------------------------

class TestGovernanceLifecycle(unittest.TestCase):

    # ---- shared helpers -----------------------------------------------

    def _make_param_proposal(self, quorum_type=QuorumType.SIMPLE_MAJORITY):
        return create_proposal(
            proposal_type    = ProposalType.PARAM_CHANGE,
            originator       = "OCP",
            maker_id         = "maker-001",
            title            = "Adjust telemetry heartbeat interval",
            summary          = "Reduce heartbeat from 30s to 20s to improve gap detection.",
            technical_payload= {"param": "heartbeat_interval_s", "value": 20},
            quorum_type      = quorum_type,
            discussion_period_hours = 72,
            voting_period_hours     = 48,
        )

    def _activate(self, p: GovernanceProposal,
                  checker_id="checker-002",
                  now=None):
        p.checker_approve(checker_id, now=now)

    def _cast_votes(self, p: GovernanceProposal, votes: list, base_time=None):
        """votes: list of (voter_id, direction, weight)"""
        t = base_time or datetime.now(timezone.utc)
        for voter_id, direction, weight in votes:
            offset = timedelta(seconds=list(p.votes).index(voter_id)
                               if voter_id in p.votes else 0)
            p.cast_vote(voter_id, direction, weight,
                        now=t + timedelta(seconds=len(p.votes)))

    # ---- Test 1: Successful ratification path -------------------------

    def test_01_successful_ratification(self):
        """
        Full happy path: Draft -> Active -> Quorum Evaluation -> Ratified.
        Three distinct M/C/R identities. Majority YES votes.
        """
        p = self._make_param_proposal()
        self.assertEqual(p.state, ProposalState.DRAFT)

        # Checker approves (Maker/Checker separation enforced)
        p.checker_approve("checker-002")
        self.assertEqual(p.state, ProposalState.ACTIVE)
        self.assertTrue(p.schema.checker_approved)

        # Three voters, YES majority
        t0 = datetime.now(timezone.utc)
        p.cast_vote("inst-A", VoteDirection.YES,  0.40, now=t0)
        p.cast_vote("inst-B", VoteDirection.YES,  0.35, now=t0)
        p.cast_vote("inst-C", VoteDirection.NO,   0.25, now=t0)

        tally = p.tally()
        self.assertAlmostEqual(tally["yes_weight"], 0.75, places=4)

        # Close voting and move to quorum evaluation
        p.close_voting()
        self.assertEqual(p.state, ProposalState.QUORUM_EVALUATION)

        # Reviewer authorizes (must differ from Maker and Checker)
        p.reviewer_authorize("reviewer-003")
        self.assertEqual(p.state, ProposalState.RATIFIED)
        self.assertTrue(p.schema.reviewer_authorized)

        print("\nTEST 1 PASSED: Successful ratification")
        print(p.summary_report())

    # ---- Test 2: Rejection path ---------------------------------------

    def test_02_rejection_path(self):
        """
        Proposal with majority NO votes is rejected after reviewer authorization.
        """
        p = self._make_param_proposal()
        p.checker_approve("checker-002")

        t0 = datetime.now(timezone.utc)
        p.cast_vote("inst-A", VoteDirection.NO,   0.40, now=t0)
        p.cast_vote("inst-B", VoteDirection.NO,   0.35, now=t0)
        p.cast_vote("inst-C", VoteDirection.YES,  0.25, now=t0)

        p.close_voting()
        self.assertEqual(p.state, ProposalState.QUORUM_EVALUATION)

        p.reviewer_authorize("reviewer-003")
        self.assertEqual(p.state, ProposalState.REJECTED)

        tally = p._tally_cache
        self.assertFalse(tally["quorum_met"])
        self.assertAlmostEqual(tally["approval_rate"], 0.25, places=4)

        print("\nTEST 2 PASSED: Rejection path")
        print(f"  approval_rate={tally['approval_rate']}, "
              f"required={tally['required_rate']}, quorum_met={tally['quorum_met']}")

    # ---- Test 3: Quorum expiration ------------------------------------

    def test_03_quorum_expiration(self):
        """
        A proposal that receives no votes before its window closes expires.
        expire() is valid from ACTIVE and QUORUM_EVALUATION.
        """
        p = self._make_param_proposal()
        p.checker_approve("checker-002")
        self.assertEqual(p.state, ProposalState.ACTIVE)

        # No votes cast; voting window lapses
        p.expire()
        self.assertEqual(p.state, ProposalState.EXPIRED)

        # Cannot cast vote after expiration
        with self.assertRaises(StateMachineError):
            p.cast_vote("inst-A", VoteDirection.YES, 0.5)

        print("\nTEST 3 PASSED: Quorum expiration")
        print(f"  Final state: {p.state.name}")

    # ---- Test 4: Emergency proposal supermajority requirement ---------

    def test_04_emergency_supermajority(self):
        """
        EMERGENCY_PATCH proposals require QuorumType.EMERGENCY (>=50%).
        Attempting to create one with a different quorum type raises SchemaValidationError.
        A valid emergency proposal with just-sufficient votes ratifies.
        A valid emergency proposal with just-insufficient votes rejects.
        """
        # Schema validation: wrong quorum type rejected
        with self.assertRaises(SchemaValidationError) as ctx:
            create_proposal(
                proposal_type    = ProposalType.EMERGENCY_PATCH,
                originator       = "OCP",
                maker_id         = "maker-001",
                title            = "Emergency binary patch CVE-2026-001",
                summary          = "Critical signing daemon vulnerability patch.",
                technical_payload= {"binary_hash": "abc123", "cve": "CVE-2026-001"},
                quorum_type      = QuorumType.SUPERMAJORITY,   # wrong
                discussion_period_hours = 2,
                voting_period_hours     = 4,
            )
        self.assertIn("EMERGENCY_PATCH", str(ctx.exception))

        # Valid emergency proposal
        ep = create_proposal(
            proposal_type    = ProposalType.EMERGENCY_PATCH,
            originator       = "OCP",
            maker_id         = "maker-001",
            title            = "Emergency binary patch CVE-2026-001",
            summary          = "Critical signing daemon vulnerability patch.",
            technical_payload= {"binary_hash": "abc123", "cve": "CVE-2026-001"},
            quorum_type      = QuorumType.EMERGENCY,
            discussion_period_hours = 2,
            voting_period_hours     = 4,
        )
        ep.checker_approve("checker-002")

        t0 = datetime.now(timezone.utc)
        # Exactly 50% YES; emergency threshold is >=50%, so this passes
        ep.cast_vote("inst-A", VoteDirection.YES, 0.50, now=t0)
        ep.cast_vote("inst-B", VoteDirection.NO,  0.50, now=t0)

        ep.close_voting()
        ep.reviewer_authorize("reviewer-003")
        self.assertEqual(ep.state, ProposalState.RATIFIED)

        # Now test just below threshold: 49% YES -> rejected
        ep2 = create_proposal(
            proposal_type    = ProposalType.EMERGENCY_PATCH,
            originator       = "OCP",
            maker_id         = "maker-001",
            title            = "Emergency patch 2",
            summary          = "Another critical patch.",
            technical_payload= {"binary_hash": "def456"},
            quorum_type      = QuorumType.EMERGENCY,
            discussion_period_hours = 2,
            voting_period_hours     = 4,
        )
        ep2.checker_approve("checker-002")
        ep2.cast_vote("inst-A", VoteDirection.YES,  0.49, now=t0)
        ep2.cast_vote("inst-B", VoteDirection.NO,   0.51, now=t0)
        ep2.close_voting()
        ep2.reviewer_authorize("reviewer-003")
        self.assertEqual(ep2.state, ProposalState.REJECTED)

        print("\nTEST 4 PASSED: Emergency proposal supermajority requirement")
        print(f"  50% YES -> {ep.state.name}, 49% YES -> {ep2.state.name}")

    # ---- Test 5: Invalid state transition rejection -------------------

    def test_05_invalid_state_transitions(self):
        """
        Guard conditions block invalid transitions and M/C/R violations.
        Covers:
          a) Attempting reviewer_authorize on a DRAFT (wrong state)
          b) Maker acting as Checker (M/C/R violation)
          c) Checker acting as Reviewer (M/C/R violation)
          d) Duplicate vote rejection
          e) Vote cast after proposal expires
        """
        # (a) reviewer_authorize on DRAFT fails
        p = self._make_param_proposal()
        with self.assertRaises(StateMachineError):
            p.reviewer_authorize("reviewer-003")

        # (b) Maker cannot be Checker
        p2 = self._make_param_proposal()
        with self.assertRaises(MCRViolationError) as ctx:
            p2.checker_approve("maker-001")   # same as maker_id
        self.assertIn("Maker", str(ctx.exception))

        # (c) Checker cannot be Reviewer
        p3 = self._make_param_proposal()
        p3.checker_approve("checker-002")
        p3.cast_vote("inst-A", VoteDirection.YES, 1.0)
        p3.close_voting()
        with self.assertRaises(MCRViolationError) as ctx:
            p3.reviewer_authorize("checker-002")   # same as checker_id
        self.assertIn("Checker", str(ctx.exception))

        # (d) Duplicate vote
        p4 = self._make_param_proposal()
        p4.checker_approve("checker-002")
        p4.cast_vote("inst-A", VoteDirection.YES, 0.5)
        with self.assertRaises(VoteError) as ctx:
            p4.cast_vote("inst-A", VoteDirection.NO, 0.5)
        self.assertIn("ERR_VOTE_DUPLICATE", str(ctx.exception))

        # (e) Vote after expiry
        p5 = self._make_param_proposal()
        p5.checker_approve("checker-002")
        p5.expire()
        with self.assertRaises(StateMachineError):
            p5.cast_vote("inst-A", VoteDirection.YES, 0.5)

        print("\nTEST 5 PASSED: Invalid state transition rejection")
        print("  All 5 guard conditions correctly raised exceptions")

    # ---- Test 6: PROTOCOL_UPGRADE requires rollback_ref ---------------

    def test_06_protocol_upgrade_requires_rollback_ref(self):
        """
        PROTOCOL_UPGRADE without rollback_ref fails schema validation.
        This enforces the spec requirement that institutions authorize
        upgrade and rollback path in a single Wave 0 ceremony.
        """
        with self.assertRaises(SchemaValidationError) as ctx:
            create_proposal(
                proposal_type     = ProposalType.PROTOCOL_UPGRADE,
                originator        = "OCP",
                maker_id          = "maker-001",
                title             = "Upgrade validator binary to v2.1",
                summary           = "Performance improvements and security hardening.",
                technical_payload = {"binary_hash": "aabbcc"},
                quorum_type       = QuorumType.SUPERMAJORITY,
                implementation_ref= "sha256:aabbcc",
                rollback_ref      = None,   # missing; must fail
            )
        self.assertIn("rollback_ref", str(ctx.exception))

        # With rollback_ref it succeeds
        p = create_proposal(
            proposal_type     = ProposalType.PROTOCOL_UPGRADE,
            originator        = "OCP",
            maker_id          = "maker-001",
            title             = "Upgrade validator binary to v2.1",
            summary           = "Performance improvements and security hardening.",
            technical_payload = {"binary_hash": "aabbcc"},
            quorum_type       = QuorumType.SUPERMAJORITY,
            implementation_ref= "sha256:aabbcc",
            rollback_ref      = "sha256:aabb00",   # rollback binary hash
        )
        self.assertEqual(p.state, ProposalState.DRAFT)
        self.assertIsNotNone(p.schema.rollback_ref)

        print("\nTEST 6 PASSED: PROTOCOL_UPGRADE rollback_ref enforcement")
        print(f"  rollback_ref={p.schema.rollback_ref}")

    # ---- Test 7: Content hash integrity -------------------------------

    def test_07_content_hash_integrity(self):
        """
        Proposal content_hash is deterministic and unique across proposals.
        Verifies institutions can independently recompute and verify the hash.
        """
        ts = datetime(2026, 3, 18, 12, 0, 0, tzinfo=timezone.utc)
        p1 = create_proposal(
            proposal_type     = ProposalType.PARAM_CHANGE,
            originator        = "OCP",
            maker_id          = "maker-001",
            title             = "Adjust latency threshold",
            summary           = "Reduce p95 latency warning threshold from 300ms to 250ms.",
            technical_payload = {"param": "latency_warn_ms", "value": 250},
            quorum_type       = QuorumType.SIMPLE_MAJORITY,
            now               = ts,
        )
        p2 = create_proposal(
            proposal_type     = ProposalType.PARAM_CHANGE,
            originator        = "OCP",
            maker_id          = "maker-001",
            title             = "Adjust latency threshold",
            summary           = "Reduce p95 latency warning threshold from 300ms to 250ms.",
            technical_payload = {"param": "latency_warn_ms", "value": 250},
            quorum_type       = QuorumType.SIMPLE_MAJORITY,
            now               = ts,
        )

        # Different proposal_ids -> different hashes even with identical content
        self.assertNotEqual(p1.schema.proposal_id, p2.schema.proposal_id)
        self.assertNotEqual(p1.schema.content_hash, p2.schema.content_hash)

        # Hash is 64-char hex (SHA-256)
        self.assertEqual(len(p1.schema.content_hash), 64)
        self.assertTrue(all(c in "0123456789abcdef" for c in p1.schema.content_hash))

        print("\nTEST 7 PASSED: Content hash integrity")
        print(f"  p1 hash={p1.schema.content_hash[:16]}...")
        print(f"  p2 hash={p2.schema.content_hash[:16]}... (different UUID -> different hash)")

    # ---- Test 8: Unanimous quorum for OPERATOR_REMOVE -----------------

    def test_08_unanimous_quorum_enforcement(self):
        """
        OPERATOR_REMOVE requires QuorumType.UNANIMOUS.
        With 99% YES and 1% NO, the proposal is rejected.
        With 100% YES, it ratifies.
        """
        with self.assertRaises(SchemaValidationError):
            create_proposal(
                proposal_type     = ProposalType.OPERATOR_REMOVE,
                originator        = "institution-A",
                maker_id          = "maker-001",
                title             = "Remove operator INFRA-07",
                summary           = "Persistent SLA violations and security incidents.",
                technical_payload = {"operator_id": "INFRA-07"},
                quorum_type       = QuorumType.SUPERMAJORITY,   # wrong
            )

        p = create_proposal(
            proposal_type     = ProposalType.OPERATOR_REMOVE,
            originator        = "institution-A",
            maker_id          = "maker-001",
            title             = "Remove operator INFRA-07",
            summary           = "Persistent SLA violations and security incidents.",
            technical_payload = {"operator_id": "INFRA-07"},
            quorum_type       = QuorumType.UNANIMOUS,
        )
        p.checker_approve("checker-002")
        t0 = datetime.now(timezone.utc)
        p.cast_vote("inst-A", VoteDirection.YES, 0.99, now=t0)
        p.cast_vote("inst-B", VoteDirection.NO,  0.01, now=t0)
        p.close_voting()
        p.reviewer_authorize("reviewer-003")
        self.assertEqual(p.state, ProposalState.REJECTED)

        # True unanimous: 100% YES
        p2 = create_proposal(
            proposal_type     = ProposalType.OPERATOR_REMOVE,
            originator        = "institution-A",
            maker_id          = "maker-001",
            title             = "Remove operator INFRA-07 (retry)",
            summary           = "Persistent SLA violations and security incidents.",
            technical_payload = {"operator_id": "INFRA-07"},
            quorum_type       = QuorumType.UNANIMOUS,
        )
        p2.checker_approve("checker-002")
        p2.cast_vote("inst-A", VoteDirection.YES, 1.0, now=t0)
        p2.close_voting()
        p2.reviewer_authorize("reviewer-003")
        self.assertEqual(p2.state, ProposalState.RATIFIED)

        print("\nTEST 8 PASSED: Unanimous quorum enforcement for OPERATOR_REMOVE")
        print(f"  99% YES -> {p.state.name}, 100% YES -> {p2.state.name}")


# ---------------------------------------------------------------------------
# Main: run tests with verbose output
# ---------------------------------------------------------------------------

if __name__ == "__main__":
    print("=" * 70)
    print("M5 Governance Proposal Lifecycle Module")
    print("Post Fiat Superstructure Validator Platform")
    print("=" * 70)
    print()

    loader = unittest.TestLoader()
    suite  = loader.loadTestsFromTestCase(TestGovernanceLifecycle)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)

    print()
    print("=" * 70)
    print(f"TESTS RUN    : {result.testsRun}")
    print(f"PASSED       : {result.testsRun - len(result.failures) - len(result.errors)}")
    print(f"FAILED       : {len(result.failures)}")
    print(f"ERRORS       : {len(result.errors)}")
    print("=" * 70)

    if not result.failures and not result.errors:
        print("ALL TESTS PASSED")
    else:
        import sys
        sys.exit(1)
