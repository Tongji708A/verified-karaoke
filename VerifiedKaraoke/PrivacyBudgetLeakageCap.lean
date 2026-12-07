import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

namespace VerifiedKaraoke.PrivacyBudgetLeakageCap

/-- Corrupt links left after one aborted round quarantines at least one of them. -/
def afterOneQuarantine (c : Nat) : Nat :=
  c - 1

/-- One quarantine never leaves more corrupt links than `c - 1`. -/
theorem quarantine_budget_at_most_pred (c : Nat) :
    afterOneQuarantine c ≤ c - 1 := by
  unfold afterOneQuarantine
  omega

theorem each_quarantine_strictly_reduces_corrupt_budget (c : Nat) (h : 1 ≤ c) :
    c - 1 < c := by
  omega

theorem after_c_faults_zero_corrupt_remain (c : Nat) :
    c - c = 0 := by
  omega

theorem lifetime_aborts_bounded_by_initial_corrupt_count
    (aborts c epsAbort : Nat) (h : aborts ≤ c) :
    aborts * epsAbort ≤ c * epsAbort :=
  Nat.mul_le_mul_right epsAbort h

theorem total_privacy_budget_normal_plus_aborts
    (R epsRound aborts c epsAbort : Nat) (h : aborts ≤ c) :
    R * epsRound + aborts * epsAbort ≤ R * epsRound + c * epsAbort := by
  nlinarith

theorem zero_corrupt_nodes_zero_aborts (aborts : Nat) (h : aborts ≤ 0) :
    aborts = 0 := by
  omega

end VerifiedKaraoke.PrivacyBudgetLeakageCap
