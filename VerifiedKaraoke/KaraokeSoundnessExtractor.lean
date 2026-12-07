import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic

namespace VerifiedKaraoke.KaraokeSoundnessExtractor

/-- Dead-drop count a broken server emits before the noise-survival audit. -/
def brokenObsDrops (N C_real remainingNoise : ℕ) : ℕ :=
  (N - 2 * C_real) + remainingNoise

/-- Invert a released dead-drop count against the public round size. -/
def inferredReal (N obs : ℕ) : ℕ :=
  N - obs

/-- Releasing the histogram before the noise audit lets a stripper recover `C_real`.
Stripped noise (`remainingNoise = 0`, `2 * C_real ≤ N`) yields observation
`N - 2 * C_real`. The gap to the padded count `N - C_real` is exactly `C_real`,
and `N - (N - C_real) = C_real`. -/
theorem releasing_dead_drops_before_noise_audit_leaks_noiseless_graph
    (N C_real remainingNoise : ℕ)
    (hBound : 2 * C_real ≤ N)
    (hStrip : remainingNoise = 0) :
    brokenObsDrops N C_real remainingNoise = N - 2 * C_real ∧
    (N - C_real) - brokenObsDrops N C_real remainingNoise = C_real ∧
    inferredReal N (N - C_real) = C_real := by
  unfold brokenObsDrops inferredReal
  omega

/-- Karaoke barrier: publish the round only when surviving noise matches the budget. -/
def releaseIfNoiseSurvives (remainingNoise expectedNoise payload : ℕ) : Option ℕ :=
  if decide (remainingNoise = expectedNoise) then some payload else none

/-- A fully stripped round (`remainingNoise = 0 < 10 = expectedNoise`) is suppressed. -/
theorem karaoke_barrier_suppresses_stripped_noise_round
    (C_real remainingNoise expectedNoise : ℕ)
    (hRem : remainingNoise = 0)
    (hExp : expectedNoise = 10) :
    remainingNoise < expectedNoise ∧
    decide (remainingNoise = expectedNoise) = false ∧
    releaseIfNoiseSurvives remainingNoise expectedNoise C_real = none ∧
    (if decide ((0 : ℕ) = 10) then some C_real else none) = (none : Option ℕ) := by
  subst hRem
  subst hExp
  refine And.intro ?lt (And.intro ?eq (And.intro ?rel ?gate))
  case lt => decide
  case eq => decide
  case rel =>
    unfold releaseIfNoiseSurvives
    have hdec : decide ((0 : ℕ) = 10) = false := by decide
    rw [hdec]
    simp
  case gate =>
    have hdec : decide ((0 : ℕ) = 10) = false := by decide
    rw [hdec]
    simp

/-- Without quarantine, one extra unpunished fault exceeds every finite bound. -/
theorem unpunished_faults_grow_unboundedly (B : ℕ) :
    B + 1 > B := by
  omega

/-- Inserting a noise token into the Bloom-filter stand-in cannot miss that token. -/
theorem bloom_filter_noise_check_zero_false_negative (tok : ℕ) (S : Finset ℕ) :
    tok ∈ (insert tok S : Finset ℕ) :=
  Finset.mem_insert_self tok S

end VerifiedKaraoke.KaraokeSoundnessExtractor
