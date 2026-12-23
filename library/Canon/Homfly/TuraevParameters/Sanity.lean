/-
Tests for the parameters of Turaev's framed skein quantisation.
-/
import Canon.Homfly.TuraevParameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Tests for `Homfly.turaevTwist` and `Homfly.turaevCircleValue`

The twist is an exponential with linear term `N/2`; the circle value times `h` is `v - v⁻¹`, it
is `N` at `h = 0`, and its expansion begins `N + N³h²/24`.
-/

namespace Homfly.TuraevParametersSanity

open PowerSeries

noncomputable section

/-- The first terms of the twist are `1 + N h/2 + N² h²/8`. -/
theorem coeff_turaevTwist (N : ℕ) :
    coeff 0 (turaevTwist N) = 1 ∧ coeff 1 (turaevTwist N) = (N : ℚ) / 2 ∧
      coeff 2 (turaevTwist N) = (N : ℚ) ^ 2 / 8 := by
  simp only [turaevTwist, coeff_rescale, coeff_exp]
  refine ⟨by simp, by simp, ?_⟩
  simp [Nat.factorial]
  ring

/-- The twists multiply as exponentials: `e^(Mh/2) e^(Nh/2) = e^((M+N)h/2)`. -/
theorem turaevTwist_add (M N : ℕ) : turaevTwist (M + N) = turaevTwist M * turaevTwist N := by
  rw [turaevTwist, turaevTwist, turaevTwist, exp_mul_exp_eq_exp_add]
  push_cast
  ring_nf

/-- For every inverse `w` of the twist, `h δ = v - w`. -/
theorem X_mul_turaevCircleValue (N : ℕ) (w : PowerSeries ℚ) (hw : turaevTwist N * w = 1) :
    X * turaevCircleValue N = turaevTwist N - w := by
  have hinv : turaevTwist N * rescale (-((N : ℚ) / 2)) (exp ℚ) = 1 := by
    rw [turaevTwist, exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero]
    simp
  have hw' : w = rescale (-((N : ℚ) / 2)) (exp ℚ) :=
    (left_inv_eq_right_inv (by rwa [mul_comm]) hinv)
  subst hw'
  refine ext fun m => ?_
  rcases m with - | m
  · rw [coeff_zero_X_mul, map_sub, turaevTwist, coeff_rescale, coeff_rescale]
    simp
  · rw [coeff_succ_X_mul, turaevCircleValue, coeff_mk]

/-- At `h = 0` the small circle has the value `N`. -/
theorem constantCoeff_turaevCircleValue (N : ℕ) :
    constantCoeff (turaevCircleValue N) = (N : ℚ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, turaevCircleValue, coeff_mk, map_sub, turaevTwist,
    coeff_rescale, coeff_rescale, coeff_exp]
  norm_num

/-- The circle value is even in `h` at the first orders: `δ = N + 0 h + (N³/24) h² + ⋯`. -/
theorem coeff_turaevCircleValue (N : ℕ) :
    coeff 1 (turaevCircleValue N) = 0 ∧
      coeff 2 (turaevCircleValue N) = (N : ℚ) ^ 3 / 24 := by
  simp only [turaevCircleValue, coeff_mk, map_sub, turaevTwist, coeff_rescale, coeff_exp]
  constructor
  · simp [Nat.factorial]
  · simp [Nat.factorial]; ring

/-- For `N = 0` there is no twist and the circle has the value `0`. -/
theorem parameters_zero : turaevTwist 0 = 1 ∧ turaevCircleValue 0 = 0 := by
  constructor
  · simp [turaevTwist]
  · ext m
    simp [turaevCircleValue, turaevTwist]

end

end Homfly.TuraevParametersSanity
