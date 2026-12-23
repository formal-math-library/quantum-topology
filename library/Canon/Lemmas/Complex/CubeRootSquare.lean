import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.LinearCombination

/-!
# The primitive cube root of unity `exp (4 π i / 3)`

The number `exp (4 π i / 3)`, the square of `exp (2 π i / 3)`, is a root of `x ^ 2 + x + 1`.  It is
the value of `t ^ (1 / 2)` at which the Jones polynomial of every link equals `1`.
-/

namespace Complex

/-- The number `exp (4 π i / 3)` is a root of `x ^ 2 + x + 1`. -/
theorem exp_four_pi_I_div_three_sq_add :
    exp (4 * Real.pi * I / 3) ^ 2 + exp (4 * Real.pi * I / 3) + 1 = 0 := by
  set x := exp (4 * Real.pi * I / 3) with hx
  have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have h3 : x ^ 3 = 1 := by
    rw [hx, ← exp_nat_mul, exp_eq_one_iff]
    exact ⟨2, by push_cast; ring⟩
  have h1 : x ≠ 1 := by
    rw [hx, Ne, exp_eq_one_iff]
    rintro ⟨k, hk⟩
    have h : (2 : ℂ) = 3 * k := by
      have : (2 * (Real.pi : ℂ) * I) * 2 = (2 * (Real.pi : ℂ) * I) * (3 * k) := by
        linear_combination 3 * hk
      exact mul_left_cancel₀ hpi this
    have h' : (2 : ℤ) = 3 * k := by exact_mod_cast h
    omega
  have h0 : (x - 1) * (x ^ 2 + x + 1) = 0 := by linear_combination h3
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr h1)

end Complex
