import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Cancelling powers in a normalised value

An equation between two values weighted by a square root and a phase gives the equation of the
normalised values.

## Main results

* `Canon.RibbonValue.normalisation_cancel`
-/

namespace Canon.RibbonValue

universe w

/-- The powers of the square root of the dimension and of the phase cancel. -/
theorem normalisation_cancel {k : Type w} [Field k] {D r x x' : k} (hD : D ≠ 0) (hr : r ≠ 0)
    {a b a' b' m : ℕ}
    (h : (D * D) ^ (a + b + m) * x' = (D / r) ^ (a' + b + m) * (r * D) ^ (b' + a + m) * x) :
    (D ^ (a + b + m + 1))⁻¹ * r ^ ((a : ℤ) - b) * x =
      (D ^ (a' + b' + m + 1))⁻¹ * r ^ ((a' : ℤ) - b') * x' := by
  rw [zpow_sub₀ hr, zpow_sub₀ hr, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast]
  rw [div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero _ hr)] at h
  field_simp
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (a + b + m + (a + b + m)) hD)
    (pow_ne_zero m hr)) ?_
  simp only [pow_add, mul_pow] at h ⊢
  linear_combination -(D ^ (a + b + m + 1) : k) * h

end Canon.RibbonValue
