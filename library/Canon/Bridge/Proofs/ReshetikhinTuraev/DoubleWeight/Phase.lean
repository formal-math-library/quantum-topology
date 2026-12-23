/-
Phases of doubles.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# The phase of a double splits

If the weight of a double is a difference plus the signature, the power of the phase `D / Δ` cancels
that of the surgery formula, leaving the product of one power and the conjugate of another.
-/

open scoped ComplexConjugate

namespace Canon

/-- With `c = D / Δ` of absolute value one, `c ^ (a - b + σ) (Δ / D) ^ σ = c ^ a conj (c ^ b)`. -/
theorem zpow_weight_mul_phase {D Δ : ℂ} (h : D / Δ * conj (D / Δ) = 1) (a b σ : ℤ) :
    (D / Δ) ^ (a - b + σ) * (Δ / D) ^ σ = (D / Δ) ^ a * conj ((D / Δ) ^ b) := by
  have h0 : D / Δ ≠ 0 := left_ne_zero_of_mul (h ▸ one_ne_zero)
  rw [map_zpow₀, eq_inv_of_mul_eq_one_right h, ← inv_div D Δ, inv_zpow, inv_zpow, zpow_add₀ h0,
    zpow_sub₀ h0, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ h0), mul_one, div_eq_mul_inv]

end Canon
