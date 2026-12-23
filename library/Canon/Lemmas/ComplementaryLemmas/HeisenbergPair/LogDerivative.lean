/-
The logarithmic derivative on the group of invertible power series.
-/
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.PowerSeriesUnits
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The logarithmic derivative of an invertible power series

The coefficients of `u' / u` are regular functions on the group of invertible power series `u`.
They are additive, and their derivatives at the unit in the direction `ξ` are the coefficients of
`ξ'`.

## Main definitions

All names are in `ComplementaryLemmas.HeisenbergPair`.

* `logDerivative`: the series `u' / u`.
* `logCoefficient`: its coefficients, as regular functions.

## Main results

* `toForm_logCoefficient`: their derivatives at the unit.
-/

noncomputable section

open HopfAlgebra PowerSeries

namespace ComplementaryLemmas.HeisenbergPair

open RegularFunctions

variable {k : Type*} [Field k]

/-- The logarithmic derivative `u' / u` of an invertible power series `u`. -/
def logDerivative (u : k⟦X⟧ˣ) : k⟦X⟧ :=
  derivative k (u : k⟦X⟧) * (↑u⁻¹ : k⟦X⟧)

/-- The logarithmic derivative of a constant is zero. -/
@[simp]
theorem logDerivative_one : logDerivative (1 : k⟦X⟧ˣ) = 0 := by
  rw [logDerivative, Units.val_one, Derivation.map_one_eq_zero, zero_mul]

/-- The logarithmic derivative of a product is the sum. -/
theorem logDerivative_mul (u v : k⟦X⟧ˣ) :
    logDerivative (u * v) = logDerivative u + logDerivative v := by
  have hu : (u : k⟦X⟧) * ↑u⁻¹ = 1 := u.mul_inv
  have hv : (v : k⟦X⟧) * ↑v⁻¹ = 1 := v.mul_inv
  rw [logDerivative, logDerivative, logDerivative, mul_inv, Units.val_mul, Units.val_mul,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination (derivative k (v : k⟦X⟧) * ↑v⁻¹) * hu + (derivative k (u : k⟦X⟧) * ↑u⁻¹) * hv

/-- The coefficients of the logarithmic derivative, as regular functions on the group of invertible
power series. -/
def logCoefficient (n : ℕ) : (powerSeriesUnits k).Ring :=
  ∑ p ∈ Finset.antidiagonal n,
    ((p.1 : k) + 1) • (coeffFunction (p.1 + 1) * antipode k (coeffFunction p.2))

/-- The values of the coefficients of the logarithmic derivative. -/
theorem eval_logCoefficient (u : k⟦X⟧ˣ) (n : ℕ) :
    (powerSeriesUnits k).eval u (logCoefficient n) = coeff n (logDerivative u) := by
  rw [logCoefficient, map_sum, logDerivative, coeff_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_mul, eval_antipode, eval_coeffFunction, eval_coeffFunction, coeff_derivative,
    smul_eq_mul]
  ring

/-- The derivative at the unit of a coefficient of `u' / u` in the direction `ξ` is the coefficient
of `ξ'`. -/
theorem toForm_logCoefficient (ξ : PointDerivation k (powerSeriesUnits k).Ring) (n : ℕ) :
    PointDerivation.toForm k (powerSeriesUnits k).Ring ξ (logCoefficient n) = ((n : k) + 1) *
      PointDerivation.toForm k (powerSeriesUnits k).Ring ξ (coeffFunction (n + 1)) := by
  have h₁ (m : ℕ) : Coalgebra.counit (R := k) (coeffFunction (k := k) (m + 1)) = 0 := by
    rw [counit_eq, eval_coeffFunction, Units.val_one, coeff_one, if_neg m.succ_ne_zero]
  have h₂ (m : ℕ) : Coalgebra.counit (R := k) (antipode k (coeffFunction (k := k) m)) =
      if m = 0 then 1 else 0 := by
    rw [HopfAlgebra.counit_antipode, counit_eq, eval_coeffFunction, Units.val_one, coeff_one]
  rw [logCoefficient, map_sum, Finset.sum_eq_single (n, 0)]
  · rw [map_smul, PointDerivation.toForm_mul, h₁, h₂, if_pos rfl, zero_mul, smul_eq_mul]
    simp
  · rintro ⟨i, j⟩ hp hne
    rw [Finset.mem_antidiagonal] at hp
    have hj : j ≠ 0 := by
      rintro rfl
      exact hne (Prod.ext hp rfl)
    rw [map_smul, PointDerivation.toForm_mul, h₁, h₂, if_neg hj]
    simp
  · intro h
    exact absurd (Finset.mem_antidiagonal.2 (add_zero n)) h

end ComplementaryLemmas.HeisenbergPair
