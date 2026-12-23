/-
The equation of a Drinfeld polynomial at the parameter zero.
-/
import Canon.QuantumGroup.Yangian

/-!
# Drinfeld polynomials at the parameter zero

The equation between a highest weight of the Yangian and its Drinfeld polynomial is meant for a
parameter `ħ` other than zero.  At `ħ = 0` it says nothing: it holds for all monic polynomials.

* `Checks.Yangian.isDrinfeldPolynomial_zero_iff`: this fact.
-/

namespace Checks.Yangian

open QuantumGroup.Yangian

/-- At the parameter zero every monic polynomial satisfies the equation, whatever the weight. -/
theorem isDrinfeldPolynomial_zero_iff (d : ℂ) (c : ℕ → ℂ) (P : Polynomial ℂ) :
    IsDrinfeldPolynomial 0 d c P ↔ P.Monic := by
  have h : (PowerSeries.mk fun n => if n = 0 then (1 : ℂ) else 0) = 1 := by
    ext n
    simp [PowerSeries.coeff_one]
  simp [IsDrinfeldPolynomial, h]

end Checks.Yangian
