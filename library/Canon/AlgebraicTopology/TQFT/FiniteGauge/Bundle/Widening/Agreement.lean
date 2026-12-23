import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle


open scoped ENNReal

namespace CategoryTheory

variable {C : Type*} [Category C]

theorem autMass_eq_inv_natCard (x : C) [Finite (Aut x)] :
    autMass x = ((Nat.card (Aut x) : ℝ≥0∞))⁻¹ := by
  rw [autMass, ENat.card_eq_coe_natCard, ENat.toENNReal_coe]

theorem autMass_eq_zero_of_infinite (x : C) [Infinite (Aut x)] : autMass x = 0 := by
  rw [autMass, ENat.card_eq_top_of_infinite, ENat.toENNReal_top, ENNReal.inv_top]

theorem autMass_eq_ite (x : C) :
    autMass x = haveI := Classical.propDecidable (Finite (Aut x))
      if Finite (Aut x) then ((Nat.card (Aut x) : ℝ≥0∞))⁻¹ else 0 := by
  by_cases h : Finite (Aut x)
  · rw [if_pos h, autMass_eq_inv_natCard]
  · have : Infinite (Aut x) := not_finite_iff_infinite.mp h
    rw [if_neg h, autMass_eq_zero_of_infinite]

theorem autMass_eq_zero_iff_infinite (x : C) : autMass x = 0 ↔ Infinite (Aut x) := by
  constructor
  · intro h
    by_contra hx
    have : Finite (Aut x) := not_infinite_iff_finite.mp hx
    rw [autMass_eq_inv_natCard, ENNReal.inv_eq_zero] at h
    exact ENNReal.natCast_ne_top _ h
  · intro h
    exact autMass_eq_zero_of_infinite x

end CategoryTheory
