/-
The strong slope conjecture with congruent colours, compared with the strong slope conjecture.
-/
import Canon.Slope.StrongSlopeConjectureMod

/-!
# The strong slope conjecture with congruent colours

In the strong slope conjecture of Kalfagianni and Tran the slope and the ratio of a surface come
from two colours.  These are arbitrary, so congruent modulo `1`.  To ask for colours that are
congruent modulo some number is to ask for more.

## Main results

* `Checks.CongruentColours.satisfiesStrongSlopeConjectureMod_one`: the condition modulo `1`.
* `Checks.CongruentColours.satisfiesStrongSlopeConjecture_of_mod`: the other conditions imply it.
-/

open scoped Manifold

namespace Checks.CongruentColours

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The strong slope conjecture** is the condition with colours that are congruent modulo `1`. -/
theorem satisfiesStrongSlopeConjectureMod_one :
    StatementNotions.SatisfiesStrongSlopeConjectureMod 1 K ↔
      Knot.SatisfiesStrongSlopeConjecture K := by
  simp only [StatementNotions.SatisfiesStrongSlopeConjectureMod, StatementNotions.DegreesRealized,
    StatementNotions.SlopesRealizedMod, Nat.modEq_one, true_and]
  rfl

/-- The condition with congruent colours implies the strong slope conjecture. -/
theorem satisfiesStrongSlopeConjecture_of_mod {N : ℕ}
    (h : StatementNotions.SatisfiesStrongSlopeConjectureMod N K) :
    Knot.SatisfiesStrongSlopeConjecture K := fun D o hD => by
  obtain ⟨P, hP, hR⟩ := h D o hD
  exact ⟨P, hP, fun n => let ⟨m, _, hm⟩ := hR n; ⟨m, hm⟩⟩

end Checks.CongruentColours
