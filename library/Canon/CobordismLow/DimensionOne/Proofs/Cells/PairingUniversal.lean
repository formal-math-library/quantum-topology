import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Universal
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.Factorisation

/-!
# The pairing data of a good pairing are universal

A good pairing among straight components and caps makes the arrows of the two pairing data
universal in every power of the cobar construction, so the two data are universal pairings.

## Main results

* `CobordismLow.DimensionOne.Cells.isUniversalPairing_of_isGoodData`
-/

open CategoryTheory Simplicial Opposite HigherCat
open Canon (mapSpace)

namespace CobordismLow.DimensionOne.Cells

open Local

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}

/-- The two pairing data of a good pairing among straight components and caps are universal. -/
theorem isUniversalPairing_of_isGoodData (hC : IsSymmetricMonoidalComplete C)
    (q : (mapSpace baseClass.sub.toDiagram (model C)) _⦋0⦌) (hq : IsGoodData hC baseToBase q) :
    IsUniversalPairing ((mapSpace.precomp capDatum (model C)).app _ q) ∧
      IsUniversalPairing ((mapSpace.precomp capStrandDatum (model C)).app _ q) :=
  ⟨isUniversalPairing_of_isUniversalArrow (isTarget_model hC) _ fun L =>
      (isUniversalArrow_power_of_isGoodData hC q hq L).1,
    isUniversalPairing_of_isUniversalArrow (isTarget_model hC) _ fun L =>
      (isUniversalArrow_power_of_isGoodData hC q hq L).2⟩

end CobordismLow.DimensionOne.Cells
