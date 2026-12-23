import Canon.CobordismLow.DimensionTwo.Proofs.Assembly.CapClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ExchangeClasses

/-!
# Families of births of indices one and two with universal caps

The regular boxes of the configurations of the births of indices one and two have no critical
points, so a map whose corners carry units of adjunctions at all four parameters lies over
families of chosen members.

## Main results

* `CobordismLow.Local.mk_mem_classesOver_birthOneTwoOld`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord
open Canon (mapSpace)

namespace CobordismLow.Local

open DimensionTwo.DualPart
open CobordismLow.DimensionTwo.Generation (birthSub)
open CobordismLow.Sites (birthOneTwoOld signSimplices)

/-- **A universal cap in all four corners gives chosen families of the second step.** -/
theorem mk_mem_classesOver_birthOneTwoOld {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    (hC : IsSymmetricMonoidalComplete C) (y : (mapSpace birthSub.toDiagram (model C)) _⦋0⦌)
    (hy : ∀ s, IsUnitCorner (oldCorner ((mapSpace.precomp
        (insertParam (part pairOld).toDiagram s ≫ birthOneTwoOld) (model C)).app (op ⦋0⦌) y))
      (isSymmetricMonoidalComplete_curry_model hC)) :
    SSet.π₀.mk y ∈
      classesOver birthOneTwoOld (pointClasses (adjunctionClasses hC) signSimplices) :=
  mk_mem_classesOver_pointClasses_of_isUnitCorner hC _
    (classesOver_insertParam_regularClasses hC hasRegularBoxes_birthOneTwoOld) y hy

end CobordismLow.Local
