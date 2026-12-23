import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Filtration
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Colours
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Critical
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Forget
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Local
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Point

/-!
# Bordisms without critical points as framed curves with directions

Pairs of a framed bordism in one direction and a simplex of directions map to the labelled
surfaces without critical points of the last time: the curves coloured by the directions, their
products with the interval, labels zero.  The point with the direction of the last time goes to
the labelled point.

## Main definitions

* `CobordismLow.Slices.directionSimplices`: the simplices of directions, at every index.
* `CobordismLow.Slices.sliceMap`: the comparison map.

## Main results

* `CobordismLow.Slices.sliceMap_point`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Canon.Bordism
open CobordismLow.DimensionTwo

noncomputable section

namespace CobordismLow.Slices

/-- The simplices of directions. -/
abbrev directionSimplices : SSet.{0} := ContinuousMap.yonedaPresheaf extSimplexTop Directions

/-- Framed curves and simplices of directions, as labelled surfaces without critical points. -/
def sliceMap :
    forgetLast ⋙ (Functor.uncurry.obj (PBordFrGamma 1 1) ⊗
        (Functor.const _).obj directionSimplices) ⟶
      Generation.noCriticalSub.toDiagram :=
  Functor.whiskerLeft forgetLast (colouredPairing Directions) ≫ toRegular ≫ zeroRegular ≫
    Local.Sub.homOfLE criticalSub_false_eq.ge

/-- Forgetting the labels undoes the labels zero. -/
theorem zeroRegular_comp_forgetRegular : zeroRegular ≫ forgetRegular = 𝟙 _ :=
  (cancel_mono (regularSub (framingStructure 2)).ι).1
    ((Category.assoc _ _ _).trans
      (show (regularSub (framingStructure 2)).ι ≫ framesIso.hom ≫
          (Framed.zeroLabels ≫ Framed.forgetLabels) ≫ framesIso.inv =
        𝟙 _ ≫ (regularSub (framingStructure 2)).ι by
        rw [Framed.zeroLabels_forgetLabels, Category.id_comp, Iso.hom_inv_id,
          Category.comp_id, Category.id_comp]))

/-- The labels zero are local among bordisms without critical points. -/
theorem isLocal_zeroRegular : Local.IsLocal zeroRegular := by
  refine isLocal_forgetRegular.of_comp_right ?_
  rw [zeroRegular_comp_forgetRegular]
  exact Local.isLocal_of_isIso _

/-- The point with the direction of the last time goes to the labelled point. -/
theorem sliceMap_point :
    ((sliceMap.app (objectIndex 2)).app (op ⦋0⦌)
      ((PBordFrGamma.point 1, ContinuousMap.const (ExtSimplex 0) baseDirection))).1 =
      ((framesIso.hom ≫ Framed.zeroLabels).app (objectIndex 2)).app (op ⦋0⦌)
        (continuousPoint 2) := by
  have e : ((colouredPairing Directions).app (objectIndex 1)).app (op ⦋0⦌)
      (PBordFrGamma.point 1, ContinuousMap.const (ExtSimplex 0) baseDirection) =
        colouredPoint baseDirection := by
    refine StructuredFamily.eq_of_value_eq
      (congrArg (fun σ : StructuredFamily (framingStructure 1) _ _ _ ↦ σ.family)
        (toOfDim_point 1)) fun p hp hp' ↦ ?_
    refine (value_colouredPairing Directions (objectIndex 1) (op ⦋0⦌) _ _ ⟨p, hp⟩).trans ?_
    have hv : ∀ (σ τ : StructuredFamily (framingStructure 1) 1 (fun _ : Fin 1 ↦ 0) ⦋0⦌)
        (_ : σ = τ) (hs : p ∈ σ.family.total) (ht : p ∈ τ.family.total),
        (σ.str : Framing _).vec ⟨p, hs⟩ = (τ.str : Framing _).vec ⟨p, ht⟩ := by
      rintro σ τ rfl hs ht
      rfl
    exact Prod.ext (hv _ _ (toOfDim_point 1) hp hp') rfl
  exact congrArg (((framesIso.hom ≫ Framed.zeroLabels).app (objectIndex 2)).app (op ⦋0⦌))
    ((congrArg ((suspension.app (objectIndex 2)).app (op ⦋0⦌)) e).trans
      suspension_app_colouredPoint)

end CobordismLow.Slices
