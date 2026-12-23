/-
The split diagram of a strict adjunction at its first index and at its tip.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.AppendedComposite
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.CounitEdge
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.CrossingTriple

/-!
# The split diagram of an adjunction

The left module of a strict adjunction gives on the split shape, read backwards, a diagram of
arrows that takes the index `[0]` to the word, the tip to the right adjoint and the morphism
between them to the counit followed by the right adjoint.

## Main definitions

* `HigherFusion.SplitColimits.splitArrows`, `splitCocone`

## Main results

* `HigherFusion.SplitColimits.splitCocone_app_zero`, `splitCocone_app_star`,
  `splitCocone_app_edge`
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace

namespace HigherFusion.SplitColimits

open AdjunctionCells (one two segCell)

variable {X : NUpleSimplicialSpace.{0} 3} (a : adjunctionShape ⟶ X) {u z : X.Obj}
  (hu : objMap a one = u) (hz : objMap a two = z)

/-- The strict diagram of a left module on the split shape. -/
abbrev splitArrows : chainShape SplitIndex ⟶ X.curry _⦋1⦌ :=
  leftSplitIncl ≫ Functor.whiskerLeft arrowIndexFunctor (leftModuleIncl ≫ moduleToAdjunction ≫ a)

include hu hz in
/-- It has the ends of the adjunction. -/
theorem hasEnds_splitArrows : HasEnds (splitArrows a) z u := by
  have h := hasEnds_leftSplit (leftModuleIncl ≫ moduleToAdjunction ≫ a)
  rwa [show ((leftModuleIncl ≫ moduleToAdjunction ≫ a).app (op (zeroIndex 3))).app (op ⦋0⦌)
      (leftSplitObject 0) = z from (congrArg ((a.app _).app (op ⦋0⦌))
        (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide) : _ = two)).trans hz,
    show ((leftModuleIncl ≫ moduleToAdjunction ≫ a).app (op (zeroIndex 3))).app (op ⦋0⦌)
      (leftSplitObject 1) = u from (congrArg ((a.app _).app (op ⦋0⦌))
        (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide) : _ = one)).trans hu]
          at h

/-- The diagram among the arrows, on the shape of bar cocones. -/
def splitCocone : chainShape (WithTerminal BarIndex) ⟶ X.homSpace z u :=
  chainShapeMap SplitIndex.fromReverse ≫ arrowsLift (splitArrows a) (hasEnds_splitArrows a hu hz)

/-- Its value at the index `[0]` is the word. -/
theorem splitCocone_app_zero :
    ((splitCocone a hu hz).app (op (zeroIndex 2))).app (op ⦋0⦌)
        (((pointChain (WithTerminal.incl.obj barZero)).app (op (zeroIndex 2))).app (op ⦋0⦌)
          PUnit.unit) = wordArrow a hu hz := by
  let σ := ((chainShapeMap SplitIndex.fromReverse).app (op (zeroIndex 2))).app (op ⦋0⦌)
    (((pointChain (WithTerminal.incl.obj barZero)).app (op (zeroIndex 2))).app (op ⦋0⦌)
      PUnit.unit)
  have hv : ((splitArrows a).app (op (zeroIndex 2))).app (op ⦋0⦌) σ =
      imageCell a (segCell 1 4 (by decide)) :=
    congrArg (imageCell a) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
  exact (arrowsLift_app _ _ σ (fun e => (congrArg _ hv).trans
    ((cellEnd_imageCell a e (cellEnd_segCell 1 4 _ e)).trans
      (congrArg (fun o => objVertex X o _) (by fin_cases e <;> assumption))))).trans
    (arrowAt_congr hv _ _)

/-- Its value at the tip is the right adjoint. -/
theorem splitCocone_app_star :
    ((splitCocone a hu hz).app (op (zeroIndex 2))).app (op ⦋0⦌)
        (((pointChain (WithTerminal.star : WithTerminal BarIndex)).app
          (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit) = rightArrow a hu hz := by
  let σ := ((chainShapeMap SplitIndex.fromReverse).app (op (zeroIndex 2))).app (op ⦋0⦌)
    (((pointChain (WithTerminal.star : WithTerminal BarIndex)).app
      (op (zeroIndex 2))).app (op ⦋0⦌) PUnit.unit)
  have hv : ((splitArrows a).app (op (zeroIndex 2))).app (op ⦋0⦌) σ =
      imageCell a (segCell 1 2 (by decide)) :=
    congrArg (imageCell a) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
  exact (arrowsLift_app _ _ σ (fun e => (congrArg _ hv).trans
    ((cellEnd_imageCell a e (cellEnd_segCell 1 2 _ e)).trans
      (congrArg (fun o => objVertex X o _) (by fin_cases e <;> assumption))))).trans
    (arrowAt_congr hv _ _)

/-- The morphism to the tip goes to the counit edge. -/
theorem splitCocone_app_edge :
    ((splitCocone a hu hz).app (op (edgeIndex ⦋1⦌))).app (op ⦋0⦌)
        (arrowChain (WithTerminal.starTerminal.from (WithTerminal.incl.obj barZero))) =
      counitEdge a hu hz := by
  let σ := ((chainShapeMap SplitIndex.fromReverse).app (op (edgeIndex ⦋1⦌))).app (op ⦋0⦌)
    (arrowChain (WithTerminal.starTerminal.from (WithTerminal.incl.obj barZero)))
  have hv : ((splitArrows a).app (op (edgeIndex ⦋1⦌))).app (op ⦋0⦌) σ =
      imageCell a (K := op (edgeIndex ⦋1⦌))
        (AdjunctionCells.stepCell AdjunctionCells.counitRight 0 2 (by decide)) :=
    congrArg (imageCell a) (FreeAdjunctionCell.ext_of_forall (by decide) (by decide) (by decide))
  exact (arrowsLift_app _ _ σ (fun e => (congrArg _ hv).trans
    ((cellEnd_imageCell a e (cellEnd_counitStep e)).trans
      (congrArg (fun o => objVertex X o _) (by fin_cases e <;> assumption))))).trans
    (arrowAt_congr hv _ _)

end HigherFusion.SplitColimits
