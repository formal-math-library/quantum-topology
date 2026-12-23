/-
The image of the mark of an object under the map of models of a map of targets.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SeparableTarget

/-!
# Images of objects read in the models

Let `ι : D ⟶ A` send an object `d` into the component of `e`. The map of models of the truncation
of `ι` sends a point in the component of the mark of `d` into that of the mark of `e`.

## Main results

* `FusionFieldTheory.TwoDim.mapPoint_modelMap_toModelCells_objMark`
* `FusionFieldTheory.TwoDim.π₀_mk_modelMap_objMark`: **the image of the object.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open FusionFieldTheory.Extension (modelMap toModel)
open FusionFieldTheory.Dualizable
open FusionFieldTheory.SeparablePart (toModelCells)

noncomputable section

namespace FusionFieldTheory.TwoDim

variable {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (ι : D ⟶ A)

/-- The map of models carries the mark of an object to that of its image. -/
theorem mapPoint_modelMap_toModelCells_objMark (d : (D.obj (1 : ℕ)).Obj) :
    mapPoint (Bridge.cellsMap 1
        ((modelMap (Functor.whiskerRight ι (truncation 2 1))).app oneLabel))
        (mapPoint (toModelCells D) (objMark (D.obj (1 : ℕ)) d)) =
      mapPoint (toModelCells A) (objMark (A.obj (1 : ℕ))
        (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d)) := by
  have h := congrArg (fun t => mapPoint (Bridge.cellsMap 1 (t.app oneLabel))
    (mapPoint (truncationCells (D.obj (1 : ℕ))).hom (objMark (D.obj (1 : ℕ)) d)))
    (Extension.toModel_modelMap (Functor.whiskerRight ι (truncation 2 1)))
  refine h.trans ?_
  exact congrArg (mapPoint (Bridge.cellsMap 1 ((toModel (A ⋙ truncation 2 1)).app oneLabel)))
    ((hom_app_map_apply _ _).trans (congrArg _ (hom_app_map_apply _ _)))

/-- **The image of the object**: a point in the component of the mark of `d` is sent into that of
the mark of `e` when `d` is sent into that of `e`. -/
theorem π₀_mk_modelMap_objMark {d : (D.obj (1 : ℕ)).Obj} {e : (A.obj (1 : ℕ)).Obj}
    (hde : SSet.π₀.mk (((ι.app (1 : ℕ)).app (op (zeroIndex 3))).app (op ⦋0⦌) d) = SSet.π₀.mk e)
    {x : levelPoint (labelCells (model (D ⋙ truncation 2 1)) 1) 0}
    (hx : SSet.π₀.mk x = SSet.π₀.mk (mapPoint (toModelCells D) (objMark (D.obj (1 : ℕ)) d))) :
    SSet.π₀.mk (mapPoint (Bridge.cellsMap 1
        ((modelMap (Functor.whiskerRight ι (truncation 2 1))).app oneLabel)) x) =
      SSet.π₀.mk (mapPoint (toModelCells A) (objMark (A.obj (1 : ℕ)) e)) := by
  let M := ((Bridge.cellsMap 1
    ((modelMap (Functor.whiskerRight ι (truncation 2 1))).app oneLabel)).app (op ⦋0⦌)).app (op ⦋0⦌)
  let O := (A.obj (1 : ℕ)).map (toZero ((cellIndexFunctor 1 3).obj (⦋0⦌, ⦋0⦌))).op ≫
    ((toModelCells A).app (op ⦋0⦌)).app (op ⦋0⦌)
  refine ((SSet.mapπ₀_mk M x).symm.trans ((congrArg (SSet.mapπ₀ M) hx).trans
    (SSet.mapπ₀_mk M _))).trans ?_
  refine (congrArg SSet.π₀.mk (mapPoint_modelMap_toModelCells_objMark ι d)).trans ?_
  exact (SSet.mapπ₀_mk O _).symm.trans ((congrArg (SSet.mapπ₀ O) hde).trans (SSet.mapπ₀_mk O _))

end FusionFieldTheory.TwoDim
