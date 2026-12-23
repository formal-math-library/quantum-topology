/-
The images of labels under maps of targets.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ModelSquares

/-!
# Labels along maps of targets

A map of 3-fold targets maps their truncations, and the labels of objects and of 2-morphisms go to
those of their images.

## Main results

* `FusionFieldTheory.Extension.labelMark_objMap`, `labelArrow_objMap`: **labels go to labels.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.Extension

variable {D D' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (η : D ⟶ D')

/-- The map of truncations over one label. -/
abbrev truncImage : (D ⋙ truncation 2 1).obj oneLabel ⟶ (D' ⋙ truncation 2 1).obj oneLabel :=
  (Functor.whiskerRight η (truncation 2 1)).app oneLabel

/-- Points of cells along equal composites. -/
theorem mapPoint_cellsMap_eq {X Y Y' Z : NUpleSimplicialSpace.{0} 2} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (h : f ≫ g = f' ≫ g') (p : levelPoint (X.cells 1) 0) :
    mapPoint (Bridge.cellsMap 1 g) (mapPoint (Bridge.cellsMap 1 f) p) =
      mapPoint (Bridge.cellsMap 1 g') (mapPoint (Bridge.cellsMap 1 f') p) :=
  congrArg (fun t ↦ mapPoint (Bridge.cellsMap 1 t) p) h

/-- Arrows of pinned cells along equal composites. -/
theorem map_pinnedMap_cellsMap_eq {X Y Y' Z : NUpleSimplicialSpace.{0} 2} {f : X ⟶ Y} {g : Y ⟶ Z}
    {f' : X ⟶ Y'} {g' : Y' ⟶ Z} (h : f ≫ g = f' ≫ g') :
    (Bridge.pinnedMap (Bridge.cellsMap 1 f)).app (op ⦋1⦌) ≫
        (Bridge.pinnedMap (Bridge.cellsMap 1 g)).app (op ⦋1⦌) =
      (Bridge.pinnedMap (Bridge.cellsMap 1 f')).app (op ⦋1⦌) ≫
        (Bridge.pinnedMap (Bridge.cellsMap 1 g')).app (op ⦋1⦌) := by
  rw [← pinnedMap_cellsMap_comp_app, ← pinnedMap_cellsMap_comp_app, h]

/-- The mark of an image is the image of the mark. -/
theorem labelMark_objMap (x : (D.obj oneLabel).Obj) :
    labelMark (D := D') (objMap (η.app oneLabel) x) =
      mapPoint (Bridge.cellsMap 1 (truncImage η)) (labelMark x) :=
  (mapPoint_labelMark_map η rfl).symm

/-- **The arrow of an image is the image of the arrow.** -/
theorem labelArrow_objMap {x y : (D.obj oneLabel).Obj} {u v : ((D.obj oneLabel).homSpace x y).Obj}
    (d : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj) :
    labelArrow D' (appendObj ⦋0⦌ _
        (objMap (homSpaceMapOfEq (homSpaceMap (η.app oneLabel) x y) rfl rfl) d)) =
      (labelArrow D (appendObj ⦋0⦌ _ d)).map
        ((pinnedMap (Bridge.cellsMap 1 (truncImage η))).app (op ⦋1⦌)) := by
  rw [← homSpaceMapOfEq_rfl]
  exact (labelArrow_appendObj_map η rfl rfl rfl rfl d).symm

end FusionFieldTheory.Extension
