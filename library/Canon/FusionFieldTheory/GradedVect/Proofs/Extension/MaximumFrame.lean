/-
The triangle on the top of a selected boundary moved to the arcs above the maximum.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ArcArrows
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.EmptyComponents
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.TriangleFrame

/-!
# The selected top over the arcs above the maximum

The cut of the top of the boundary of the cap and the arcs above the maximum of the second births
lie in one component of the curves cut in two, and their outer cuts have no point. So a triangle
of pinned rows on the top of a selected boundary moves to one over the arcs above the maximum,
with iso cells of the short sides which keep the values on the long ones.

## Main results

* `FusionFieldTheory.Extension.emptyLines_curveCells`: the cells of empty curves are the point.
* `FusionFieldTheory.Extension.exists_maximumFrame`: **the frame above the maximum.**
-/

open CategoryTheory Simplicial Opposite HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast directionSimplices)
open CobordismGeneral.Values (planeCapBoundary)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.CircleValue (curves pointLines emptyLines toPointLines)
open FusionFieldTheory.TwoDim
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FusionFieldTheory.Extension

open SimplexCategory (δ const)

/-- The cells of a theory of curves at a rectangle read as a line are its values there. -/
theorem map_inv_lineCell_curveCells {F : Local.Diagram 1} {M : Local.Diagram 2}
    (φ : forgetLast ⋙ F ⟶ M) (m a b : ℕ) :
    F.map (inv (lineCell m a b)) ≫ curveCells φ m a b =
      φ.app (Local.Index.mk m (cellIndex a b)) := by
  rw [curveCells, ← Category.assoc, ← F.map_comp, IsIso.inv_hom_id, F.map_id]
  exact Category.id_comp _

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model C} {π : pointDiagram ⟶ model C}
  (hu : emptyCurves.ι ≫ strictHom u = toPoint emptyCurves.toDiagram ≫ π)
  (hcut : planeInclusion ≫ g =
    Functor.whiskerLeft forgetLast planeSlice ≫ RotationSphere.forgetColour ≫ strictHom u)
  (s : directionSimplices _⦋0⦌)

include hu in
/-- The cells of a theory of curves that is a point on empty curves are that point on them. -/
theorem emptyLines_curveCells :
    (Rotation.emptyPart (frameType 1 1)).ι.app (lineIndex 1 ⦋0⦌) ≫
        curveCells (strictHom u) 1 0 0 =
      SSet.const (imageAt (pinnedι _) (pinPoint (pointCell π 0 0))) := by
  let d : Local.Index 2 := Local.Index.mk 1 (cellIndex 0 0)
  have h : (Rotation.emptyPart (frameType 1 1)).ι.app (forgetLast.obj d) ≫ (strictHom u).app d =
      ((toPointLines emptyLines).app (forgetLast.obj d) ≫ CircleValue.forgetPoint.app d) ≫
        π.app d :=
    (NatTrans.congr_app (CircleValue.emptyLines_strictHom hu) d).trans (Category.assoc _ _ _).symm
  rw [curveCells, ← Category.assoc, ← (Rotation.emptyPart (frameType 1 1)).ι.naturality,
    Category.assoc]
  refine (congrArg (emptyLines.map (lineCell 1 0 0) ≫ ·) h).trans ?_
  rw [← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext (_ ≫ (_ ≫ _))
    (SSet.const (HigherCat.pointVertex : (Δ[0] : SSet.{0}) _⦋0⦌))]
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  exact (mapPoint_pinnedι_pinPoint (pointCell π 0 0)).symm

include hu hcut in
/-- **The frame above the maximum.** A triangle of pinned rows on the top of a selected boundary
moves to one over the arcs above the maximum, pinned at the point on its outer cuts, and the cells
of the short sides paste to a cell of the long sides which carries their values at every boundary
of the point. -/
theorem exists_maximumFrame {L : levelPoint (pinned (diagramCells (model C))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
        (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)))
    (hLp : ∀ i : Fin 2, levelMap (const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L = pinPoint (pointCell π 0 0)) :
    ∃ L' : levelPoint (pinned (diagramCells (model C))) 2,
      imageAt (pinnedι _) L' = (curveCells (strictHom u) 1 2 0).app (op ⦋0⦌) maximumTop ∧
      levelMap (const ⦋0⦌ ⦋2⦌ 0) L' = pinPoint (pointCell π 0 0) ∧
      levelMap (const ⦋0⦌ ⦋2⦌ 2) L' = pinPoint (pointCell π 0 0) ∧
      ∃ (w₀ : (isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC)
            oneLabel).isPinned.Cell (edgeOf (pinned (diagramCells (model C))) L 0 1)
          (edgeOf (pinned (diagramCells (model C))) L' 0 1))
        (w₁ : (isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC)
            oneLabel).isPinned.Cell (edgeOf (pinned (diagramCells (model C))) L 1 2)
          (edgeOf (pinned (diagramCells (model C))) L' 1 2)),
        IsIso w₀ ∧ IsIso w₁ ∧
        ∀ {e a : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
          {l l' : a ⟶ a}
          (hl : edgeOf (pinned (diagramCells (model C))) L 0 2 = l.edge)
          (hl' : edgeOf (pinned (diagramCells (model C))) L' 0 2 = l'.edge)
          {F : Local.Diagram 1} {q : curves ⟶ F} {r : pointLines ⟶ F}
          (_ : (Rotation.emptyPart (frameType 1 1)).ι ≫ q = toPointLines emptyLines ≫ r)
          {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ model C}
          {h : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
            (model C).obj (Local.Index.mk 1 (cellIndex 0 0))}
          {v : levelPoint (pinned (diagramCells (model C))) 0}
          (_ : IsStrictBoundary (strictHom u) (Functor.whiskerLeft joinIndex q ≫ W₀) 1 h)
          (_ : imageAt (pinnedι _) v = headValue h 0)
          {P : e ⟶ a}
          (_ : IsBoundary W₀ v ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex)
            (pinPoint (pointCell π 0 0)) P.edge)
          {Vl : P ≫ l ⟶ P} {Vl' : P ≫ l' ⟶ P}
          (_ : IsRowValue W₀ v ((q.app _).app (op ⦋0⦌) (cutsAt (δ (1 : Fin 3))
            (((fieldBord (frameType 1 1)).map (inv (lineCell 1 2 0))).app (op ⦋0⦌) (topArcs s))))
            Vl)
          (_ : IsRowValue W₀ v ((q.app _).app (op ⦋0⦌) (cutsAt (δ (1 : Fin 3)) maximumTop)) Vl'),
          P ◁ (eqToHom (congrArg HoPoint.mk hl.symm) ≫
            paste (isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC)
              oneLabel).isPinned (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1) (k' := 2)
              (by decide) (by decide) (by decide) (by decide) w₀ w₁ ≫
            eqToHom (congrArg HoPoint.mk hl') :
              (isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC)
                oneLabel).isPinned.Cell l.edge l'.edge) ≫ Vl' = Vl := by
  have hκ := (π₀_mk_maximumTop s).symm
  let κ := ((fieldBord (frameType 1 1)).map (inv (lineCell 1 2 0))).app (op ⦋0⦌) (topArcs s)
  have hLκ : imageAt (pinnedι _) L = (curveCells (strictHom u) 1 2 0).app (op ⦋0⦌) κ := by
    have e := map_inv_lineCell_curveCells (strictHom u) 1 2 0
    exact hL.trans ((boundaryTop_eq_topArcs hcut s).trans
      (congrArg (fun k ↦ k.app (op ⦋0⦌) (topArcs s)) e).symm)
  exact exists_triangleFrame_of_π₀_eq (emptyLines_curveCells hu) hκ
    (cutsAt_mem_emptyPart_of_π₀_mk_eq hκ 0) (cutsAt_mem_emptyPart_of_π₀_mk_eq hκ 1) hLκ
    (hLp 0) (hLp 1)

end FusionFieldTheory.Extension
