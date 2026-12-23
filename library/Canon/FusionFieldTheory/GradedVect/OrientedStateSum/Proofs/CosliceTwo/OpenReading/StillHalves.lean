/-
Surfaces whose first vertex stays still as it is read at the second.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.InvertibleMoves
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceHoms
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceData

/-!
# Invertible cells of surfaces with a still first vertex

The cell of two vertices is the move of the first circle to the second vertex followed by a square,
which is invertible.  So it is invertible as soon as the edge of the family from the first circle
to its reading at the second vertex lies in the component of a degenerate one.  For the family of
a surface this is a property of the component of the surface.

## Main results

* `FusionFieldTheory.CosliceTwo.SquareValues.isIso_surfaceHomAt_of_still`: **a surface with a
  still first vertex has an invertible cell.**
* `FusionFieldTheory.CosliceTwo.π₀_mk_surfaceData_point`: surfaces of one component have points
  of one component at every rectangle.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- An edge between two vertices is below at the first. -/
theorem isBelow_mkOfLe_const {N : ℕ} {i j : Fin (N + 1)} (hij : i ≤ j) (b : SimplexCategory) :
    IsBelow (SimplexCategory.mkOfLe i j hij) (SimplexCategory.const b ⦋N⦌ i) := fun _ y ↦ by
  fin_cases y
  exacts [le_rfl, hij]

/-- Surfaces of one component have points of one component at every rectangle. -/
theorem π₀_mk_surfaceData_point {Z : Canon.GammaSpace.{0} 3} {m : ℕ}
    {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌} {n a b : SimplexCategory}
    {φ φ' : ((surfaces Z m z).obj (op n)) _⦋0⦌} (h : SSet.π₀.mk φ = SSet.π₀.mk φ')
    (f : a ⟶ n) (g : b ⟶ n) (hb : IsBelow f g) :
    SSet.π₀.mk ((surfaceData φ).point f g hb) = SSet.π₀.mk ((surfaceData φ').point f g hb) :=
  Bridge.π₀_mk_app_eq (surfaceRestrict Z m z f g hb) h

namespace SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ}
  (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  {o : ((stepCells Z m ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  {F : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues F (closedSteps (Z := Z) m o))
  {hW : IsMarked (pinnedMark (stepSpace (closedSteps (Z := Z) m o)))}
  {N : ℕ} (D : RectangleData F ⦋N⦌) {i j : Fin (N + 1)} (hij : i ≤ j)
  {x : (F.obj (op (pairIndex ⦋0⦌ ⦋0⦌))) _⦋0⦌}
  (hx : SSet.π₀.mk (D.point (SimplexCategory.mkOfLe i j hij) (SimplexCategory.const ⦋0⦌ ⦋N⦌ i)
      (isBelow_mkOfLe_const hij _)) =
    SSet.π₀.mk ((F.map (pairHom (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋0⦌)).op).app (op ⦋0⦌) x))

include hx in
/-- The rectangle of a still first vertex lies among the points without steps. -/
theorem exists_π₀_sideStep :
    ∃ y, SSet.π₀.mk (D.point (SimplexCategory.mkOfLe i j hij) (SimplexCategory.const ⦋1⦌ ⦋N⦌ i)
        fun _ z ↦ by fin_cases z; exacts [le_rfl, le_rfl.trans hij]) =
      SSet.π₀.mk ((F.map sideStep).app (op ⦋0⦌) y) := by
  let s := (pairHom (𝟙 ⦋1⦌) (SimplexCategory.σ (0 : Fin 1))).op
  refine ⟨(F.map (pairHom (𝟙 ⦋0⦌) (SimplexCategory.σ (0 : Fin 1))).op).app (op ⦋0⦌) x, ?_⟩
  have h := Bridge.π₀_mk_app_eq (F.map s) hx
  refine ((congrArg SSet.π₀.mk ?_).trans h).trans (congrArg SSet.π₀.mk ?_)
  · exact ((D.map_point _ _ _ _ _).trans (D.point_congr (Category.id_comp _)
      (SimplexCategory.isTerminalZero.hom_ext (SimplexCategory.σ (0 : Fin 1))
        (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ▸ SimplexCategory.const_comp _ _ _) _ _)).symm
  · change (F.map _ ≫ F.map _).app (op ⦋0⦌) x = (F.map _ ≫ F.map _).app (op ⦋0⦌) x
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, Codiagonal.pairHom_comp,
      Codiagonal.pairHom_comp]
    simp only [Category.id_comp, Category.comp_id]

include hZ hx in
/-- The cell of the two vertices is invertible. -/
theorem isIso_surfaceCell_of_still : IsIso (V.surfaceCell (hW := hW) D i j hij) := by
  obtain ⟨y, hy⟩ := exists_π₀_sideStep D hij hx
  have := V.isIso_moveCircle_of_π₀_eq hZ hW D i j i hij le_rfl hy
  unfold surfaceCell
  refine @IsIso.comp_isIso _ _ _ _ _ _ _ this ?_
  unfold columnSquare SimplexFamily.squareCell
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_inv _) (Iso.isIso_hom _)

include hZ hx in
/-- **A surface with a still first vertex has an invertible cell.** -/
theorem isIso_surfaceHomAt_of_still {a b l : MarkedBicat hW} {fi : a ⟶ l} {fj : b ⟶ l}
    (ha : V.circleObj D i = a) (hb : V.circleObj D j = b) (ho : V.lastObj D = l)
    (hi : fi.edge = (V.circleArr (hW := hW) D i i le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) D j j le_rfl).edge) :
    IsIso (V.surfaceHomAt D i j hij ha hb ho hi hj) := by
  have := V.isIso_surfaceCell_of_still (hW := hW) hZ D hij hx
  have h : IsIso (V.surfaceCellAt D i j hij ha hb ho hi hj) := by
    unfold surfaceCellAt
    infer_instance
  exact (isoOfCell (f := fi) (g := V.sideHomAt D i j hij ha hb ≫ fj)
    (@asIso _ _ _ _ (V.surfaceCellAt D i j hij ha hb ho hi hj) h)).isIso_hom

end SquareValues

end FusionFieldTheory.CosliceTwo
