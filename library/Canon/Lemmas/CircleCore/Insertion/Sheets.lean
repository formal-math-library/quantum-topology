/-
Sheets with a place in their wells.
-/
import Canon.Lemmas.CircleCore.Insertion.Cells
import Canon.Lemmas.CircleCore.Insertion.States
import Canon.Lemmas.CircleCore.Labels.LongEdges
import Canon.Lemmas.CircleCore.Labels.WellSheets
import Canon.Lemmas.CircleCore.StrictUnits

/-!
# Sheets with a place in their wells

A sheet with a well can be a part of a cell with a place in the well. The endomorphisms of the plain
sheet look like such a cell from outside.

## Main definitions and results

* `AdditionalLemmas.CircleCore.WellSheet.HasPlace`: cells that are a sheet with a place in its well.
* `AdditionalLemmas.CircleCore.WellSheet.HasPlace.looksLike_gridCells`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

section Lines

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (x : (R.obj (1 : ℕ)).Obj)

/-- Faces of degeneracies of `x`. -/
theorem map_lineObj {m : SegalGamma} {r : @Quiver.Hom SegalGamma _ (1 : ℕ) m}
    {a b : SimplexCategoryᵒᵖ} {j : SegalGamma × SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ}
    (φ : (m, a, b) ⟶ j) {r' : @Quiver.Hom SegalGamma _ (1 : ℕ) j.1} (hr : r ≫ φ.1 = r') :
    objMap ((grids R).map φ) (lineObj x r a b) = lineObj x r' j.2.1 j.2.2 := by
  let w : NUpleSimplicialSpace.Obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0]) :=
    SSet.stdSimplex.objEquiv.symm (𝟙 _)
  exact (congrArg (objMap ((grids R).map φ)) (objMap_constAt x r a b w).symm).trans
    ((congrArg (objMap · w) (constAt_comp x φ hr)).trans (objMap_constAt x r' _ _ w))

/-- Degeneracies without a place for the object are the unit. -/
theorem lineObj_collapse (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L)))
    (a b : SimplexCategoryᵒᵖ) : lineObj x SegalGamma.collapse a b = unitObj h₀ _ := by
  let w : NUpleSimplicialSpace.Obj ((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj Δ[0]) :=
    SSet.stdSimplex.objEquiv.symm (𝟙 _)
  exact (objMap_constAt x SegalGamma.collapse a b w).symm.trans
    ((congrArg (objMap · w) (constAt_collapse_eq x h₀ a b _)).trans (objMap_constHom _ w))

end Lines

section Strict

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 3)} {x : (R.obj (1 : ℕ)).Obj}
  {a b : SimplexCategory} {W : NUpleSimplicialSpace.{u} (n + 1)}

/-- Strict grids with one line are constant. -/
theorem hom_strictGrids_left_ext (f g : W ⟶ strictGrids x ⦋0⦌ b) : f = g := by
  ext M l w
  exact Subtype.ext (Subsingleton.elim (α := ((strictChains x ⦋0⦌).obj _).obj _) _ _)

/-- Strict grids with one level are constant. -/
theorem hom_strictGrids_right_ext (f g : W ⟶ strictGrids x a ⦋0⦌) : f = g := by
  ext M l w
  exact Subsingleton.elim (α := ((strictChains (strictIdentities x a) ⦋0⦌).obj _).obj _) _ _

variable (x a b W) in
/-- The constant strict grids. -/
def strictGrids.const : W ⟶ strictGrids x a b :=
  toStrictGrids (constAt x (𝟙 _) _ _ _) (fun _ => constAt_comp x _ (Category.id_comp _))
    fun _ => constAt_comp x _ (Category.id_comp _)

theorem gridCells_line (v : ⦋0⦌ ⟶ a) :
    gridCells x a b ≫ (grids R).map (𝟙 _ ×ₘ v.op ×ₘ 𝟙 _) = constAt x (𝟙 _) _ _ _ :=
  (map_comp_gridCells v (𝟙 b)).symm.trans (congrArg (· ≫ gridCells x ⦋0⦌ b)
    (hom_strictGrids_left_ext _ (strictGrids.const x ⦋0⦌ b _)))

theorem gridCells_level (w : ⦋0⦌ ⟶ b) :
    gridCells x a b ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ w.op) = constAt x (𝟙 _) _ _ _ :=
  (map_comp_gridCells (𝟙 a) w).symm.trans (congrArg (· ≫ gridCells x a ⦋0⦌)
    (hom_strictGrids_right_ext _ (strictGrids.const x a ⦋0⦌ _)))

end Strict

section Sheet

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x : (R.obj (1 : ℕ)).Obj}
  {s : ((grids R).obj ((1 : ℕ), op ⦋1⦌, op ⦋0⦌)).Obj}

/-- The endomorphisms of the plain sheet are all that can be put into a cell that looks like them
from outside. -/
theorem isIso_lift_gridCells {q : Cell R 1 1 1} (h : LooksLike 0 q (gridCells x ⦋1⦌ ⦋1⦌)) :
    IsIso (placed.lift (gridCells x ⦋1⦌ ⦋1⦌) h) := by
  have key {d} {t : gridObj 1 1 1 ⟶ d} (ht : ¬ Sees 0 t) : placed.ι 0 q ≫ (grids R).map t =
      strictGrids.const x ⦋1⦌ ⦋1⦌ (placed 0 q) ≫ gridCells x ⦋1⦌ ⦋1⦌ ≫ (grids R).map t := by
    rw [h t ht, placed.looksLike_ι t ht, comp_constHom]
  have hc {v : ⦋0⦌ ⟶ ⦋1⦌} : ¬ Crosses 0 v.op := fun h => (h.2.trans h.1).not_gt Fin.castSucc_lt_succ
  let g : placed 0 q ⟶ strictGrids x ⦋1⦌ ⦋1⦌ := toStrictGrids (placed.ι 0 q)
    (fun v => (key fun h => hc h.2.1).trans ((congrArg (_ ≫ ·) (gridCells_line v)).trans
      (comp_constAt ..)))
    fun w => (key fun h => hc h.2.2).trans ((congrArg (_ ≫ ·) (gridCells_level w)).trans
      (comp_constAt ..))
  exact ⟨g, (cancel_mono (gridCells x ⦋1⦌ ⦋1⦌)).1 (by
    rw [Category.assoc, toStrictGrids_comp, placed.lift_ι, Category.id_comp]),
    (cancel_mono (placed.ι _ _)).1 (by
      rw [Category.assoc, placed.lift_ι, toStrictGrids_comp, Category.id_comp])⟩

/-- The sheet `D` with a place in its well: `P` is the line beside the place, and `S` is the sheet
with the place at its bottom. -/
structure WellSheet.HasPlace (D : WellSheet x s) (P : Cell R 2 1 1) (S : Cell R 1 1 2) : Prop where
  line : objMap ((grids R).map (labelFace (others 1) 1 1)) P = lineObj x (𝟙 _) _ _
  lineWall (i : Fin 2) : objMap ((grids R).map (sideFace 2 1 i)) P =
    lineObj x (SegalGamma.insertion 0) _ _
  lineLow : objMap ((grids R).map (rowFace 2 1 (vertices 1 0))) P =
    lineObj x (SegalGamma.insertion 0) _ _
  floor : objMap ((grids R).map (rowFace 2 1 (SimplexCategory.δ (0 : Fin 2)).op)) P = D.floor
  wall (i : Fin 2) : objMap ((grids R).map (sideFace 1 2 i)) S = lineObj x (𝟙 _) _ _
  low : objMap ((grids R).map (rowFace 1 1 (vertices 2 0))) S = lineObj x (𝟙 _) _ _
  sheet : objMap ((grids R).map (rowFace 1 1 (SimplexCategory.δ (0 : Fin 3)).op)) S = D.sheet

variable (h₀ : ∀ K L, Nonempty (Unique (((R.obj (0 : ℕ)).obj K).obj L))) {D : WellSheet x s}
  {P : Cell R 2 1 1} {S : Cell R 1 1 2} (h : D.HasPlace P S)

namespace WellSheet.HasPlace

include h in
/-- The place is below the bottom of the well. -/
theorem hasPlaceBelow : HasPlaceBelow h₀ (P.face (cellAt (1, 0, 0))) s where
  upper := by
    rw [← D.part, ← h.floor]
    exact objMap_map_eq P gridObj_hom_ext
  low := by
    rw [← lineObj_collapse x h₀, ← map_lineObj x (SegalGamma.segalMorphism 2 1 ×ₘ 𝟙 _ ×ₘ 𝟙 _)
      insertion_comp_segalMorphism_one, ← h.lineLow]
    exact objMap_map_eq P gridObj_hom_ext
  side i := by
    rw [← lineObj_collapse x h₀, ← map_lineObj x (SegalGamma.segalMorphism 2 1 ×ₘ 𝟙 _ ×ₘ 𝟙 _)
      insertion_comp_segalMorphism_one, ← h.lineWall i]
    exact objMap_map_eq P (by fin_cases i <;> exact gridObj_hom_ext)

include h h₀ in
/-- The endomorphisms of the plain sheet are things put into the place. -/
theorem looksLike_gridCells : LooksLike 0 (S.face (wholeCell 1 1 2)) (gridCells x ⦋1⦌ ⦋1⦌) := by
  have key {a b a' b' : ℕ} {φ : gridObj 1 1 2 ⟶ gridObj 1 a b} {t : gridObj 1 1 1 ⟶ gridObj 1 a' b'}
      {ψ : gridObj 1 a b ⟶ gridObj 1 a' b'} {y} (hφ : objMap ((grids R).map φ) S = y)
      (hy : objMap ((grids R).map ψ) y = lineObj x (𝟙 _) _ _) (e : wholeCell 1 1 2 ≫ t = φ ≫ ψ) :
      constAt x (𝟙 _) _ _ _ =
        constHom (objMap ((grids R).map t) (S.face (wholeCell 1 1 2))) (strictGrids x ⦋1⦌ ⦋1⦌) := by
    rw [constAt_eq, ← hy, ← hφ, objMap_map_eq S e]
  refine LooksLike.of_column exists_of_not_crosses_zero (hom_grids_zero_ext h₀ _ _)
    (fun i => ?_) ?_ ?_
  · exact (gridCells_line _).trans (key (h.wall i) (map_lineObj x
      (rowFace 1 0 (SimplexCategory.diag 2).op) rfl) (by fin_cases i <;> exact gridObj_hom_ext))
  · exact (gridCells_level _).trans (key h.low (map_lineObj x (𝟙 _) rfl) gridObj_hom_ext)
  · exact (gridCells_level _).trans (key h.sheet D.top gridObj_hom_ext)

end WellSheet.HasPlace

end Sheet

end AdditionalLemmas.CircleCore

end
