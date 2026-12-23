/-
The two endomorphisms that two families of filled wells give.
-/
import Canon.Lemmas.CircleCore.Columns.Families

/-!
# Two families of filled wells as a product

If the wells of a sheet over two families of wells are filled by states, the endomorphism of the
plain sheet that all of them give is that of the right wells, followed by that of the left ones.

## Main definitions and results

* `AdditionalLemmas.CircleCore.filledPairs.grid`: the two endomorphisms upon each other.
* `AdditionalLemmas.CircleCore.filledPairs.grid_right`, `AdditionalLemmas.CircleCore.filledPairs.grid_left`,
  `AdditionalLemmas.CircleCore.filledPairs.grid_both`: its faces.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open SegalGamma (ofFun)
open SimplexCategory (δ σ)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore.filledPairs

section Lines

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} (x : (R.obj (1 : ℕ)).Obj)
  (a : SimplexCategory) (b : ℕ)

theorem side_low : side x a b ≫ stepMap (𝟙 _) (vertices _ 0) = constAt x (𝟙 _) _ _ _ :=
  (comp_stepMap_eq (side_rim x a b) (𝟙 _) (vertices _ 0) rfl (op_comp_vertices _ rfl)
    (Category.comp_id _) (Category.id_comp _)).trans (comp_stepMap_eq_constAt (rim_low x a b)
      (ofFun ![1, 1]) (𝟙 _) (Category.id_comp _) (Category.comp_id _)
        (SegalGamma.hom_ext (by decide)))

theorem sheet_low : sheet x a b ≫ stepMap (𝟙 _) (vertices _ 0) = constAt x (𝟙 _) _ _ _ :=
  (comp_stepMap_eq (floor_both x a b) (𝟙 _) (vertices _ 0) (Category.comp_id _) (Category.id_comp _)
    rfl (op_comp_vertices _ rfl)).symm.trans (comp_stepMap_eq_constAt (floor_low x a b)
      (ofFun ![1, 1, 1]) (𝟙 _) (Category.id_comp _) (Category.comp_id _)
        (SegalGamma.hom_ext (by decide)))

/-- The levels of both endomorphisms upon each other are plain lines, with the possible exception of
the third one. -/
theorem column_vertex {i : Fin 4} (hi : i ≠ 2) :
    column x a b ≫ stepMap (𝟙 _) (vertices _ i) = constAt x (𝟙 _) _ _ _ := by
  match i with
  | 0 => exact (comp_stepMap_eq (column_one x a b) (𝟙 _) (vertices _ 0) rfl (op_comp_vertices _ rfl)
    rfl
      (op_comp_vertices _ rfl)).trans (sheet_low x a b)
  | 1 => exact (comp_stepMap_eq (column_zero x a b) (𝟙 _) (vertices _ 0) rfl
    (op_comp_vertices _ rfl) rfl
      (op_comp_vertices _ rfl)).trans (side_low x a b)
  | 2 => exact (hi rfl).elim
  | 3 => exact (comp_stepMap_eq (column_one x a b) (𝟙 _) (vertices _ (Fin.last _)) rfl
      (op_comp_vertices _ rfl) rfl (op_comp_vertices _ rfl)).trans (sheet_top x a b)

end Lines

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 3)} {x : (R.obj (1 : ℕ)).Obj}
  {a : SimplexCategory} {b : ℕ}

/-- **The endomorphism of the right wells, followed by that of the left ones.** -/
def grid : (filledPairs b).space x a ⟶ strictGrids x a ⦋2⦌ :=
  toStrictGrids (column x a b ≫ stepMap (𝟙 _) (δ 2).op)
    ((column_wall x a b).map (Category.comp_id _))
    fun w => by
      refine (stepMap_stepMap _ _ _ _ _).trans ?_
      rw [SimplexCategory.eq_const_of_zero w]
      refine (congrArg (column x a b ≫ ·) (congrArg₂ stepMap (Category.comp_id _)
        (op_comp_vertices (δ 2) rfl))).trans (column_vertex x a b ?_)
      exact Fin.succAbove_ne _ _

theorem grid_comp : grid ≫ gridCells x a ⦋2⦌ = column x a b ≫ stepMap (𝟙 _) (δ 2).op :=
  rfl

/-- The first endomorphism is that of the right wells. -/
theorem grid_right : grid ≫ strictGrids.map (𝟙 _) (δ 2) = right (x := x) (a := a) (b := b) ≫
    filledWells.long := by
  rw [← cancel_mono (gridCells x a ⦋1⦌), Category.assoc, map_comp_gridCells, ← Category.assoc,
    grid_comp]
  exact faces_eq ((comp_stepMap_eq (column_three x a b) (𝟙 _) (δ 2).op rfl rfl (Category.comp_id _)
    (Category.id_comp _)).trans (comp_stepMap_eq (turn_two x a b) (ofFun ![1, 1]) (𝟙 _)
      (Category.id_comp _) (Category.comp_id _) (t' := ofFun ![1, 0])
        (SegalGamma.hom_ext (by decide))
        rfl)) rfl (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)) (Category.comp_id _)
          (Category.id_comp _)

/-- The second endomorphism is that of the left wells. -/
theorem grid_left : grid ≫ strictGrids.map (𝟙 _) (δ 0) = left (x := x) (a := a) (b := b) ≫
    filledWells.long := by
  rw [← cancel_mono (gridCells x a ⦋1⦌), Category.assoc, map_comp_gridCells, ← Category.assoc,
    grid_comp]
  exact faces_eq (comp_stepMap_eq (column_zero x a b) (𝟙 _) (δ 1).op rfl rfl rfl rfl) rfl
    (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)) rfl
    ((diag_comp_δ (Fin.last _)).trans (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)))

/-- Together they are the endomorphism of all wells. -/
theorem grid_both : grid ≫ strictGrids.map (𝟙 _) (δ 1) = both (x := x) (a := a) (b := b) ≫
    filledWells.long := by
  rw [← cancel_mono (gridCells x a ⦋1⦌), Category.assoc, map_comp_gridCells, ← Category.assoc,
    grid_comp]
  exact faces_eq (comp_stepMap_eq (column_one x a b) (𝟙 _) (δ 1).op rfl rfl rfl rfl) rfl
    (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)) rfl
    ((diag_comp_δ (Fin.last _)).trans (Quiver.Hom.unop_inj (by ext i; fin_cases i <;> rfl)))

end AdditionalLemmas.CircleCore.filledPairs

end
