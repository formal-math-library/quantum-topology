/-
Changing the columns of a sheet over two families of wells.
-/
import Canon.Lemmas.CircleCore.Columns.PairGrids

/-!
# Columns of sheets over two families of wells

The maps between sheets over two families of wells, sheets over a single family and the
endomorphisms of the plain sheet are compatible with changes of the columns.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

section

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {x : (R.obj (1 : ℕ)).Obj}
  {a a' : SimplexCategory} {b : ℕ} {W : NUpleSimplicialSpace.{u} n}

/-- Steps and labels can be changed before or after the columns. -/
theorem columns_comp_stepMap {m m' : SegalGamma} {b b' : SimplexCategoryᵒᵖ}
    (y : W ⟶ (grids R).obj (m, op a, b)) (φ : a' ⟶ a) (γ : m ⟶ m') (β : b ⟶ b') :
    (y ≫ (grids R).map (𝟙 m ×ₘ φ.op ×ₘ 𝟙 b)) ≫ stepMap γ β =
      (y ≫ stepMap γ β) ≫ (grids R).map (𝟙 m' ×ₘ φ.op ×ₘ 𝟙 b') :=
  map_comp_map_eq (face_comp_line _ _ _).symm

variable (φ : a' ⟶ a)

theorem restrict_comp_toLabelledPairs :
    ColumnSystem.restrict φ ≫ toLabelledPairs (R := R) (x := x) (b := b) =
      toLabelledPairs ≫ ColumnSystem.restrict φ :=
  labelledPairs.hom_ext (columns_comp_stepMap _ φ _ _) (columns_comp_stepMap _ φ _ _)
    (columns_comp_stepMap _ φ _ _) (columns_comp_stepMap _ φ _ _) (columns_comp_stepMap _ φ _ _)
    (columns_comp_stepMap _ φ _ _)

namespace labelledPairs

theorem restrict_comp_right : ColumnSystem.restrict φ ≫ right (R := R) (x := x) (b := b) =
    right ≫ ColumnSystem.restrict φ :=
  labelledWells.hom_ext (columns_comp_stepMap _ φ _ _) (columns_comp_stepMap _ φ _ _)
    (columns_comp_stepMap _ φ _ _)

theorem restrict_comp_left : ColumnSystem.restrict φ ≫ left (R := R) (x := x) (b := b) =
    left ≫ ColumnSystem.restrict φ :=
  labelledWells.hom_ext (columns_comp_stepMap _ φ _ _) (columns_comp_stepMap _ φ _ _)
    (columns_comp_stepMap _ φ _ _)

end labelledPairs

namespace filledPairs

theorem restrict_comp_right : ColumnSystem.restrict φ ≫ right (R := R) (x := x) (b := b) =
    right ≫ ColumnSystem.restrict φ :=
  filledWells.hom_ext (columns_comp_stepMap _ φ _ _) (columns_comp_stepMap _ φ _ _)

theorem restrict_comp_left : ColumnSystem.restrict φ ≫ left (R := R) (x := x) (b := b) =
    left ≫ ColumnSystem.restrict φ :=
  filledWells.hom_ext (columns_comp_stepMap _ φ _ _) (columns_comp_stepMap _ φ _ _)

theorem restrict_comp_both : ColumnSystem.restrict φ ≫ both (R := R) (x := x) (b := b) =
    both ≫ ColumnSystem.restrict φ :=
  filledWells.hom_ext (columns_comp_stepMap _ φ _ _) (columns_comp_stepMap _ φ _ _)

end filledPairs

end

/-- The endomorphisms of both families of wells upon each other in some of the columns. -/
theorem filledPairs.restrict_comp_grid {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 3)}
    {x : (R.obj (1 : ℕ)).Obj} {a a' : SimplexCategory} {b : ℕ} (φ : a' ⟶ a) :
    ColumnSystem.restrict φ ≫ grid (R := R) (x := x) (b := b) = grid ≫ strictGrids.map φ (𝟙 _) := by
  have h : ColumnSystem.restrict φ ≫ column x a' b =
      column x a b ≫ (grids R).map (𝟙 _ ×ₘ φ.op ×ₘ 𝟙 _) :=
    rfl
  rw [← cancel_mono (gridCells x a' ⦋2⦌), Category.assoc, Category.assoc, grid_comp,
    map_comp_gridCells, ← Category.assoc grid, grid_comp, ← Category.assoc, h, op_id]
  exact columns_comp_stepMap _ φ _ _

end AdditionalLemmas.CircleCore

end
