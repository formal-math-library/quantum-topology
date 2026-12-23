/-
Labels of sheets with wells in a row.
-/
import Canon.Lemmas.CircleCore.Labels.WellCells
import Canon.Lemmas.CircleCore.Rows.States

/-!
# Labels of sheets with wells in a row

States in a row are states in the wells of a sheet with several columns.

## Main definitions

* `AdditionalLemmas.CircleCore.IsRow.states`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {R : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {x : (R.obj (1 : ℕ)).Obj}
  {X : NUpleSimplicialSpace.{0} 1} {m a b : ℕ}

/-- A map that is constant at the cell of the unit does not depend on the object `x`. -/
theorem IsUnitMap.eq_constAt (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
    {k : SegalGamma} {a b : SimplexCategoryᵒᵖ} {g : X ⟶ (grids R).obj (k, a, b)} (hg : IsUnitMap g)
    {r : @Quiver.Hom SegalGamma _ (1 : ℕ) k} (hr : ∀ y, r.hom.toFun y = 0) :
    g = constAt x r a b X :=
  hg.eq (hom_ext_of_subsingleton h₀)
    (isUnitMap_comp_map (toPoint X ≫ ColumnSystem.gridPoint x) hr _)

/-- **States in a row as states in a sheet.** -/
def IsRow.states (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
    {s : Fin m → (⦋a⦌ ⟶ ⦋1⦌)} {v : X ⟶ (grids R).obj ((m : ℕ), op ⦋1⦌, op ⦋b + 1⦌)}
    {y : X ⟶ (grids R).obj ((m : ℕ), op ⦋a⦌, op ⦋b + 1⦌)} (h : IsRow s v y)
    (low : IsUnitMap (y ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0)))
    (g : @Quiver.Hom SegalGamma _ m (1 : ℕ)) {t : X ⟶ (grids R).obj ((1 : ℕ), op ⦋a⦌, op ⦋b⦌)}
    (ht : (y ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op)) ≫
      (grids R).map (g ×ₘ 𝟙 _ ×ₘ 𝟙 _) = t) : States x a b t where
  cell := y ≫ (grids R).map (g ×ₘ 𝟙 _ ×ₘ 𝟙 _)
  upper := (map_comp_map_eq (label_comp_step _ _)).trans ht
  low := by
    refine Eq.trans (map_comp_map_eq (label_comp_step _ _)) ?_
    exact (low.comp_map g _).eq_constAt h₀ fun _ => rfl
  wall l := by
    refine IsUnitMap.eq_constAt h₀ ?_ fun _ => rfl
    have e := comp_map_comp_map y (g ×ₘ 𝟙 (op ⦋a⦌) ×ₘ 𝟙 (op ⦋b + 1⦌)) (𝟙 _ ×ₘ l.op ×ₘ 𝟙 _)
      (h := g ×ₘ l.op ×ₘ 𝟙 _) (Prod.ext (Category.comp_id _)
        (Prod.ext (Category.id_comp _) (Category.comp_id _)))
    exact e.symm ▸ h.isUnitMap g l

end AdditionalLemmas.CircleCore

end
