/-
States in a row.
-/
import Canon.Lemmas.CircleCore.Labels.Filling
import Canon.Lemmas.CircleCore.Rows.Row

/-!
# States in a row

A state on several closed curves, possibly with a chain of surfaces above it, can be put into a row
if the curves and the surfaces form one.

## Main results

* `AdditionalLemmas.CircleCore.exists_state_isGroupedRow`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open Published3 (IsInjectivelyFibrant)
open scoped Prod

noncomputable section

namespace AdditionalLemmas.CircleCore

variable {n : ℕ} {R : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)} {m b : ℕ} {a : SimplexCategory}
  {ι : Type} [DecidableEq ι]

/-- **States can be put into a row** below a given row of surfaces. -/
theorem exists_state_isGroupedRow [Finite ι] (hR : IsInjectivelyFibrant (Functor.uncurry.obj R))
    (hR' : IsSymmetricMonoidal R) (h₀ : ∀ K L, Subsingleton (((R.obj (0 : ℕ)).obj K).obj L))
    (γ : Fin m → ι) (s : ι → (a ⟶ ⦋1⦌)) {A X : NUpleSimplicialSpace.{u} n} (i : A ⟶ X) [Mono i]
    {y : A ⟶ (grids R).obj ((m : ℕ), op a, op ⦋b + 1⦌)}
    {v : X ⟶ (grids R).obj ((m : ℕ), op ⦋1⦌, op ⦋b + 1⦌)}
    (hv : ∀ j, IsUnitMap (v ≫ (grids R).map (𝟙 _ ×ₘ vertices 1 j ×ₘ 𝟙 _)))
    (low : IsUnitMap (v ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0)))
    (hy : IsGroupedRow γ s (i ≫ v) y)
    (low' : IsUnitMap (y ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0)))
    {u : X ⟶ (grids R).obj ((m : ℕ), op a, op ⦋b⦌)}
    (hu : IsGroupedRow γ s (v ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op)) u)
    (huy : i ≫ u = y ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op)) :
    ∃ x : X ⟶ (grids R).obj ((m : ℕ), op a, op ⦋b + 1⦌), i ≫ x = y ∧ IsGroupedRow γ s v x ∧
      IsUnitMap (x ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ vertices (b + 1) 0)) ∧
      x ≫ (grids R).map (𝟙 _ ×ₘ 𝟙 _ ×ₘ (SimplexCategory.δ 0).op) = u := by
  let z : X ⟶ (grids R).obj ((m : ℕ), op a, op ⦋0⦌) := v ≫ (grids R).map
    ((SegalGamma.zeroHom _ ≫ SegalGamma.unitHom _) ×ₘ (SimplexCategory.const a ⦋1⦌ 0).op ×ₘ
      vertices (b + 1) 0)
  have hz : IsUnitMap z := isUnitMap_comp_map v (fun _ => rfl) _
  obtain ⟨x, hx, hs, h⟩ := exists_isGroupedRow hR hR' h₀ γ s (stateFaces b) i hv hy
    (u := fun
      | true => u
      | false => z)
    (fun
      | true => hu
      | false => isGroupedRow_of_isUnitMap (hom_ext_of_subsingleton h₀) γ s low hz)
    (fun
      | true => huy
      | false => by
        refine IsUnitMap.eq (hom_ext_of_subsingleton h₀) ?_ low'
        obtain ⟨t, ht⟩ := hz
        exact ⟨i ≫ t, (Category.assoc _ _ _).trans (congrArg (i ≫ ·) ht)⟩)
    fun {c c' d} t t' e => by
      obtain ⟨rfl, h⟩ := stateFaces_comp_eq e
      rw [eq_of_heq h]
  exact ⟨x, hx, hs, (h false).symm ▸ hz, h true⟩

end AdditionalLemmas.CircleCore

end
