import Canon.InfinityCat.NerveHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Natural transformations on the nerve of a category

A natural transformation from the identity of a category to an endofunctor is a natural
transformation of functors of ∞-categories on the nerve.

## Main result

* `AdditionalLemmas.exists_transformation_nerve`.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace AdditionalLemmas

/-- A natural transformation from the identity of a category to an endofunctor `L`, as a map
`nerve C ⊗ Δ[1] ⟶ nerve C` with the same components. -/
theorem exists_transformation_nerve {C : Type u} [Category.{v} C] {L : C ⥤ C} (η : 𝟭 C ⟶ L) :
    ∃ h : nerve C ⊗ Δ[1] ⟶ nerve C, ι₀ ≫ h = 𝟙 _ ∧ ι₁ ≫ h = nerveMap L ∧
      ∀ x, yonedaEquiv (lift (const x) (𝟙 Δ[1]) ≫ h) =
        (nerve.homEquiv.symm (η.app (nerveEquiv x)) : Edge x ((nerveMap L).app _ x)).edge := by
  refine ⟨InfinityCat.nerveHomotopy η, InfinityCat.ι₀_nerveHomotopy η,
    InfinityCat.ι₁_nerveHomotopy η, fun x => ComposableArrows.ext₁ rfl rfl ?_⟩
  refine Eq.trans (b := η.app (x.obj 0) ≫ L.map (x.map (𝟙 _))) rfl ?_
  rw [x.map_id, L.map_id, Category.comp_id]
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end AdditionalLemmas
