/-
The canonical maps to the tensor product given by coproducts.
-/
import Mathlib.CategoryTheory.Monoidal.OfHasFiniteProducts

/-!
# The monoidal structure given by finite coproducts

## Main results

* `ComplementaryLemmas.exists_isColimit_tensor`: the tensor product is a coproduct by the canonical maps.
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace ComplementaryLemmas

attribute [local instance] monoidalOfHasFiniteCoproducts

/-- For the monoidal structure of finite coproducts, the canonical maps from two objects to their
tensor product make it a coproduct. -/
theorem exists_isColimit_tensor {C : Type u} [Category.{v} C] [HasInitial C]
    [HasBinaryCoproducts C] (x y : C) : ∃ (i : x ⟶ x ⊗ y) (j : y ⟶ x ⊗ y),
      (ρ_ x).hom ≫ i = x ◁ initial.to y ∧ (λ_ y).hom ≫ j = initial.to x ▷ y ∧
        Nonempty (IsColimit (BinaryCofan.mk i j)) := by
  refine ⟨coprod.inl, coprod.inr, ?_, ?_, ⟨coprodIsCoprod x y⟩⟩
  · rw [← Iso.eq_inv_comp]
    exact ((coprod.inl_map (𝟙 x) (initial.to y)).trans (Category.id_comp _)).symm
  · rw [← Iso.eq_inv_comp]
    exact ((coprod.inr_map (initial.to x) (𝟙 y)).trans (Category.id_comp _)).symm

end ComplementaryLemmas
