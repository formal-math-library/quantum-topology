/-
Duals of sums in monoidal categories.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals of sums

* `CategoryTheory.ExactPairing.ofSum`: let the objects `x s` with right duals `y s` cover `a`, and let
  `z` be seen by the `y s`; an evaluation and a coevaluation of `a` and `z` which come from those of
  the `x s` and `y s` form a pairing.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {a z : C} {J : Type*} {x y : J → C}
  [∀ s, ExactPairing (x s) (y s)]

/-- The dual of a sum is the sum of the duals. -/
abbrev ExactPairing.ofSum (i : ∀ s, x s ⟶ a) (p : ∀ s, z ⟶ y s)
    (hi : ∀ {f g : a ⟶ a}, (∀ s, i s ≫ f = i s ≫ g) → f = g)
    (hp : ∀ {f g : z ⟶ z}, (∀ s, f ≫ p s = g ≫ p s) → f = g) (c : 𝟙_ C ⟶ a ⊗ z)
    (e : z ⊗ a ⟶ 𝟙_ C) (hc : ∀ s, c ≫ a ◁ p s = η_ (x s) (y s) ≫ i s ▷ y s)
    (he : ∀ s, z ◁ i s ≫ e = p s ▷ x s ≫ ε_ (x s) (y s)) : ExactPairing a z where
  coevaluation' := c
  evaluation' := e
  evaluation_coevaluation' := by
    rw [← cancel_epi (λ_ a).inv, ← cancel_mono (ρ_ a).hom]
    refine hi fun s => ?_
    calc i s ≫ ((λ_ a).inv ≫ c ▷ a ≫ (α_ a z a).hom ≫ a ◁ e) ≫ (ρ_ a).hom =
          (λ_ _).inv ≫ (𝟙_ C ◁ i s ≫ c ▷ a) ≫ (α_ a z a).hom ≫ a ◁ e ≫ (ρ_ a).hom := by simp
      _ = (λ_ _).inv ≫ c ▷ x s ≫ (α_ _ _ _).hom ≫ a ◁ (z ◁ i s ≫ e) ≫ (ρ_ a).hom := by
        rw [whisker_exchange]
        simp
      _ = (λ_ _).inv ≫ (c ≫ a ◁ p s) ▷ x s ≫ (α_ _ _ _).hom ≫ a ◁ ε_ (x s) (y s) ≫
          (ρ_ a).hom := by
        rw [he]
        simp
      _ = (λ_ _).inv ≫ η_ (x s) (y s) ▷ x s ≫ (α_ _ _ _).hom ≫
          (i s ▷ (y s ⊗ x s) ≫ a ◁ ε_ (x s) (y s)) ≫ (ρ_ a).hom := by
        rw [hc]
        simp
      _ = (λ_ _).inv ≫ (η_ (x s) (y s) ▷ x s ≫ (α_ _ _ _).hom ≫ x s ◁ ε_ (x s) (y s)) ≫
          (ρ_ _).hom ≫ i s := by
        rw [← whisker_exchange]
        simp
      _ = _ := by
        rw [ExactPairing.evaluation_coevaluation]
        simp
  coevaluation_evaluation' := by
    rw [← cancel_epi (ρ_ z).inv, ← cancel_mono (λ_ z).hom]
    refine hp fun s => ?_
    calc (((ρ_ z).inv ≫ z ◁ c ≫ (α_ z a z).inv ≫ e ▷ z) ≫ (λ_ z).hom) ≫ p s =
          (ρ_ z).inv ≫ z ◁ c ≫ (α_ z a z).inv ≫ (e ▷ z ≫ 𝟙_ C ◁ p s) ≫ (λ_ _).hom := by simp
      _ = (ρ_ z).inv ≫ z ◁ (c ≫ a ◁ p s) ≫ (α_ _ _ _).inv ≫ e ▷ y s ≫ (λ_ _).hom := by
        rw [← whisker_exchange]
        simp
      _ = (ρ_ z).inv ≫ z ◁ η_ (x s) (y s) ≫ (α_ _ _ _).inv ≫ (z ◁ i s ≫ e) ▷ y s ≫
          (λ_ _).hom := by
        rw [hc]
        simp
      _ = (ρ_ z).inv ≫ (z ◁ η_ (x s) (y s) ≫ p s ▷ (x s ⊗ y s)) ≫ (α_ _ _ _).inv ≫
          ε_ (x s) (y s) ▷ y s ≫ (λ_ _).hom := by
        rw [he]
        simp
      _ = p s ≫ (ρ_ _).inv ≫ (y s ◁ η_ (x s) (y s) ≫ (α_ _ _ _).inv ≫ ε_ (x s) (y s) ▷ y s) ≫
          (λ_ _).hom := by
        rw [whisker_exchange]
        simp
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation]
        simp

end CategoryTheory
