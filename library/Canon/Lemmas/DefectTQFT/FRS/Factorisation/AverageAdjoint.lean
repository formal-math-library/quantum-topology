/-
The averaging is its own adjoint.
-/
import Canon.Lemmas.TensorCat.FRS.CentralHom
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The averaging is its own adjoint

Two morphisms `Z ⟶ A` and `Z' ⟶ A` are paired through a copairing of `Z` and `Z'` and an invariant
symmetric form on `A`. Averaging one of them or the other gives the same value.

* `TensorCat.average_adjoint`: the two values agree.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj BraidedCategory

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  {A Z Z' : C} [MonObj A]

/-- **Averaging is self-adjoint.** The strand of `A` is unlinked from the copairing `κ`, and the
copairing `b` of `A` slides past `Z'` and is invariant under the rotation `t`, as the form is. -/
theorem average_adjoint {χ : A ⊗ Z ⟶ Z ⊗ A} (χ' : A ⊗ Z' ≅ Z' ⊗ A) (κ : 𝟙_ C ⟶ Z ⊗ Z')
    {b : 𝟙_ C ⟶ A ⊗ A} (p : A ⟶ 𝟙_ C) (t : A ⟶ A)
    (hκ : (ρ_ A).inv ≫ A ◁ κ ≫ (α_ A Z Z').inv ≫ χ ▷ Z' ≫ (α_ Z A Z').hom =
      (λ_ A).inv ≫ κ ▷ A ≫ (α_ Z Z' A).hom ≫ Z ◁ χ'.inv)
    (hslide : (λ_ Z').inv ≫ b ▷ Z' ≫ (α_ A A Z').hom ≫ A ◁ χ'.hom ≫ (α_ A Z' A).inv ≫
      χ'.hom ▷ A ≫ (α_ Z' A A).hom = (ρ_ Z').inv ≫ Z' ◁ b)
    (hp : t ▷ A ≫ (β_ A A).hom ≫ μ[A] ≫ p = μ[A] ≫ p)
    (hb : b ≫ t ▷ A ≫ (β_ A A).hom = b) (f : Z ⟶ A) (g : Z' ⟶ A) :
    κ ≫ (average χ b f ⊗ₘ g) ≫ μ[A] ≫ p = κ ≫ (f ⊗ₘ average χ'.hom b g) ≫ μ[A] ≫ p := by
  set n : A ⟶ A := ((ρ_ A).inv ≫ A ◁ κ ≫ (α_ A Z Z').inv ≫ χ ▷ Z' ≫ (α_ Z A Z').hom) ≫
    f ▷ (A ⊗ Z') ≫ A ◁ (A ◁ g ≫ μ[A]) ≫ μ[A] with hn
  have hl : κ ≫ (average χ b f ⊗ₘ g) ≫ μ[A] ≫ p = b ≫ A ◁ n ≫ μ[A] ≫ p := by
    have e : (μ[A] ▷ A ≫ μ[A]) = (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A] := MonObj.mul_assoc A
    calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ κ ≫ b ▷ (Z ⊗ Z')) ⊗≫ A ◁ χ ▷ Z' ⊗≫ A ◁ (f ▷ A) ▷ Z' ⊗≫
          ((A ◁ μ[A]) ▷ Z' ≫ μ[A] ▷ Z' ≫ A ◁ g) ≫ μ[A] ≫ p := by
          rw [MonoidalCategory.tensorHom_def, average]
          monoidal
      _ = 𝟙 _ ⊗≫ b ⊗≫ (A ⊗ A) ◁ κ ⊗≫ A ◁ χ ▷ Z' ⊗≫ A ◁ (f ▷ A) ▷ Z' ⊗≫
          ((A ◁ μ[A]) ▷ Z' ≫ (A ⊗ A) ◁ g ≫ μ[A] ▷ A) ≫ μ[A] ≫ p := by
          rw [whisker_exchange b, ← whisker_exchange μ[A] g]
          monoidal
      _ = 𝟙 _ ⊗≫ b ⊗≫ (A ⊗ A) ◁ κ ⊗≫ A ◁ χ ▷ Z' ⊗≫ A ◁ (f ▷ A) ▷ Z' ⊗≫
          (A ◁ μ[A] ▷ Z' ≫ A ◁ A ◁ g) ⊗≫ ((μ[A] ▷ A ≫ μ[A]) ≫ p) := by monoidal
      _ = 𝟙 _ ⊗≫ b ⊗≫ (A ⊗ A) ◁ κ ⊗≫ A ◁ χ ▷ Z' ⊗≫ A ◁ (f ▷ A) ▷ Z' ⊗≫
          A ◁ (μ[A] ▷ Z' ≫ A ◁ g) ⊗≫ A ◁ μ[A] ≫ μ[A] ≫ p := by
          rw [e]
          monoidal
      _ = 𝟙 _ ⊗≫ b ⊗≫ (A ⊗ A) ◁ κ ⊗≫ A ◁ χ ▷ Z' ⊗≫ A ◁ (f ▷ A) ▷ Z' ⊗≫
          A ◁ ((A ⊗ A) ◁ g ⊗≫ (μ[A] ▷ A ≫ μ[A])) ≫ μ[A] ≫ p := by
          rw [← whisker_exchange μ[A] g]
          monoidal
      _ = _ := by
          rw [e, hn]
          monoidal
  have hr : κ ≫ (f ⊗ₘ average χ'.hom b g) ≫ μ[A] ≫ p = b ≫ n ▷ A ≫ μ[A] ≫ p := by
    have hs : (λ_ Z').inv ≫ b ▷ Z' ≫ (α_ A A Z').hom ≫ A ◁ χ'.hom =
        (ρ_ Z').inv ≫ Z' ◁ b ≫ (α_ Z' A A).inv ≫ χ'.inv ▷ A ≫ (α_ A Z' A).hom := by
      rw [← reassoc_of% hslide, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
        id_whiskerRight, Category.id_comp, Iso.inv_hom_id, Category.comp_id]
    have e : (A ◁ μ[A] ≫ μ[A]) = (α_ A A A).inv ≫ μ[A] ▷ A ≫ μ[A] := MonObj.mul_assoc_flip A
    calc _ = κ ⊗≫ Z ◁ ((λ_ Z').inv ≫ b ▷ Z' ≫ (α_ A A Z').hom ≫ A ◁ χ'.hom) ⊗≫
          (Z ◁ (A ◁ g ▷ A ⊗≫ A ◁ μ[A] ≫ μ[A]) ≫ f ▷ A) ≫ μ[A] ≫ p := by
          rw [MonoidalCategory.tensorHom_def', average]
          monoidal
      _ = 𝟙 _ ⊗≫ (κ ▷ 𝟙_ C ≫ (Z ⊗ Z') ◁ b) ⊗≫ Z ◁ χ'.inv ▷ A ⊗≫
          f ▷ (A ⊗ Z' ⊗ A) ⊗≫ A ◁ A ◁ g ▷ A ⊗≫ A ◁ (A ◁ μ[A] ≫ μ[A]) ≫ μ[A] ≫ p := by
          rw [hs, whisker_exchange f]
          monoidal
      _ = 𝟙 _ ⊗≫ b ⊗≫ ((λ_ A).inv ≫ κ ▷ A ≫ (α_ Z Z' A).hom ≫ Z ◁ χ'.inv) ▷ A ⊗≫
          f ▷ (A ⊗ Z' ⊗ A) ⊗≫ A ◁ A ◁ g ▷ A ⊗≫
            A ◁ μ[A] ▷ A ⊗≫ (A ◁ μ[A] ≫ μ[A]) ≫ p := by
          rw [← whisker_exchange]
          conv_lhs => rw [e]
          monoidal
      _ = _ := by
          rw [← hκ, e, hn]
          monoidal
  rw [hl, hr]
  conv_lhs => rw [← hp]
  rw [whisker_exchange_assoc, braiding_naturality_right_assoc, reassoc_of% hb]

end TensorCat
