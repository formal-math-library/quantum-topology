/-
Loops on the module categories of a symmetric category.
-/
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Loops on the module categories of a symmetric category

A monoidal automorphism `s` of the identity functor of a symmetric category `A` acts on every left
module category over `A`.  This action obeys the laws of a disc that is carried round an annulus.

* `Supplements.AnnulusTensor.laws_of_symmetric`
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace Supplements.AnnulusTensor

/-- Over a symmetric category the action of a monoidal automorphism `s` of the identity functor is
natural and obeys the two laws of a disc that is carried round an annulus. -/
theorem laws_of_symmetric {A : Type*} [Category* A] [MonoidalCategory A] [SymmetricCategory A]
    {M : Type*} [Category* M] [MonoidalLeftAction A M] {ν : ∀ (a : A) (m : M), a ⊙ₗ m ≅ a ⊙ₗ m}
    {s : ∀ a : A, a ⟶ a} (hν : ∀ a m, (ν a m).hom = s a ⊵ₗ m)
    (hs : ∀ {a b : A} (f : a ⟶ b), f ≫ s b = s a ≫ f) (ht : ∀ a b : A, s (a ⊗ b) = s a ⊗ₘ s b) :
    (∀ {a b : A} {m n : M} (f : a ⟶ b) (g : m ⟶ n),
      (f ⊙ₗₘ g) ≫ (ν b n).hom = (ν a m).hom ≫ (f ⊙ₗₘ g)) ∧
    (∀ (a b : A) (m : M), a ⊴ₗ (ν b m).hom =
      (αₗ a b m).inv ≫ (β_ b a).inv ⊵ₗ m ≫ (αₗ b a m).hom ≫ (ν b (a ⊙ₗ m)).hom ≫
        (αₗ b a m).inv ≫ (β_ a b).inv ⊵ₗ m ≫ (αₗ a b m).hom) ∧
    ∀ (a b : A) (m : M), (ν (a ⊗ b) m).hom =
      (β_ a b).hom ⊵ₗ m ≫ (β_ b a).hom ⊵ₗ m ≫ (αₗ a b m).hom ≫ a ⊴ₗ (ν b m).hom ≫
        (ν a (b ⊙ₗ m)).hom ≫ (αₗ a b m).inv := by
  simp only [hν]
  refine ⟨fun {a b m n} f g => ?_, fun a b m => ?_, fun a b m => ?_⟩
  · rw [actionHom_def', Category.assoc, ← comp_actionHomLeft, hs, comp_actionHomLeft,
      action_exchange_assoc]
  · have h : (β_ b a).inv ≫ s b ▷ a ≫ (β_ a b).inv = a ◁ s b := by
      rw [← SymmetricCategory.braiding_swap_eq_inv_braiding b a]
      simp
    have h' : a ⊴ₗ s b ⊵ₗ m = (αₗ a b m).inv ≫ (a ◁ s b) ⊵ₗ m ≫ (αₗ a b m).hom := by simp
    rw [h', ← h]
    simp only [comp_actionHomLeft, whiskerRight_actionHomLeft, Category.assoc]
  · have h : (β_ a b).hom ⊵ₗ m ≫ (β_ b a).hom ⊵ₗ m = 𝟙 _ := by
      rw [← comp_actionHomLeft, SymmetricCategory.symmetry, id_actionHomLeft]
    rw [ht, tensorHom_def', reassoc_of% h]
    simp

end Supplements.AnnulusTensor
