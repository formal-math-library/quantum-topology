import Mathlib.CategoryTheory.EpiMono
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Maps out of units with an invertible tensor product

In a monoidal category, if the tensor product of two maps out of objects isomorphic to the unit is
invertible, then so is each of them: the second is a split monomorphism, so tensoring it on the
left is one, and it is split epi as well, being the last of two maps with invertible composite.

## Main results

* `CategoryTheory.isIso_of_isIso_tensorHom`.
-/

namespace CategoryTheory

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two maps out of objects isomorphic to the unit are invertible when their tensor product is. -/
theorem isIso_of_isIso_tensorHom {A B M N : C} (eA : A ≅ 𝟙_ C) (eB : B ≅ 𝟙_ C) (a : A ⟶ M)
    (b : B ⟶ N) [IsIso (a ⊗ₘ b)] : IsIso a ∧ IsIso b := by
  have ha : ∀ {X Y : C} (f : X ⟶ Y),
      f = (ρ_ X).inv ≫ X ◁ eB.inv ≫ f ▷ B ≫ Y ◁ eB.hom ≫ (ρ_ Y).hom := fun f => by
    rw [← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, rightUnitor_naturality,
      Iso.inv_hom_id_assoc]
  have hb : ∀ {X Y : C} (f : X ⟶ Y),
      f = (λ_ X).inv ≫ eA.inv ▷ X ≫ A ◁ f ≫ eA.hom ▷ Y ≫ (λ_ Y).hom := fun f => by
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  have h₁ : IsSplitMono (A ◁ b) :=
    ⟨⟨⟨a ▷ N ≫ inv (a ⊗ₘ b), by
      rw [← Category.assoc, ← tensorHom_def', IsIso.hom_inv_id]⟩⟩⟩
  have h₂ : IsSplitMono b := by
    rw [hb b]
    infer_instance
  have h₃ : IsSplitMono (M ◁ b) :=
    ⟨⟨⟨M ◁ retraction b, by
      rw [← MonoidalCategory.whiskerLeft_comp, IsSplitMono.id, MonoidalCategory.whiskerLeft_id]⟩⟩⟩
  have h₄ : IsSplitEpi (M ◁ b) :=
    ⟨⟨⟨inv (a ⊗ₘ b) ≫ a ▷ B, by
      rw [Category.assoc, ← tensorHom_def, IsIso.inv_hom_id]⟩⟩⟩
  have h₅ : IsIso (M ◁ b) := isIso_of_mono_of_isSplitEpi _
  have h₆ : IsIso (a ▷ B) := by
    have : IsIso (a ▷ B ≫ M ◁ b) := by
      rw [← tensorHom_def]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (M ◁ b)
  have h₇ : IsIso a := by
    rw [ha a]
    infer_instance
  have h₈ : IsIso (A ◁ b) := by
    have : IsIso (A ◁ b ≫ a ▷ N) := by
      rw [← tensorHom_def']
      infer_instance
    exact IsIso.of_isIso_comp_right _ (a ▷ N)
  refine ⟨h₇, ?_⟩
  rw [hb b]
  infer_instance

end CategoryTheory
