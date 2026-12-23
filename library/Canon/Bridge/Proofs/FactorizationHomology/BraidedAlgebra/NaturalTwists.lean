/-
Automorphisms of a monoidal structure that respect the triangles.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Twists of the structure isomorphisms

An associator twisted by automorphisms of the tensor products is the associator once the
triangles with the unit first and last hold; with the triangle in the middle the twist of the
right unitor is then trivial. A braiding twisted by automorphisms of the objects is the
braiding once the two triangles of the braiding and the unit hold.

## Main results

* `FactorizationHomology.Bridge.twistedAssociator_eq`, `unitTwist_eq_id`, `twistedBraiding_eq`.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- Automorphisms of the factors on both sides of the associator, moved to the two products. -/
theorem tensorIso_associator_eq {a b c : A} (Φ : a ⊗ b ≅ a ⊗ b) (Ψ : c ≅ c) (Ψ' : a ≅ a)
    (Φ' : b ⊗ c ≅ b ⊗ c) :
    (Φ.hom ⊗ₘ Ψ.hom) ≫ (α_ a b c).hom ≫ (Ψ'.inv ⊗ₘ Φ'.inv) =
      (Φ ≪≫ whiskerRightIso Ψ'.symm b).hom ▷ c ≫ (α_ a b c).hom ≫
        a ◁ (whiskerLeftIso b Ψ ≪≫ Φ'.symm).hom := by
  rw [tensorHom_def, tensorHom_def]
  simp only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.symm_hom,
    comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_left_assoc, associator_naturality_right_assoc, whisker_exchange_assoc]

/-- Automorphisms on both sides of the braiding, moved before it. -/
theorem tensorIso_braiding_eq [BraidedCategory A] {a b : A} (P T : a ≅ a) (Q S : b ≅ b) :
    (P.hom ⊗ₘ Q.hom) ≫ (β_ a b).hom ≫ (S.inv ⊗ₘ T.inv) =
      ((P ≪≫ T.symm).hom ⊗ₘ (Q ≪≫ S.symm).hom) ≫ (β_ a b).hom := by
  rw [← BraidedCategory.braiding_naturality, tensorHom_comp_tensorHom_assoc]
  rfl

/-- An associator twisted by automorphisms is the associator, by two triangles. -/
theorem twistedAssociator_eq {X X' : ∀ a b : A, a ⊗ b ≅ a ⊗ b} (k : 𝟙_ A ≅ 𝟙_ A)
    (first : ∀ a b : A, ((X (𝟙_ A) a).hom ▷ b ≫ (α_ (𝟙_ A) a b).hom ≫ 𝟙_ A ◁ (X' a b).hom) ≫
      (λ_ (a ⊗ b)).hom = (λ_ a).hom ▷ b)
    (last : ∀ a b : A, ((X a b).hom ▷ 𝟙_ A ≫ (α_ a b (𝟙_ A)).hom ≫ a ◁ (X' b (𝟙_ A)).hom) ≫
      a ◁ (b ◁ k.hom ≫ (ρ_ b).hom) = (a ⊗ b) ◁ k.hom ≫ (ρ_ (a ⊗ b)).hom)
    (a b c : A) :
    (X a b).hom ▷ c ≫ (α_ a b c).hom ≫ a ◁ (X' b c).hom = (α_ a b c).hom := by
  let h : ∀ a : A, a ≅ a := fun a => (λ_ a).symm ≪≫ X (𝟙_ A) a ≪≫ λ_ a
  have e₁ : ∀ a b : A, (X' a b).hom = (h a).inv ▷ b := by
    intro a b
    have e := first a b
    rw [Category.assoc, Category.assoc, leftUnitor_naturality, leftUnitor_tensor_hom,
      Category.assoc, Iso.hom_inv_id_assoc] at e
    have e' : ((λ_ a).inv ≫ (X (𝟙_ A) a).hom ≫ (λ_ a).hom) ▷ b ≫ (X' a b).hom = 𝟙 (a ⊗ b) := by
      rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, e,
        ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
    rw [← cancel_epi ((h a).hom ▷ b), ← comp_whiskerRight, (h a).hom_inv_id, id_whiskerRight]
    exact e'
  have e₂ : ∀ a b : A, (X a b).hom = a ◁ (h b).hom := by
    intro a b
    have e := last a b
    rw [e₁, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← whisker_exchange_assoc, rightUnitor_naturality,
      MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp] at e
    have e' : (X a b).hom ▷ 𝟙_ A ≫ (a ⊗ b) ◁ k.hom ≫ (ρ_ (a ⊗ b)).hom ≫ a ◁ (h b).inv =
        (a ⊗ b) ◁ k.hom ≫ (ρ_ (a ⊗ b)).hom := by
      rw [rightUnitor_tensor_hom, associator_naturality_right_assoc] at e
      rw [rightUnitor_tensor_hom, Category.assoc, associator_naturality_right_assoc,
        associator_naturality_right_assoc]
      exact e
    rw [← whisker_exchange_assoc, rightUnitor_naturality_assoc, cancel_epi] at e'
    replace e' : (X a b).hom ≫ a ◁ (h b).inv = 𝟙 (a ⊗ b) :=
      (cancel_epi (ρ_ (a ⊗ b)).hom).1 (e'.trans (Category.comp_id _).symm)
    rw [← cancel_mono (a ◁ (h b).inv), ← MonoidalCategory.whiskerLeft_comp, (h b).hom_inv_id,
      MonoidalCategory.whiskerLeft_id]
    exact e'
  rw [e₁, e₂, associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
    ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Category.comp_id]

/-- A twist of the right unitor respecting the middle triangle is trivial. -/
theorem unitTwist_eq_id (k : 𝟙_ A ⟶ 𝟙_ A)
    (middle : (α_ (𝟙_ A) (𝟙_ A) (𝟙_ A)).hom ≫ 𝟙_ A ◁ (λ_ (𝟙_ A)).hom =
      (𝟙_ A ◁ k ≫ (ρ_ (𝟙_ A)).hom) ▷ 𝟙_ A) :
    k = 𝟙 _ := by
  rw [triangle] at middle
  have e := (whiskerRight_iff _ _).1 middle
  rw [← Category.id_comp (ρ_ (𝟙_ A)).hom] at e
  have e' : 𝟙_ A ◁ k = 𝟙_ A ◁ 𝟙 (𝟙_ A) := by
    rw [MonoidalCategory.whiskerLeft_id]
    exact ((cancel_mono _).1 (by simpa using e)).symm
  exact (whiskerLeft_iff _ _).1 e'

/-- A braiding twisted by natural automorphisms is the braiding, by the triangles at the unit. -/
theorem twistedBraiding_eq [BraidedCategory A] {V U : ∀ a : A, a ≅ a}
    (left : ∀ a : A, (((V (𝟙_ A)).hom ⊗ₘ (U a).hom) ≫ (β_ (𝟙_ A) a).hom) ≫ (ρ_ a).hom =
      (λ_ a).hom)
    (right : ∀ a : A, (((V a).hom ⊗ₘ (U (𝟙_ A)).hom) ≫ (β_ a (𝟙_ A)).hom) ≫ (λ_ a).hom =
      (ρ_ a).hom)
    (a b : A) : ((V a).hom ⊗ₘ (U b).hom) ≫ (β_ a b).hom = (β_ a b).hom := by
  simp only [Category.assoc, braiding_leftUnitor, braiding_rightUnitor] at left right
  have eV : ∀ a : A, (V a).hom = (ρ_ a).inv ≫ a ◁ (U (𝟙_ A)).inv ≫ (ρ_ a).hom := by
    intro a
    have e := right a
    rw [tensorHom_def', Category.assoc, rightUnitor_naturality] at e
    rw [← cancel_epi (ρ_ a).hom, Iso.hom_inv_id_assoc, ← cancel_epi (a ◁ (U (𝟙_ A)).hom), e,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
  have eV₁ : (V (𝟙_ A)).hom = (U (𝟙_ A)).inv := by
    rw [eV, ← unitors_equal, leftUnitor_naturality, ← unitors_inv_equal, Iso.inv_hom_id_assoc]
  have eU : ∀ b : A, (U b).hom = (λ_ b).inv ≫ (U (𝟙_ A)).hom ▷ b ≫ (λ_ b).hom := by
    intro b
    have e := left b
    rw [tensorHom_def, eV₁, Category.assoc, leftUnitor_naturality] at e
    rw [← cancel_epi (λ_ b).hom, Iso.hom_inv_id_assoc, ← cancel_epi ((U (𝟙_ A)).inv ▷ b), e,
      ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  have key : a ◁ (U b).hom = ((ρ_ a).inv ≫ a ◁ (U (𝟙_ A)).hom ≫ (ρ_ a).hom) ▷ b := by
    rw [eU]
    simp
  have e : (V a).hom ⊗ₘ (U b).hom = 𝟙 (a ⊗ b) := by
    rw [tensorHom_def, key, eV, ← comp_whiskerRight]
    simp [← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [e, Category.id_comp]

end FactorizationHomology.Bridge

end
