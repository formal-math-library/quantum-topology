/-
Automorphisms of tensor products that respect the units are trivial.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# Twisting by automorphisms that respect the units

An associator twisted by automorphisms of tensor products is the associator as soon as it
satisfies the two triangles with the unit outside; a unit twisted on one side is then not twisted,
and neither is a braiding twisted by automorphisms of its factors that respect the units.

## Main results

* `FactorizationHomology.Bridge.twist_associator_eq`, `braiding_twist_eq`.
-/

universe v u

open CategoryTheory MonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

/-- An associator twisted on both sides is the associator when it satisfies the triangles with
the unit first and, up to an automorphism of the unit, last. -/
theorem twist_associator_eq (a a' : ∀ x y : A, x ⊗ y ≅ x ⊗ y) (c : 𝟙_ A ≅ 𝟙_ A)
    (hl : ∀ y z, ((a (𝟙_ A) y).hom ▷ z) ≫ (α_ _ _ _).hom ≫ (𝟙_ A ◁ (a' y z).hom) ≫
      (λ_ (y ⊗ z)).hom = (λ_ y).hom ▷ z)
    (hr : ∀ x y, ((a x y).hom ▷ 𝟙_ A) ≫ (α_ _ _ _).hom ≫ (x ◁ (a' y (𝟙_ A)).hom) ≫
      (x ◁ ((y ◁ c.hom) ≫ (ρ_ y).hom)) = ((x ⊗ y) ◁ c.hom) ≫ (ρ_ (x ⊗ y)).hom)
    (x y z : A) :
    ((a x y).hom ▷ z) ≫ (α_ x y z).hom ≫ (x ◁ (a' y z).hom) = (α_ x y z).hom := by
  let g : ∀ y : A, y ≅ y := fun y => (λ_ y).symm ≪≫ (a (𝟙_ A) y).symm ≪≫ λ_ y
  have ha' : ∀ y z, (a' y z).hom = (g y).hom ▷ z := fun y z => by
    have h := hl y z
    rw [leftUnitor_naturality, leftUnitor_tensor_hom, Category.assoc,
      Iso.hom_inv_id_assoc] at h
    have h' : ((a (𝟙_ A) y).inv ▷ z) ≫ (λ_ y).hom ▷ z = (λ_ y).hom ▷ z ≫ (a' y z).hom := by
      rw [← cancel_epi ((a (𝟙_ A) y).hom ▷ z), hom_inv_whiskerRight_assoc, h]
    rw [← cancel_epi ((λ_ y).hom ▷ z), ← h', ← comp_whiskerRight, ← comp_whiskerRight]
    simp [g]
  have ha : ∀ x y, (a x y).hom = x ◁ (g y).inv := fun x y => by
    have h := hr x y
    rw [ha', ← whiskerLeft_comp, ← whisker_exchange_assoc, rightUnitor_naturality,
      whiskerLeft_comp, whiskerLeft_comp, ← associator_naturality_right_assoc,
      ← rightUnitor_tensor_hom_assoc, ← whisker_exchange_assoc,
      rightUnitor_naturality_assoc] at h
    have h' := (cancel_epi ((x ⊗ y) ◁ c.hom)).1 h
    rw [← cancel_mono (x ◁ (g y).hom), ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
      ← cancel_epi (ρ_ (x ⊗ y)).hom, h', Category.comp_id]
  rw [ha, ha', ← associator_naturality_middle, ← comp_whiskerRight_assoc, ← whiskerLeft_comp,
    Iso.inv_hom_id, whiskerLeft_id, id_whiskerRight, Category.id_comp]

/-- A braiding followed by automorphisms of its factors is the braiding when it respects the
units. -/
theorem braiding_twist_eq [BraidedCategory A] (s t : ∀ x : A, x ≅ x)
    (hl : ∀ x, (β_ x (𝟙_ A)).hom ≫ ((s (𝟙_ A)).hom ⊗ₘ (t x).hom) ≫ (λ_ x).hom = (ρ_ x).hom)
    (hr : ∀ y, (β_ (𝟙_ A) y).hom ≫ ((s y).hom ⊗ₘ (t (𝟙_ A)).hom) ≫ (ρ_ y).hom = (λ_ y).hom)
    (x y : A) : (β_ x y).hom ≫ ((s y).hom ⊗ₘ (t x).hom) = (β_ x y).hom := by
  have hl' : ∀ x, ((s (𝟙_ A)).hom ⊗ₘ (t x).hom) = 𝟙 _ := fun x => by
    have h := hl x
    rw [← braiding_leftUnitor, cancel_epi, cancel_mono_id] at h
    exact h
  have hr' : ∀ y, ((s y).hom ⊗ₘ (t (𝟙_ A)).hom) = 𝟙 _ := fun y => by
    have h := hr y
    rw [← braiding_rightUnitor, cancel_epi, cancel_mono_id] at h
    exact h
  have ht : (t x).hom = (λ_ x).inv ≫ ((s (𝟙_ A)).inv ▷ x) ≫ (λ_ x).hom := by
    have h : (s (𝟙_ A)).inv ▷ x = 𝟙_ A ◁ (t x).hom := by
      rw [← cancel_epi ((s (𝟙_ A)).hom ▷ x), hom_inv_whiskerRight, ← tensorHom_def, hl']
    rw [h, id_whiskerLeft]
    simp
  have hs : (s y).hom = (ρ_ y).inv ≫ (y ◁ (t (𝟙_ A)).inv) ≫ (ρ_ y).hom := by
    have h : y ◁ (t (𝟙_ A)).inv = (s y).hom ▷ 𝟙_ A := by
      rw [← cancel_mono (y ◁ (t (𝟙_ A)).hom), ← tensorHom_def, hr', whiskerLeft_inv_hom]
    rw [h, whiskerRight_id]
    simp
  have hc : (t (𝟙_ A)).inv ≫ (s (𝟙_ A)).inv = 𝟙 _ := by
    rw [← cancel_epi (t (𝟙_ A)).hom, Iso.hom_inv_id_assoc, ← cancel_epi (s (𝟙_ A)).hom,
      Iso.hom_inv_id, Category.comp_id]
    have h := hl' (𝟙_ A)
    rw [tensorHom_def, whiskerRight_id, id_whiskerLeft, unitors_equal, unitors_inv_equal] at h
    rw [← cancel_epi (ρ_ (𝟙_ A)).hom, ← cancel_mono (ρ_ (𝟙_ A)).inv]
    simpa using h.symm
  have hx : y ◁ (t x).hom = ((ρ_ y).inv ≫ (y ◁ (s (𝟙_ A)).inv) ≫ (ρ_ y).hom) ▷ x := by
    rw [ht]
    simp only [whiskerLeft_comp, comp_whiskerRight, whisker_assoc]
    simp
  rw [tensorHom_def, hx, hs, ← comp_whiskerRight]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← whiskerLeft_comp_assoc, hc]
  simp

end FactorizationHomology.Bridge

end
