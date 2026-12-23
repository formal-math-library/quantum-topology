/-
Idempotent endomorphisms of identities are invariant under equivalence.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Idempotents of identity 1-morphisms

* `DefectTQFT.Walls.forall_idempotent_of_equivalence`: for equivalent objects of a bicategory
  with absorbing endomorphisms of their identities, when one identity has no idempotent
  endomorphisms but the absorbing one and the identity, neither has the other.
-/

universe w v u

open CategoryTheory Bicategory

namespace DefectTQFT.Walls

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- Whiskering with an equivalence from the left is injective on endomorphisms of the identity. -/
theorem whiskerLeft_injective_of_equivalence (e : Bicategory.Equivalence a b) {x y : 𝟙 b ⟶ 𝟙 b}
    (h : e.hom ◁ x = e.hom ◁ y) : x = y := by
  have key : ∀ t : 𝟙 b ⟶ 𝟙 b, t = 𝟙 _ ⊗≫ e.counit.inv ▷ 𝟙 b ⊗≫ e.inv ◁ (e.hom ◁ t) ⊗≫
      e.counit.hom ▷ 𝟙 b ⊗≫ 𝟙 _ := by
    intro t
    symm
    calc _ = 𝟙 _ ⊗≫ e.counit.inv ▷ 𝟙 b ⊗≫
          ((e.inv ≫ e.hom) ◁ t ≫ e.counit.hom ▷ 𝟙 b) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ ((e.counit.inv ≫ e.counit.hom) ▷ 𝟙 b ≫ 𝟙 b ◁ t) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = t := by rw [e.counit.inv_hom_id]; bicategory
  rw [key x, key y, h]

/-- Whiskering with an equivalence from the right is injective on endomorphisms of a 1-morphism. -/
theorem whiskerRight_injective_of_equivalence (e : Bicategory.Equivalence a b) {f : a ⟶ b}
    {x y : f ⟶ f} (h : x ▷ e.inv = y ▷ e.inv) : x = y := by
  have key : ∀ t : f ⟶ f, t = 𝟙 _ ⊗≫ f ◁ e.counit.inv ⊗≫ (t ▷ e.inv) ▷ e.hom ⊗≫
      f ◁ e.counit.hom ⊗≫ 𝟙 _ := by
    intro t
    symm
    calc _ = 𝟙 _ ⊗≫ f ◁ e.counit.inv ⊗≫
          (t ▷ (e.inv ≫ e.hom) ≫ f ◁ e.counit.hom) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (f ◁ (e.counit.inv ≫ e.counit.hom) ≫ t ▷ 𝟙 b) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = t := by rw [e.counit.inv_hom_id]; bicategory
  rw [key x, key y, h]

/-- An endomorphism of the identity of `b` carried to `a` along an equivalence. -/
def transportEnd (e : Bicategory.Equivalence a b) (x : 𝟙 b ⟶ 𝟙 b) : 𝟙 a ⟶ 𝟙 a :=
  e.unit.hom ≫ ((ρ_ e.hom).inv ≫ e.hom ◁ x ≫ (ρ_ e.hom).hom) ▷ e.inv ≫ e.unit.inv

/-- Transport respects composition. -/
theorem transportEnd_comp (e : Bicategory.Equivalence a b) (x y : 𝟙 b ⟶ 𝟙 b) :
    transportEnd e x ≫ transportEnd e y = transportEnd e (x ≫ y) := by
  simp [transportEnd]

/-- Transport respects the identity. -/
theorem transportEnd_id (e : Bicategory.Equivalence a b) : transportEnd e (𝟙 _) = 𝟙 _ := by
  simp [transportEnd]

/-- Transport is injective. -/
theorem transportEnd_injective (e : Bicategory.Equivalence a b) {x y : 𝟙 b ⟶ 𝟙 b}
    (h : transportEnd e x = transportEnd e y) : x = y := by
  rw [transportEnd, transportEnd, cancel_epi, cancel_mono] at h
  have h' := whiskerRight_injective_of_equivalence e h
  rw [cancel_epi, cancel_mono] at h'
  exact whiskerLeft_injective_of_equivalence e h'

/-- For equivalent objects, when the identity of one has no idempotent endomorphisms but the
absorbing one and the identity, neither has that of the other. -/
theorem forall_idempotent_of_equivalence (e : Bicategory.Equivalence a b) {za : 𝟙 a ⟶ 𝟙 a}
    {zb : 𝟙 b ⟶ 𝟙 b} (hza : ∀ x, za ≫ x = za ∧ x ≫ za = za) (hzb : ∀ x, zb ≫ x = zb)
    (h : ∀ x : 𝟙 a ⟶ 𝟙 a, x ≫ x = x → x = za ∨ x = 𝟙 _) :
    ∀ x : 𝟙 b ⟶ 𝟙 b, x ≫ x = x → x = zb ∨ x = 𝟙 _ := by
  intro x hx
  rcases h (transportEnd e x) (by rw [transportEnd_comp, hx]) with h₁ | h₁
  · left
    have hz : zb ≫ x = x := transportEnd_injective e (by
      rw [← transportEnd_comp, h₁, (hza _).2])
    rw [← hz, hzb]
  · exact Or.inr (transportEnd_injective e (h₁.trans (transportEnd_id e).symm))

end DefectTQFT.Walls
