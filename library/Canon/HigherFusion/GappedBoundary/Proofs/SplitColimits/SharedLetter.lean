/-
Endomorphisms of the common letter of two adjunctions with one monad.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.LevelZero

/-!
# Endomorphisms of a shared letter

An endomorphism of the right adjoint gives one of the letter of an adjunction, and this commutes
with the multiplication. An endomorphism of a letter shared with a second adjunction that does so
comes from one of the second right adjoint.

* `HigherFusion.SplitColimits.comp_multiplication_eq`
* `HigherFusion.SplitColimits.letter_eq_of_section`
-/

open CategoryTheory
open scoped Bicategory

noncomputable section

namespace HigherFusion.SplitColimits

variable {B : Type*} [Bicategory B] {u z : B} {l : u ⟶ z} {g : z ⟶ u} {T N : u ⟶ u} {W : z ⟶ u}
  (θ₁ : N ≅ T ≫ T) (θ₃ : T ≅ l ≫ g) (θ₂ : N ≅ l ≫ W) (θ₀ : W ≅ g ≫ T)
  (h : θ₁.hom ≫ θ₃.hom ▷ T ≫ (α_ l g T).hom = θ₂.hom ≫ l ◁ θ₀.hom) {c : W ⟶ g} {m : N ⟶ T}
  (hm : m ≫ θ₃.hom = θ₂.hom ≫ l ◁ c)

include h hm in
/-- The endomorphism of the letter given by one of the right adjoint commutes with the
multiplication, up to a conjugate. -/
theorem comp_multiplication_eq {e e' : g ⟶ g}
    (he : (θ₀.hom ≫ g ◁ (θ₃.hom ≫ l ◁ e ≫ θ₃.inv) ≫ θ₀.inv) ≫ c = c ≫ e') :
    (θ₁.hom ≫ T ◁ (θ₃.hom ≫ l ◁ e ≫ θ₃.inv) ≫ θ₁.inv) ≫ m =
      m ≫ θ₃.hom ≫ l ◁ e' ≫ θ₃.inv := by
  have hm' : m = θ₂.hom ≫ l ◁ c ≫ θ₃.inv := by
    rw [← reassoc_of% hm, Iso.hom_inv_id, Category.comp_id]
  rw [comp_eq_of_bracketings θ₁ θ₃ θ₂ θ₀ h, reassoc_of% hm, hm']
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp_assoc]
  rw [← he]
  simp only [Category.assoc]

include h hm in
/-- An endomorphism of the letter that commutes with the multiplication, up to `ψ`, gives one of
the right adjoint which gives `ψ` back. -/
theorem letter_eq_of_section {sec : g ⟶ W} (hs : sec ≫ c = 𝟙 g) {φ ψ : T ⟶ T}
    (hφ : (θ₁.hom ≫ T ◁ φ ≫ θ₁.inv) ≫ m = m ≫ ψ) :
    θ₃.hom ≫ l ◁ (sec ≫ (θ₀.hom ≫ g ◁ φ ≫ θ₀.inv) ≫ c) ≫ θ₃.inv = ψ := by
  have hm' : l ◁ c ≫ θ₃.inv = θ₂.inv ≫ m := by
    rw [Iso.eq_inv_comp, ← reassoc_of% hm, Iso.hom_inv_id, Category.comp_id]
  have hφ' : l ◁ (θ₀.hom ≫ g ◁ φ ≫ θ₀.inv) ≫ θ₂.inv = θ₂.inv ≫ θ₁.hom ≫ T ◁ φ ≫ θ₁.inv := by
    rw [comp_eq_of_bracketings θ₁ θ₃ θ₂ θ₀ h, Iso.inv_hom_id_assoc]
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [hm', reassoc_of% hφ']
  simp only [Category.assoc] at hφ
  rw [hφ, ← reassoc_of% hm', ← Bicategory.whiskerLeft_comp_assoc, hs]
  simp

end HigherFusion.SplitColimits

end
