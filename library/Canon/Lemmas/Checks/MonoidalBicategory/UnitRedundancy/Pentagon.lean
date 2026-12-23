/-
Modification laws read as triangles over an object.
-/
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy.Triangles

/-!
# Pentagons over a pentagon

If two 2-cells of the shape of a pentagonator satisfy the modification law with five naturality
squares, then the first respects the triangles that the squares become when they are followed by
the edges of the second pentagon (`respects_of_squareComm`).  The two ways around that pentagon are
compared by `turn`.
-/

universe w v u

open CategoryTheory Bicategory

namespace Checks.MonoidalBicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c d e a' b' c' d' e' : B} {x₁ : a ⟶ b} {x₂ : b ⟶ c}
  {x₃ : c ⟶ d} {y₁ : a ⟶ e} {y₂ : e ⟶ d} {σ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂} {z₁ : a' ⟶ b'} {z₂ : b' ⟶ c'}
  {z₃ : c' ⟶ d'} {w₁ : a' ⟶ e'} {w₂ : e' ⟶ d'} {τ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂}

/-- A 1-cell followed by the two paths of a pentagon. -/
def turn (u : a ⟶ a') (τ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂) :
    (u ≫ w₁) ≫ w₂ ≅ ((u ≫ z₁) ≫ z₂) ≫ z₃ :=
  α_ u w₁ w₂ ≪≫ whiskerLeftIso u τ.symm ≪≫ (α_ u z₁ (z₂ ≫ z₃)).symm ≪≫ (α_ (u ≫ z₁) z₂ z₃).symm

/-- The modification law of a 2-cell of the shape of a pentagonator, in terms of triangles. -/
theorem respects_of_squareComm {u₁ : a ⟶ a'} {u₂ : b ⟶ b'} {u₃ : c ⟶ c'} {u₄ : d ⟶ d'}
    {u₅ : e ⟶ e'} {s₁ : u₁ ≫ z₁ ≅ x₁ ≫ u₂} {s₂ : u₂ ≫ z₂ ≅ x₂ ≫ u₃} {s₃ : u₃ ≫ z₃ ≅ x₃ ≫ u₄}
    {t₁ : u₁ ≫ w₁ ≅ y₁ ≫ u₅} {t₂ : u₅ ≫ w₂ ≅ y₂ ≫ u₄}
    (h : SquareComm (pasteNat s₁ (pasteNat s₂ s₃)) (pasteNat t₁ t₂) σ.hom τ.hom) :
    Respects
      (triComp (triPost (triPost s₁.symm z₂) z₃) (triComp (triPost s₂.symm z₃) s₃.symm))
      (triComp (triPost t₁.symm w₂ ≪≫ turn u₁ τ) t₂.symm) σ.hom := by
  have h' : σ.hom ▷ u₄ ≫ (pasteNat t₁ t₂).inv ≫ u₁ ◁ τ.inv =
      (pasteNat s₁ (pasteNat s₂ s₃)).inv := by
    unfold SquareComm at h
    rw [← cancel_epi (pasteNat s₁ (pasteNat s₂ s₃)).hom, ← reassoc_of% h]
    simp
  unfold Respects
  calc
    _ = (σ.hom ▷ u₄ ≫ (pasteNat t₁ t₂).inv ≫ u₁ ◁ τ.inv) ⊗≫ 𝟙 _ := by
      simp only [triComp, triPost, turn, pasteNat, Iso.trans_hom, Iso.symm_hom,
        whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
        whiskerRightIso_inv]
      bicategory
    _ = _ := by
      rw [h']
      simp only [triComp, triPost, pasteNat, Iso.trans_hom, Iso.symm_hom,
        whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
        whiskerRightIso_inv]
      bicategory

/-- A triangle followed by the two paths of a pentagon. -/
theorem carries_turn {f : a ⟶ b} {p : a ⟶ a'} {q : b ⟶ a'} (φ : f ≫ q ≅ p)
    (τ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂) :
    Carries (triPost (triPost φ w₁) w₂) (triPost (triPost (triPost φ z₁) z₂) z₃) (turn q τ)
      (turn p τ) := by
  simp only [Carries, triPost, turn, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ ((f ≫ q) ◁ τ.inv ≫ φ.hom ▷ (z₁ ≫ z₂ ≫ z₃)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

end Checks.MonoidalBicategory
