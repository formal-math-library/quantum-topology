/-
The exchange of the two newest slots commutes with the merges of their colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.SlideAssoc
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.SlideExchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.TransposeOlder
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CapColour
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Products

/-!
# Transpositions and merges of the two newest colours

A factor passes the associativity of the pants at the head, so moving the pants back and merging
is merging behind a slot and moving back.  So the transposition commutes with the merges of the
two newest colours.

## Main results

* `Push.Forest.isCompatible_transpose_merge_zero`, `Push.Forest.isCompatible_transpose_merge_one`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

section Abstract

variable {B : Type u} [Bicategory.{w, v} B] {T₄ T₃ T₂ : B} {σ₀ s₁ s₂ w₀ : T₄ ⟶ T₄}
  {σ₁ s₃ : T₃ ⟶ T₃} {σ₂ : T₂ ⟶ T₂} {L M₀ P₄ : T₄ ⟶ T₃} {U P₃ : T₃ ⟶ T₂}

/-- A pasted passage read along the other faces. -/
theorem transpose_passage (C : s₁ ≫ s₂ ≅ w₀) (I : σ₀ ≫ σ₀ ≅ 𝟙 T₄) (J : σ₁ ≫ σ₁ ≅ 𝟙 T₃)
    (ν : BicatSquare σ₀ σ₁ L L) (tA : BicatSquare M₀ U L U) (A' : BicatSquare P₄ P₃ M₀ P₃)
    (R : BicatSquare L M₀ w₀ s₃) (Qh : BicatSquare M₀ P₄ (σ₀ ≫ s₁) σ₁)
    (Q : BicatSquare U P₃ (σ₁ ≫ s₃) σ₂) (N : BicatSquare P₄ P₄ s₂ s₃)
    (hI : IsCompatible (BicatSquare.paste ν ν) (BicatSquare.id L) I J)
    (h : IsCompatible (BicatSquare.paste tA Q.symm)
      (BicatSquare.paste (BicatSquare.paste ν R.symm) A')
      (BicatSquare.changeEnds (α_ σ₀ s₁ s₂ ≪≫ whiskerLeftIso σ₀ C) (Iso.refl _)
        (BicatSquare.paste Qh.symm N.symm) : M₀ ≫ σ₁ ≫ s₃ ≅ (σ₀ ≫ w₀) ≫ P₄)
      Q.symm) :
    IsCompatible
      (BicatSquare.paste R
        ((λ_ _).symm ≪≫ whiskerRightIso J.symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso σ₁ ((α_ _ _ _).symm ≪≫ Q) ≪≫ (α_ _ _ _).symm :
            BicatSquare (σ₁ ≫ U) P₃ s₃ σ₂))
      (BicatSquare.paste
        (BicatSquare.changeSides C (Iso.refl _)
          (BicatSquare.comp
            ((λ_ _).symm ≪≫ whiskerRightIso I.symm _ ≪≫ α_ _ _ _ ≪≫
              whiskerLeftIso σ₀ ((α_ _ _ _).symm ≪≫ Qh) ≪≫ (α_ _ _ _).symm :
                BicatSquare (σ₀ ≫ M₀) P₄ s₁ σ₁) N)) Q)
      (BicatSquare.paste ν tA : L ≫ σ₁ ≫ U ≅ (σ₀ ≫ M₀) ≫ U) A' := by
  simp only [BicatSquare.IsCompatible, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.refl_hom, Iso.refl_inv] at h hI ⊢
  have hν : I.inv ▷ L ⊗≫ σ₀ ◁ ν.inv =
      𝟙 (𝟙 T₄ ≫ L) ⊗≫ L ◁ J.inv ⊗≫ ν.hom ▷ σ₁ ⊗≫ 𝟙 (σ₀ ≫ L ≫ σ₁) := by
    calc
      _ = 𝟙 _ ⊗≫ L ◁ (J.inv ≫ J.hom) ⊗≫ I.inv ▷ L ⊗≫ σ₀ ◁ ν.inv := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ L ◁ J.inv ⊗≫ (L ◁ J.hom ≫ (ρ_ L).hom ≫ (λ_ L).inv) ⊗≫ I.inv ▷ L ⊗≫
            σ₀ ◁ ν.inv := by bicategory
      _ = 𝟙 _ ⊗≫ L ◁ J.inv ⊗≫ ν.hom ▷ σ₁ ⊗≫ σ₀ ◁ ν.hom ⊗≫ (I.hom ≫ I.inv) ▷ L ⊗≫
            σ₀ ◁ ν.inv := by rw [hI]; bicategory
      _ = 𝟙 _ ⊗≫ L ◁ J.inv ⊗≫ ν.hom ▷ σ₁ ⊗≫ σ₀ ◁ (ν.hom ≫ ν.inv) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  have hE : 𝟙 (σ₀ ≫ w₀ ≫ P₄ ≫ P₃) ⊗≫ σ₀ ◁ C.inv ▷ (P₄ ≫ P₃) ⊗≫ (σ₀ ≫ s₁) ◁ N.hom ▷ P₃ ⊗≫
        Qh.hom ▷ (s₃ ≫ P₃) ⊗≫ M₀ ◁ Q.hom =
      𝟙 _ ⊗≫ (σ₀ ≫ w₀) ◁ A'.inv ⊗≫ σ₀ ◁ R.hom ▷ P₃ ⊗≫
        ν.inv ▷ (s₃ ≫ P₃) ⊗≫ L ◁ Q.hom ⊗≫ tA.hom ▷ σ₂ ⊗≫ 𝟙 (M₀ ≫ U ≫ σ₂) := by
    calc
      _ = 𝟙 _ ⊗≫ (σ₀ ≫ w₀) ◁ (A'.inv ≫ A'.hom) ⊗≫ σ₀ ◁ C.inv ▷ (P₄ ≫ P₃) ⊗≫
            (σ₀ ≫ s₁) ◁ N.hom ▷ P₃ ⊗≫ Qh.hom ▷ (s₃ ≫ P₃) ⊗≫ M₀ ◁ Q.hom := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ (σ₀ ≫ w₀) ◁ A'.inv ⊗≫ σ₀ ◁ (R.hom ≫ R.inv) ▷ P₃ ⊗≫ (σ₀ ≫ w₀) ◁ A'.hom ⊗≫
            σ₀ ◁ C.inv ▷ (P₄ ≫ P₃) ⊗≫
            (σ₀ ≫ s₁) ◁ N.hom ▷ P₃ ⊗≫ Qh.hom ▷ (s₃ ≫ P₃) ⊗≫ M₀ ◁ Q.hom := by
        rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ (σ₀ ≫ w₀) ◁ A'.inv ⊗≫ σ₀ ◁ R.hom ▷ P₃ ⊗≫
            (ν.inv ≫ ν.hom) ▷ (s₃ ≫ P₃) ⊗≫ σ₀ ◁ R.inv ▷ P₃ ⊗≫ (σ₀ ≫ w₀) ◁ A'.hom ⊗≫
            σ₀ ◁ C.inv ▷ (P₄ ≫ P₃) ⊗≫
            (σ₀ ≫ s₁) ◁ N.hom ▷ P₃ ⊗≫ Qh.hom ▷ (s₃ ≫ P₃) ⊗≫ M₀ ◁ Q.hom := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ (σ₀ ≫ w₀) ◁ A'.inv ⊗≫ σ₀ ◁ R.hom ▷ P₃ ⊗≫
            ν.inv ▷ (s₃ ≫ P₃) ⊗≫ L ◁ (Q.hom ≫ Q.inv) ⊗≫ ν.hom ▷ (s₃ ≫ P₃) ⊗≫
            σ₀ ◁ R.inv ▷ P₃ ⊗≫ (σ₀ ≫ w₀) ◁ A'.hom ⊗≫ σ₀ ◁ C.inv ▷ (P₄ ≫ P₃) ⊗≫
            (σ₀ ≫ s₁) ◁ N.hom ▷ P₃ ⊗≫ Qh.hom ▷ (s₃ ≫ P₃) ⊗≫ M₀ ◁ Q.hom := by
        rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ (σ₀ ≫ w₀) ◁ A'.inv ⊗≫ σ₀ ◁ R.hom ▷ P₃ ⊗≫
            ν.inv ▷ (s₃ ≫ P₃) ⊗≫ L ◁ Q.hom ⊗≫
            (L ◁ Q.inv ≫
              (α_ L (σ₁ ≫ s₃) P₃).inv ≫
                ((α_ L σ₁ s₃).inv ≫ ν.hom ▷ s₃ ≫ (α_ σ₀ L s₃).hom ≫ σ₀ ◁ R.inv ≫
                    (α_ σ₀ w₀ M₀).inv) ▷ P₃ ≫
                  (α_ (σ₀ ≫ w₀) M₀ P₃).hom ≫ (σ₀ ≫ w₀) ◁ A'.hom ≫
                    (α_ (σ₀ ≫ w₀) P₄ P₃).inv) ⊗≫
            σ₀ ◁ C.inv ▷ (P₄ ≫ P₃) ⊗≫
            (σ₀ ≫ s₁) ◁ N.hom ▷ P₃ ⊗≫ Qh.hom ▷ (s₃ ≫ P₃) ⊗≫ M₀ ◁ Q.hom := by bicategory
      _ = 𝟙 _ ⊗≫ (σ₀ ≫ w₀) ◁ A'.inv ⊗≫ σ₀ ◁ R.hom ▷ P₃ ⊗≫
            ν.inv ▷ (s₃ ≫ P₃) ⊗≫ L ◁ Q.hom ⊗≫ tA.hom ▷ σ₂ ⊗≫ M₀ ◁ Q.inv ⊗≫
            Qh.inv ▷ (s₃ ≫ P₃) ⊗≫ (σ₀ ≫ s₁) ◁ N.inv ▷ P₃ ⊗≫
            σ₀ ◁ (C.hom ≫ C.inv) ▷ (P₄ ≫ P₃) ⊗≫
            (σ₀ ≫ s₁) ◁ N.hom ▷ P₃ ⊗≫ Qh.hom ▷ (s₃ ≫ P₃) ⊗≫ M₀ ◁ Q.hom := by
        rw [h]; bicategory
      _ = 𝟙 _ ⊗≫ (σ₀ ≫ w₀) ◁ A'.inv ⊗≫ σ₀ ◁ R.hom ▷ P₃ ⊗≫
            ν.inv ▷ (s₃ ≫ P₃) ⊗≫ L ◁ Q.hom ⊗≫ tA.hom ▷ σ₂ ⊗≫ M₀ ◁ Q.inv ⊗≫
            Qh.inv ▷ (s₃ ≫ P₃) ⊗≫ (σ₀ ≫ s₁) ◁ (N.inv ≫ N.hom) ▷ P₃ ⊗≫
            Qh.hom ▷ (s₃ ≫ P₃) ⊗≫ M₀ ◁ Q.hom := by rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ (σ₀ ≫ w₀) ◁ A'.inv ⊗≫ σ₀ ◁ R.hom ▷ P₃ ⊗≫
            ν.inv ▷ (s₃ ≫ P₃) ⊗≫ L ◁ Q.hom ⊗≫ tA.hom ▷ σ₂ ⊗≫ M₀ ◁ Q.inv ⊗≫
            (Qh.inv ≫ Qh.hom) ▷ (s₃ ≫ P₃) ⊗≫ M₀ ◁ Q.hom := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ (σ₀ ≫ w₀) ◁ A'.inv ⊗≫ σ₀ ◁ R.hom ▷ P₃ ⊗≫
            ν.inv ▷ (s₃ ≫ P₃) ⊗≫ L ◁ Q.hom ⊗≫ tA.hom ▷ σ₂ ⊗≫
            M₀ ◁ (Q.inv ≫ Q.hom) := by rw [Iso.inv_hom_id]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ w₀ ◁ A'.hom ⊗≫ C.inv ▷ (P₄ ≫ P₃) ⊗≫
          (s₁ ◁ N.hom ▷ P₃ ≫ 𝟙 _) ⊗≫
          I.inv ▷ (s₁ ≫ P₄ ≫ s₃ ≫ P₃) ⊗≫ σ₀ ◁ Qh.hom ▷ (s₃ ≫ P₃) ⊗≫
          (σ₀ ≫ M₀) ◁ Q.hom ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ w₀ ◁ A'.hom ⊗≫ I.inv ▷ (w₀ ≫ P₄ ≫ P₃) ⊗≫
          σ₀ ◁ (𝟙 (σ₀ ≫ w₀ ≫ P₄ ≫ P₃) ⊗≫ σ₀ ◁ C.inv ▷ (P₄ ≫ P₃) ⊗≫
            (σ₀ ≫ s₁) ◁ N.hom ▷ P₃ ⊗≫ Qh.hom ▷ (s₃ ≫ P₃) ⊗≫ M₀ ◁ Q.hom) ⊗≫ 𝟙 _ := by
      calc
        _ = 𝟙 _ ⊗≫ w₀ ◁ A'.hom ⊗≫
              (𝟙 T₄ ◁ (C.inv ▷ (P₄ ≫ P₃) ⊗≫ s₁ ◁ N.hom ▷ P₃ ⊗≫ 𝟙 (s₁ ≫ P₄ ≫ s₃ ≫ P₃)) ≫
                I.inv ▷ (s₁ ≫ P₄ ≫ s₃ ≫ P₃)) ⊗≫
              σ₀ ◁ Qh.hom ▷ (s₃ ≫ P₃) ⊗≫ (σ₀ ≫ M₀) ◁ Q.hom ⊗≫ 𝟙 _ := by bicategory
        _ = _ := by rw [whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ w₀ ◁ A'.hom ⊗≫ (I.inv ▷ (w₀ ≫ P₄ ≫ P₃) ≫
            (σ₀ ≫ σ₀) ◁ w₀ ◁ A'.inv) ⊗≫ σ₀ ◁ σ₀ ◁ R.hom ▷ P₃ ⊗≫
          σ₀ ◁ ν.inv ▷ (s₃ ≫ P₃) ⊗≫ σ₀ ◁ L ◁ Q.hom ⊗≫ σ₀ ◁ tA.hom ▷ σ₂ ⊗≫ 𝟙 _ := by
      rw [hE]; bicategory
    _ = 𝟙 _ ⊗≫ w₀ ◁ (A'.hom ≫ A'.inv) ⊗≫ (I.inv ▷ (w₀ ≫ M₀ ≫ P₃) ≫
          (σ₀ ≫ σ₀) ◁ (𝟙 (w₀ ≫ M₀ ≫ P₃) ⊗≫ R.hom ▷ P₃ ⊗≫ 𝟙 (L ≫ s₃ ≫ P₃))) ⊗≫
          σ₀ ◁ ν.inv ▷ (s₃ ≫ P₃) ⊗≫ σ₀ ◁ L ◁ Q.hom ⊗≫ σ₀ ◁ tA.hom ▷ σ₂ ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ R.hom ▷ P₃ ⊗≫ (I.inv ▷ L ⊗≫ σ₀ ◁ ν.inv) ▷ (s₃ ≫ P₃) ⊗≫
          σ₀ ◁ L ◁ Q.hom ⊗≫ σ₀ ◁ tA.hom ▷ σ₂ ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, ← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ R.hom ▷ P₃ ⊗≫ L ◁ J.inv ▷ (s₃ ≫ P₃) ⊗≫
          (ν.hom ▷ (σ₁ ≫ s₃ ≫ P₃) ≫ (σ₀ ≫ L) ◁ (𝟙 (σ₁ ≫ s₃ ≫ P₃) ⊗≫ Q.hom)) ⊗≫
          σ₀ ◁ tA.hom ▷ σ₂ ⊗≫ 𝟙 _ := by
      rw [hν]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- A cancelled square is the inverse of the other, read through the cancellations. -/
theorem cancelled_inv {X Y : B} {n : X ⟶ X} {σ : Y ⟶ Y} {P U : X ⟶ Y} (J : n ≫ n ≅ 𝟙 X)
    (I : σ ≫ σ ≅ 𝟙 Y) (z : IsZigzag I I) (S : n ≫ U ≅ P ≫ σ) (S' : n ≫ P ≅ U ≫ σ)
    (h : 𝟙 ((n ≫ n) ≫ P) ⊗≫ n ◁ S'.hom ⊗≫ S.hom ▷ σ ⊗≫ P ◁ I.hom =
      J.hom ▷ P ⊗≫ 𝟙 (P ≫ 𝟙 Y)) :
    𝟙 (P ≫ σ) ⊗≫ J.inv ▷ (P ≫ σ) ⊗≫ n ◁ S'.hom ▷ σ ⊗≫ (n ≫ U) ◁ I.hom ⊗≫ 𝟙 (n ≫ U) =
      S.inv := by
  have hσ : I.inv ▷ σ ⊗≫ σ ◁ I.hom = 𝟙 (𝟙 Y ≫ σ) ⊗≫ 𝟙 (σ ≫ 𝟙 Y) := by
    simp only [IsZigzag] at z
    calc
      _ = I.inv ▷ σ ⊗≫ ((α_ σ σ σ).hom ≫ σ ◁ I.hom ≫ (ρ_ σ).hom) ⊗≫ 𝟙 _ := by bicategory
      _ = (I.inv ≫ I.hom) ▷ σ ⊗≫ 𝟙 _ := by rw [← z]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ J.inv ▷ (P ≫ σ) ⊗≫ n ◁ S'.hom ▷ σ ⊗≫ (S.hom ≫ S.inv) ▷ (σ ≫ σ) ⊗≫
          (n ≫ U) ◁ I.hom ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ J.inv ▷ (P ≫ σ) ⊗≫ n ◁ S'.hom ▷ σ ⊗≫ S.hom ▷ (σ ≫ σ) ⊗≫
          P ◁ (I.hom ≫ I.inv) ▷ σ ⊗≫ (S.inv ▷ (σ ≫ σ) ≫ (n ≫ U) ◁ I.hom) ⊗≫ 𝟙 _ := by
      rw [I.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ J.inv ▷ (P ≫ σ) ⊗≫
          (𝟙 ((n ≫ n) ≫ P) ⊗≫ n ◁ S'.hom ⊗≫ S.hom ▷ σ ⊗≫ P ◁ I.hom) ▷ σ ⊗≫
          P ◁ I.inv ▷ σ ⊗≫ (P ≫ σ) ◁ I.hom ⊗≫ S.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (J.inv ≫ J.hom) ▷ (P ≫ σ) ⊗≫ P ◁ (I.inv ▷ σ ⊗≫ σ ◁ I.hom) ⊗≫ S.inv := by
      rw [h]; bicategory
    _ = _ := by rw [Iso.inv_hom_id, hσ]; bicategory

end Abstract

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (m : tensorObj a a ⟶ a)

/-- The passage of pants and of what follows them, as a change of ends of their squares. -/
theorem pairSecondBack_passFirst (z : M) :
    passComp (pairSecondBack a a a a z) (passFirst m a a z) =
      BicatSquare.changeEnds (exchangeRegroup a a _ _) (Iso.refl _)
        (BicatSquare.paste (pantsSlide m (tensorObj a z)).symm
          (pantsHeadNat m (swapHead a a z)).symm) := by
  have e : pairExchangeSquare a a (swapHead a a z) =
      (associatorInvNatThird a a (swapHead a a z) :
        BicatSquare (associator a a _).inv (associator a a _).inv _ _) := by
    ext; simp
  rw [pantsSlide_symm, pantsHeadNat_layers, e, paste_symm]
  conv_lhs => rw [← changeEnds_refl (passFirst m a a z), pairSecondBack, passComp_changeEnds]
  congr 1
  simp only [passFirst, passComp, ← comp_paste]
  rw [← changeSides_refl (BicatSquare.comp (Iso.symm (associatorInvNatThird a a (swapHead a a z)) :
      BicatSquare (tensorHom (𝟙 a) (tensorHom (𝟙 a) (swapHead a a z)))
        (tensorHom (𝟙 (tensorObj a a)) (swapHead a a z)) _ _)
      (Iso.symm (elbowExchangeSquare m (swapHead a a z)))), paste_changeSides,
    changeSides_refl]

variable (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)

/-- The slide of a factor past the pants carries their associativity behind it. -/
theorem isCompatible_pantsSlide_assoc (z : M) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsSlide m z))
        (pantsSwapBack m z))
      (BicatSquare.paste
        (Carries.comp (pantsSwapBack m (tensorObj a z)) (pantsHeadNat m (swapHead a a z)))
        (pantsSlide m z))
      (Carries.shift (pantsAssoc α z)) (pantsAssoc α (tensorObj a z)) := by
  have k := (isNatural_pass_pantsAssoc m α z).of_changeSides
  rw [pairSecondBack_passFirst, ← pantsSlide_symm] at k
  refine transpose_passage (compTensorLeft a _ _) (swapHeadInvolution a a _)
    (swapHeadInvolution a a _) (swapHeadNat (𝟙 a) (𝟙 a) (pantsHead m z))
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsAssoc α z)) (pantsAssoc α (tensorObj a z))
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsSlide m z)) (pantsSlide m (tensorObj a z))
    (pantsSlide m z) (pantsHeadNat m (swapHead a a z)) (swapHeadInvolution_natural _ _ _) ?_
  have e : (Iso.symm (BicatSquare.id (𝟙 a)) : BicatSquare (𝟙 a) (𝟙 a) (𝟙 a) (𝟙 a)) =
      BicatSquare.id (𝟙 a) := by ext; simp [unitors_equal]
  rw [tensor_symm, e]
  refine IsNatural.isCompatible_paste ?_
  convert k using 1
  · exact tensor_id_hom (a := a) _
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Moving back respects merging at the head and merging behind a slot. -/
theorem respects_pantsAssoc_back (q : ℕ) :
    Respects (pantsSwapBack m (slots a q))
      (Carries.comp (pantsHeadNat m (swapHead a a (slots a q))) (pantsAssoc α (slots a (q + 1))))
      (((pantsSwap m (slots a (q + 1))).comp (pantsAssoc α (slots a q)).shift).comp
        (pantsSwapBack m (slots a q))) := by
  let S := pantsSwap m (slots a (q + 1))
  let B := pantsSwapBack m (slots a (q + 1))
  let N : Carries (pantsHead m (tensorObj a (tensorObj a (slots a q))))
      (pantsHead m (tensorObj a (tensorObj a (slots a q))))
      (tensorHom (𝟙 a) (swapHead a a (slots a q))) := pantsHeadNat m (swapHead a a (slots a q))
  let A := pantsAssoc α (slots a (q + 1))
  have hK := respects_of_isCompatible (isCompatible_pantsSlide_assoc m α (slots a q))
  have k := (respects_leftUnitor (N.comp A)).symm.trans
    (((respects_pantsSwap_pantsSwapBack m (slots a (q + 1))).symm.whiskerRight (N.comp A)).trans
      ((respects_assoc S B (N.comp A)).trans
        (((respects_assoc B N A).symm.whiskerLeft S).trans
          ((hK.whiskerLeft S).trans (respects_assoc S _ _).symm))))
  convert k using 1
  ext
  simp only [pantsSwapBack, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- The transposition commutes with the merge of the second newest colour. -/
theorem isCompatible_transpose_merge_one (q : ℕ) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          ((ColourMap.transpose m q).carries (Fin.succ 0)))
        ((ColourMap.transpose m q).carries (Fin.succ 0)))
      (BicatSquare.paste (pantsHeadNat m (ColourMap.transpose m q).hom)
        ((ColourMap.transpose m q).carries (Fin.succ 0)))
      (merge m α (q + 2) (Fin.succ 0))
      (merge m α (q + 2) ((ColourMap.transpose m q).toFun (Fin.succ 0))) :=
  Respects.isCompatible (φ := pantsSwapBack m (slots a q))
    (A := (pantsSwap m (slots a (q + 1))).comp (pantsAssoc α (slots a q)).shift)
    (N := pantsHeadNat m (swapHead a a (slots a q))) (respects_pantsAssoc_back m α q).symm

/-- The square of the pants at cancelling 1-morphisms cancels. -/
theorem respects_pantsHeadNat_cancel {X Y : M} {F : X ⟶ Y} {F' : Y ⟶ X} (ι : F ≫ F' ≅ 𝟙 X) :
    Respects (cancelTensorLeft a ι) (Carries.comp (pantsHeadNat m F) (pantsHeadNat m F'))
      (Carries.id (pantsHead m X)) := by
  have h₁ : Respects (tensorIso (Iso.refl (𝟙 a)) ι) (pantsHeadNat m (F ≫ F'))
      (pantsHeadNat m (𝟙 X)) := pantsHeadNat_natural m ι.hom
  convert ((respects_pantsHeadNat_comp m F F').trans h₁).trans
    (respects_tensorId_newest m X) using 1
  simp [cancelTensorLeft, Iso.trans_assoc]

/-- The transposition commutes with the merge of the newest colour. -/
theorem isCompatible_transpose_merge_zero (q : ℕ) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) ((ColourMap.transpose m q).carries 0))
        ((ColourMap.transpose m q).carries 0))
      (BicatSquare.paste (pantsHeadNat m (ColourMap.transpose m q).hom)
        ((ColourMap.transpose m q).carries 0))
      (merge m α (q + 2) 0) (merge m α (q + 2) ((ColourMap.transpose m q).toFun 0)) := by
  let S := pantsSwap m (slots a q)
  let B := pantsSwapBack m (slots a q)
  let A := pantsAssoc α (slots a (q + 1))
  let R := (pantsSwap m (slots a (q + 1))).comp (pantsAssoc α (slots a q)).shift
  let N : Carries (pantsHead m (tensorObj a (tensorObj a (slots a q))))
      (pantsHead m (tensorObj a (tensorObj a (slots a q))))
      (tensorHom (𝟙 a) (swapHead a a (slots a q))) := pantsHeadNat m (swapHead a a (slots a q))
  have hN := respects_pantsHeadNat_cancel m (swapHeadInvolution a a (slots a q))
  have k := (respects_leftUnitor (A.comp S)).symm.trans
    ((hN.symm.whiskerRight (A.comp S)).trans ((respects_assoc N N (A.comp S)).trans
      ((((respects_assoc N A S).symm.trans
        (((respects_pantsAssoc_back m α q).whiskerRight S).trans
          ((respects_assoc R B S).trans
            (((respects_pantsSwapBack_pantsSwap m (slots a q)).whiskerLeft R).trans
              (respects_rightUnitor R))))).whiskerLeft N))))
  change IsCompatible (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) S) S)
    (BicatSquare.paste N S) A R
  refine Respects.isCompatible ?_
  convert k using 1
  have h₀ := respects_pantsSwap_pantsSwapBack m (slots a q)
  simp only [Respects, BicatSquare.IsNatural, Carries.comp, Carries.id] at h₀
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  refine (cancelled_inv (cancelTensorLeft a (swapHeadInvolution a a (slots a q)))
    (swapHeadInvolution a a (slots a q)) (isZigzag_swapHeadInvolution a a _)
    (pantsSwap m (slots a q)) (pantsSwapBack m (slots a q)) ?_).symm.trans ?_
  · simp only [cancelTensorLeft] at h₀ ⊢
    generalize compTensorLeft a (swapHead a a (slots a q)) (swapHead a a (slots a q)) = C at h₀ ⊢
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
      Iso.refl_hom, Iso.symm_inv] at h₀ ⊢
    symm
    calc
      _ = 𝟙 _ ⊗≫ C.hom ▷ pantsHead m (tensorObj a (slots a q)) ⊗≫
            ((tensorIso (Iso.refl (𝟙 a)) (swapHeadInvolution a a (slots a q))).hom ▷
                pantsHead m (tensorObj a (slots a q)) ≫
              (tensorId a _).hom ▷ pantsHead m (tensorObj a (slots a q)) ≫
              ((λ_ _).hom ≫ (ρ_ _).inv) ≫
              pantsHead m (tensorObj a (slots a q)) ◁ 𝟙 (𝟙 _)) ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (C.hom ≫ C.inv) ▷ pantsHead m (tensorObj a (slots a q)) ⊗≫
            tensorHom (𝟙 a) (swapHead a a (slots a q)) ◁ (pantsSwapBack m (slots a q)).hom ⊗≫
            (pantsSwap m (slots a q)).hom ▷ swapHead a a (slots a q) ⊗≫
            pantsHead m (tensorObj a (slots a q)) ◁
              (swapHeadInvolution a a (slots a q)).hom ⊗≫ 𝟙 _ := by rw [h₀]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  · dsimp only [slots]
    generalize cancelTensorLeft a (swapHeadInvolution a a (slots a q)) = J
    bicategory

end BordismPresentation.Push.Forest
