/-
Joins of colours carry exchanges.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.BraidUnitHead
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Flip
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Collide

/-!
# The join of two colours carries their exchange

The passage of the two joined colours is carried to the passage of their colour by itself.  Turned
over, this is the compatibility with the merge at the older colour of the join by the reverse
braiding, as the passage by the reverse braiding is the flip of the passage by the braiding.

## Main results

* `Push.Forest.headPass_flip`, `Push.Forest.isCompatible_join_collide`,
  `Push.Forest.isBraidNatural_join`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

section Abstract

variable {B : Type u} [Bicategory.{w, v} B] {X₀ X₁ X₂ X₃ : B}
  {σ : X₁ ⟶ X₁} {σ' s : X₀ ⟶ X₀} {K J G F₂ R Q : X₀ ⟶ X₁} {G₁ H₁ F₁ : X₁ ⟶ X₂}
  {F E : X₂ ⟶ X₃} (ι : σ ≫ σ ≅ 𝟙 X₁) (ι' : σ' ≫ σ' ≅ 𝟙 X₀) (ιs : s ≫ s ≅ 𝟙 X₀)
  (c : s ≫ J ≅ R) (d : s ≫ K ≅ Q)
  (P : G₁ ≫ E ≅ (σ ≫ H₁) ≫ F) (A : G₁ ≫ F ≅ F₁ ≫ F) (tA : K ≫ G₁ ≅ G ≫ G₁)
  (tP : K ≫ H₁ ≅ R ≫ G₁) (tQ : J ≫ G₁ ≅ Q ≫ H₁) (N : K ≫ σ ≅ σ' ≫ K) (H : J ≫ F₁ ≅ F₂ ≫ H₁)
  (L : (σ' ≫ s) ≫ F₂ ≅ G ≫ σ) (PS : s ≫ (σ' ≫ G) ≅ F₂ ≫ σ)

/-- The passage of a third colour by two merged ones, from the merge along the flipped passage. -/
theorem collide_of_merge (hσ : σ ◁ ι.inv = 𝟙 _ ⊗≫ ι.inv ▷ σ ⊗≫ 𝟙 _)
    (hs : s ◁ ιs.inv = 𝟙 _ ⊗≫ ιs.inv ▷ s ⊗≫ 𝟙 _)
    (htQ : tQ.hom = (λ_ _).inv ≫ ιs.inv ▷ _ ≫ (α_ _ _ _).hom ≫
      s ◁ ((α_ _ _ _).inv ≫ c.hom ▷ _ ≫ tP.inv) ≫ (α_ _ _ _).inv ≫ d.hom ▷ _)
    (hPS : (σ' ≫ s) ◁ PS.hom = 𝟙 _ ⊗≫ σ' ◁ ιs.hom ▷ (σ' ≫ G) ⊗≫ ι'.hom ▷ G ⊗≫ G ◁ ι.inv ⊗≫
      L.inv ▷ σ ⊗≫ 𝟙 _)
    (hN : 𝟙 (K ≫ σ ≫ σ) ⊗≫ K ◁ ι.hom ⊗≫ 𝟙 K =
      𝟙 _ ⊗≫ N.hom ▷ σ ⊗≫ σ' ◁ N.hom ⊗≫ ι'.hom ▷ K ⊗≫ 𝟙 K)
    (hM : IsCompatible
      (paste (tQ : BicatSquare Q G₁ J H₁)
        ((λ_ _).symm ≪≫ whiskerRightIso ι.symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ P.symm) ≪≫ (α_ _ _ _).symm :
            BicatSquare (σ ≫ G₁) F H₁ E))
      (paste (H : BicatSquare F₂ F₁ J H₁)
        ((λ_ _).symm ≪≫ whiskerRightIso ι.symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ P.symm) ≪≫ (α_ _ _ _).symm :
            BicatSquare (σ ≫ G₁) F H₁ E))
      (changeSides d (Iso.refl _)
        (BicatSquare.comp (PS : BicatSquare F₂ (σ' ≫ G) s σ)
          (paste (N : BicatSquare σ' σ K K) (tA : BicatSquare G G₁ K G₁)))) A) :
    IsCompatible (paste (tA : BicatSquare G G₁ K G₁) (P : BicatSquare (σ ≫ H₁) E G₁ F))
      (paste (paste (N : BicatSquare σ' σ K K) (tP : BicatSquare R H₁ K G₁))
        (A : BicatSquare F₁ F G₁ F))
      (changeEnds (α_ σ' s J ≪≫ whiskerLeftIso σ' c) (Iso.refl _)
        (paste (L.symm : BicatSquare (σ' ≫ s) σ G F₂) (H.symm : BicatSquare J H₁ F₂ F₁))) P := by
  have hσ' : σ ◁ ι.hom = 𝟙 (σ ≫ σ ≫ σ) ⊗≫ ι.hom ▷ σ ⊗≫ 𝟙 (σ ≫ 𝟙 X₁) := by
    calc
      _ = 𝟙 (σ ≫ σ ≫ σ) ⊗≫ (ι.hom ≫ ι.inv) ▷ σ ⊗≫ σ ◁ ι.hom ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
      _ = 𝟙 _ ⊗≫ ι.hom ▷ σ ⊗≫
            (𝟙 (σ ≫ 𝟙 X₁) ⊗≫ ι.inv ▷ σ ⊗≫ 𝟙 (σ ≫ σ ≫ σ)) ⊗≫ σ ◁ ι.hom ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ ι.hom ▷ σ ⊗≫ σ ◁ (ι.inv ≫ ι.hom) ⊗≫ 𝟙 _ := by rw [← hσ]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  simp only [IsCompatible] at hM ⊢
  dsimp [paste, changeEnds, changeSides, BicatSquare.comp, whiskerLeftIso,
    whiskerRightIso] at hM ⊢
  rw [htQ] at hM
  have k : 𝟙 (J ≫ G₁ ≫ F) ⊗≫ ιs.inv ▷ (J ≫ G₁ ≫ F) ⊗≫ s ◁ (c.hom ▷ G₁ ≫ tP.inv) ▷ F ⊗≫
        (s ≫ K) ◁ (ι.inv ▷ (H₁ ≫ F) ⊗≫ σ ◁ P.inv ⊗≫ 𝟙 (σ ≫ G₁ ≫ E)) ⊗≫
        s ◁ N.hom ▷ (G₁ ≫ E) ⊗≫ (s ≫ σ') ◁ tA.hom ▷ E ⊗≫ PS.hom ▷ (G₁ ≫ E) ⊗≫
        𝟙 ((F₂ ≫ σ ≫ G₁) ≫ E) =
      J ◁ A.hom ⊗≫ H.hom ▷ F ⊗≫ F₂ ◁ (ι.inv ▷ (H₁ ≫ F) ⊗≫ σ ◁ P.inv) ⊗≫
        𝟙 ((F₂ ≫ σ ≫ G₁) ≫ E) := by
    calc
      _ = 𝟙 (J ≫ G₁ ≫ F) ⊗≫ ιs.inv ▷ (J ≫ G₁ ≫ F) ⊗≫ s ◁ (c.hom ▷ G₁ ≫ tP.inv) ▷ F ⊗≫
            (d.hom ▷ (H₁ ≫ F) ≫ Q ◁ (𝟙 (H₁ ≫ F) ⊗≫ ι.inv ▷ (H₁ ≫ F) ⊗≫ σ ◁ P.inv ⊗≫
              𝟙 (σ ≫ G₁ ≫ E))) ⊗≫
            d.inv ▷ (σ ≫ G₁ ≫ E) ⊗≫
            s ◁ N.hom ▷ (G₁ ≫ E) ⊗≫ (s ≫ σ') ◁ tA.hom ▷ E ⊗≫ PS.hom ▷ (G₁ ≫ E) ⊗≫
            𝟙 ((F₂ ≫ σ ≫ G₁) ≫ E) := by
        rw [← whisker_exchange]
        symm
        calc
          _ = 𝟙 (J ≫ G₁ ≫ F) ⊗≫ ιs.inv ▷ (J ≫ G₁ ≫ F) ⊗≫ s ◁ (c.hom ▷ G₁ ≫ tP.inv) ▷ F ⊗≫
              (s ≫ K) ◁ (ι.inv ▷ (H₁ ≫ F) ⊗≫ σ ◁ P.inv ⊗≫ 𝟙 (σ ≫ G₁ ≫ E)) ⊗≫
              (d.hom ≫ d.inv) ▷ (σ ≫ G₁ ≫ E) ⊗≫
              s ◁ N.hom ▷ (G₁ ≫ E) ⊗≫ (s ≫ σ') ◁ tA.hom ▷ E ⊗≫ PS.hom ▷ (G₁ ≫ E) ⊗≫
              𝟙 ((F₂ ≫ σ ≫ G₁) ≫ E) := by bicategory
          _ = _ := by rw [Iso.hom_inv_id]; bicategory
      _ = _ := by
        refine Eq.trans ?_ ((congrArg (fun z => 𝟙 (J ≫ G₁ ≫ F) ⊗≫ z ⊗≫ 𝟙 ((F₂ ≫ σ ≫ G₁) ≫ E))
          hM.symm).trans ?_) <;> bicategory
  have e₁ : 𝟙 ((σ' ≫ s) ≫ J ≫ G₁ ≫ F) ⊗≫ (σ' ≫ s) ◁ J ◁ A.hom ⊗≫
        𝟙 ((σ' ≫ s) ≫ J ≫ F₁ ≫ F) =
      𝟙 ((σ' ≫ s) ≫ J ≫ G₁ ≫ F) ⊗≫ ((σ' ≫ s) ◁ ιs.inv) ▷ (J ≫ G₁ ≫ F) ⊗≫
        (σ' ≫ s) ◁ s ◁ (c.hom ▷ G₁ ≫ tP.inv) ▷ F ⊗≫
        ((σ' ≫ s) ≫ s ≫ K) ◁ (ι.inv ▷ (H₁ ≫ F) ⊗≫ σ ◁ P.inv ⊗≫ 𝟙 (σ ≫ G₁ ≫ E)) ⊗≫
        ((σ' ≫ s) ≫ s) ◁ N.hom ▷ (G₁ ≫ E) ⊗≫ ((σ' ≫ s) ≫ s ≫ σ') ◁ tA.hom ▷ E ⊗≫
        (σ' ≫ s) ◁ PS.hom ▷ (G₁ ≫ E) ⊗≫ ((σ' ≫ s) ≫ F₂ ≫ σ) ◁ P.hom ⊗≫
        ((σ' ≫ s) ≫ F₂) ◁ ι.hom ▷ (H₁ ≫ F) ⊗≫ (σ' ≫ s) ◁ H.inv ▷ F ⊗≫
        𝟙 ((σ' ≫ s) ≫ J ≫ F₁ ≫ F) := by
    symm
    calc
      _ = 𝟙 _ ⊗≫ (σ' ≫ s) ◁ (𝟙 (J ≫ G₁ ≫ F) ⊗≫ ιs.inv ▷ (J ≫ G₁ ≫ F) ⊗≫
            s ◁ (c.hom ▷ G₁ ≫ tP.inv) ▷ F ⊗≫
            (s ≫ K) ◁ (ι.inv ▷ (H₁ ≫ F) ⊗≫ σ ◁ P.inv ⊗≫ 𝟙 (σ ≫ G₁ ≫ E)) ⊗≫
            s ◁ N.hom ▷ (G₁ ≫ E) ⊗≫ (s ≫ σ') ◁ tA.hom ▷ E ⊗≫ PS.hom ▷ (G₁ ≫ E) ⊗≫
            𝟙 ((F₂ ≫ σ ≫ G₁) ≫ E)) ⊗≫
          ((σ' ≫ s) ≫ F₂ ≫ σ) ◁ P.hom ⊗≫ ((σ' ≫ s) ≫ F₂) ◁ ι.hom ▷ (H₁ ≫ F) ⊗≫
          (σ' ≫ s) ◁ H.inv ▷ F ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (σ' ≫ s) ◁ (J ◁ A.hom ⊗≫ H.hom ▷ F ⊗≫
            F₂ ◁ (ι.inv ▷ (H₁ ≫ F) ⊗≫ σ ◁ P.inv) ⊗≫ 𝟙 ((F₂ ≫ σ ≫ G₁) ≫ E)) ⊗≫
          ((σ' ≫ s) ≫ F₂ ≫ σ) ◁ P.hom ⊗≫ ((σ' ≫ s) ≫ F₂) ◁ ι.hom ▷ (H₁ ≫ F) ⊗≫
          (σ' ≫ s) ◁ H.inv ▷ F ⊗≫ 𝟙 _ := by
        rw [k]
      _ = 𝟙 _ ⊗≫ (σ' ≫ s) ◁ J ◁ A.hom ⊗≫ (σ' ≫ s) ◁ H.hom ▷ F ⊗≫
            ((σ' ≫ s) ≫ F₂) ◁ ι.inv ▷ (H₁ ≫ F) ⊗≫
            ((σ' ≫ s) ≫ F₂ ≫ σ) ◁ (P.inv ≫ P.hom) ⊗≫
            ((σ' ≫ s) ≫ F₂) ◁ ι.hom ▷ (H₁ ≫ F) ⊗≫ (σ' ≫ s) ◁ H.inv ▷ F ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (σ' ≫ s) ◁ J ◁ A.hom ⊗≫ (σ' ≫ s) ◁ H.hom ▷ F ⊗≫
            ((σ' ≫ s) ≫ F₂) ◁ (ι.inv ≫ ι.hom) ▷ (H₁ ≫ F) ⊗≫
            (σ' ≫ s) ◁ H.inv ▷ F ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id P]; bicategory
      _ = 𝟙 _ ⊗≫ (σ' ≫ s) ◁ J ◁ A.hom ⊗≫ (σ' ≫ s) ◁ (H.hom ≫ H.inv) ▷ F ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  have e₂ : 𝟙 ((σ' ≫ s ≫ s ≫ σ' ≫ K) ≫ G₁ ≫ E) ⊗≫
        ((σ' ≫ s) ≫ s ≫ σ') ◁ tA.hom ▷ E ⊗≫
        (σ' ≫ s) ◁ PS.hom ▷ (G₁ ≫ E) ⊗≫ ((σ' ≫ s) ≫ F₂ ≫ σ) ◁ P.hom ⊗≫
        ((σ' ≫ s) ≫ F₂) ◁ ι.hom ▷ (H₁ ≫ F) ⊗≫ (σ' ≫ s) ◁ H.inv ▷ F ⊗≫
        𝟙 ((σ' ≫ s) ≫ J ≫ F₁ ≫ F) =
      𝟙 ((σ' ≫ s ≫ s ≫ σ' ≫ K) ≫ G₁ ≫ E) ⊗≫ σ' ◁ ιs.hom ▷ (σ' ≫ K ≫ G₁ ≫ E) ⊗≫
        ι'.hom ▷ (K ≫ G₁ ≫ E) ⊗≫ tA.hom ▷ E ⊗≫ G ◁ P.hom ⊗≫ L.inv ▷ (H₁ ≫ F) ⊗≫
        (σ' ≫ s) ◁ H.inv ▷ F ⊗≫ 𝟙 ((σ' ≫ s) ≫ J ≫ F₁ ≫ F) := by
    calc
      _ = 𝟙 ((σ' ≫ s ≫ s ≫ σ' ≫ K) ≫ G₁ ≫ E) ⊗≫ (σ' ≫ s ≫ s ≫ σ') ◁ tA.hom ▷ E ⊗≫
            ((σ' ≫ s) ◁ PS.hom) ▷ (G₁ ≫ E) ⊗≫ ((σ' ≫ s) ≫ F₂ ≫ σ) ◁ P.hom ⊗≫
            ((σ' ≫ s) ≫ F₂) ◁ ι.hom ▷ (H₁ ≫ F) ⊗≫ (σ' ≫ s) ◁ H.inv ▷ F ⊗≫
            𝟙 ((σ' ≫ s) ≫ J ≫ F₁ ≫ F) := by bicategory
      _ = 𝟙 ((σ' ≫ s ≫ s ≫ σ' ≫ K) ≫ G₁ ≫ E) ⊗≫ (σ' ≫ s ≫ s ≫ σ') ◁ tA.hom ▷ E ⊗≫
            σ' ◁ ιs.hom ▷ (σ' ≫ G ≫ G₁ ≫ E) ⊗≫ ι'.hom ▷ (G ≫ G₁ ≫ E) ⊗≫
            G ◁ ι.inv ▷ (G₁ ≫ E) ⊗≫
            (L.inv ▷ (σ ≫ G₁ ≫ E) ≫ ((σ' ≫ s) ≫ F₂) ◁ σ ◁ P.hom) ⊗≫
            ((σ' ≫ s) ≫ F₂) ◁ ι.hom ▷ (H₁ ≫ F) ⊗≫ (σ' ≫ s) ◁ H.inv ▷ F ⊗≫
            𝟙 ((σ' ≫ s) ≫ J ≫ F₁ ≫ F) := by rw [hPS]; bicategory
      _ = 𝟙 ((σ' ≫ s ≫ s ≫ σ' ≫ K) ≫ G₁ ≫ E) ⊗≫ (σ' ≫ s ≫ s ≫ σ') ◁ tA.hom ▷ E ⊗≫
            σ' ◁ ιs.hom ▷ (σ' ≫ G ≫ G₁ ≫ E) ⊗≫ ι'.hom ▷ (G ≫ G₁ ≫ E) ⊗≫
            G ◁ ι.inv ▷ (G₁ ≫ E) ⊗≫ (G ≫ σ ≫ σ) ◁ P.hom ⊗≫
            (L.inv ▷ (σ ≫ σ ≫ H₁ ≫ F) ≫ ((σ' ≫ s) ≫ F₂) ◁
              (𝟙 (σ ≫ σ ≫ H₁ ≫ F) ⊗≫ ι.hom ▷ (H₁ ≫ F) ⊗≫ 𝟙 (H₁ ≫ F))) ⊗≫
            (σ' ≫ s) ◁ H.inv ▷ F ⊗≫ 𝟙 ((σ' ≫ s) ≫ J ≫ F₁ ≫ F) := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 ((σ' ≫ s ≫ s ≫ σ' ≫ K) ≫ G₁ ≫ E) ⊗≫ (σ' ≫ s ≫ s ≫ σ') ◁ tA.hom ▷ E ⊗≫
            σ' ◁ ιs.hom ▷ (σ' ≫ G ≫ G₁ ≫ E) ⊗≫ ι'.hom ▷ (G ≫ G₁ ≫ E) ⊗≫
            G ◁ (ι.inv ▷ (G₁ ≫ E) ≫ (σ ≫ σ) ◁ P.hom) ⊗≫
            G ◁ (σ ◁ ι.hom) ▷ (H₁ ≫ F) ⊗≫ L.inv ▷ (H₁ ≫ F) ⊗≫
            (σ' ≫ s) ◁ H.inv ▷ F ⊗≫ 𝟙 ((σ' ≫ s) ≫ J ≫ F₁ ≫ F) := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 ((σ' ≫ s ≫ s ≫ σ' ≫ K) ≫ G₁ ≫ E) ⊗≫ (σ' ≫ s ≫ s ≫ σ') ◁ tA.hom ▷ E ⊗≫
            σ' ◁ ιs.hom ▷ (σ' ≫ G ≫ G₁ ≫ E) ⊗≫ ι'.hom ▷ (G ≫ G₁ ≫ E) ⊗≫
            G ◁ P.hom ⊗≫ G ◁ (ι.inv ≫ ι.hom) ▷ (σ ≫ H₁ ≫ F) ⊗≫ L.inv ▷ (H₁ ≫ F) ⊗≫
            (σ' ≫ s) ◁ H.inv ▷ F ⊗≫ 𝟙 ((σ' ≫ s) ≫ J ≫ F₁ ≫ F) := by
        rw [← whisker_exchange, hσ']; bicategory
      _ = 𝟙 ((σ' ≫ s ≫ s ≫ σ' ≫ K) ≫ G₁ ≫ E) ⊗≫
            (σ' ≫ s ≫ s ≫ σ') ◁ tA.hom ▷ E ⊗≫
            (𝟙 ((σ' ≫ s ≫ s ≫ σ') ≫ G ≫ G₁ ≫ E) ⊗≫ σ' ◁ ιs.hom ▷ (σ' ≫ G ≫ G₁ ≫ E) ⊗≫
              ι'.hom ▷ (G ≫ G₁ ≫ E) ⊗≫ 𝟙 (𝟙 X₀ ≫ G ≫ G₁ ≫ E)) ⊗≫
            G ◁ P.hom ⊗≫ L.inv ▷ (H₁ ≫ F) ⊗≫
            (σ' ≫ s) ◁ H.inv ▷ F ⊗≫ 𝟙 ((σ' ≫ s) ≫ J ≫ F₁ ≫ F) := by
        rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 ((σ' ≫ s ≫ s ≫ σ' ≫ K) ≫ G₁ ≫ E) ⊗≫
            ((σ' ≫ s ≫ s ≫ σ') ◁ tA.hom ▷ E ≫
              (𝟙 (σ' ≫ s ≫ s ≫ σ') ⊗≫ σ' ◁ ιs.hom ▷ σ' ⊗≫ ι'.hom ⊗≫ 𝟙 (𝟙 X₀)) ▷
                ((G ≫ G₁) ≫ E)) ⊗≫
            G ◁ P.hom ⊗≫ L.inv ▷ (H₁ ≫ F) ⊗≫
            (σ' ≫ s) ◁ H.inv ▷ F ⊗≫ 𝟙 ((σ' ≫ s) ≫ J ≫ F₁ ≫ F) := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  have e₃ : 𝟙 (K ≫ G₁ ≫ E) ⊗≫ K ◁ P.hom ⊗≫ N.hom ▷ (H₁ ≫ F) ⊗≫
        σ' ◁ (tP.hom ≫ c.inv ▷ G₁) ▷ F ⊗≫
        ((σ' ≫ s) ◁ ιs.inv) ▷ (J ≫ G₁ ≫ F) ⊗≫
        (σ' ≫ s) ◁ s ◁ (c.hom ▷ G₁ ≫ tP.inv) ▷ F ⊗≫
        ((σ' ≫ s) ≫ s ≫ K) ◁ (ι.inv ▷ (H₁ ≫ F) ⊗≫ σ ◁ P.inv ⊗≫ 𝟙 (σ ≫ G₁ ≫ E)) ⊗≫
        ((σ' ≫ s) ≫ s) ◁ N.hom ▷ (G₁ ≫ E) ⊗≫ σ' ◁ ιs.hom ▷ (σ' ≫ K ≫ G₁ ≫ E) ⊗≫
        ι'.hom ▷ (K ≫ G₁ ≫ E) ⊗≫ 𝟙 (K ≫ G₁ ≫ E) = 𝟙 _ := by
    calc
      _ = 𝟙 (K ≫ G₁ ≫ E) ⊗≫ K ◁ P.hom ⊗≫ N.hom ▷ (H₁ ≫ F) ⊗≫
            σ' ◁ (tP.hom ≫ c.inv ▷ G₁) ▷ F ⊗≫
            σ' ◁ (s ◁ ιs.inv) ▷ (J ≫ G₁ ≫ F) ⊗≫
            (σ' ≫ s ≫ s) ◁ (c.hom ▷ G₁ ≫ tP.inv) ▷ F ⊗≫
            ((σ' ≫ s ≫ s) ◁ (𝟙 (K ≫ H₁ ≫ F) ⊗≫ K ◁ (ι.inv ▷ (H₁ ≫ F) ⊗≫
                σ ◁ P.inv ⊗≫ 𝟙 (σ ≫ G₁ ≫ E)) ⊗≫ N.hom ▷ (G₁ ≫ E) ⊗≫
                𝟙 (σ' ≫ K ≫ G₁ ≫ E)) ≫
              (𝟙 (σ' ≫ s ≫ s) ⊗≫ σ' ◁ ιs.hom ⊗≫ 𝟙 σ') ▷ (σ' ≫ K ≫ G₁ ≫ E)) ⊗≫
            ι'.hom ▷ (K ≫ G₁ ≫ E) ⊗≫ 𝟙 (K ≫ G₁ ≫ E) := by bicategory
      _ = 𝟙 (K ≫ G₁ ≫ E) ⊗≫ K ◁ P.hom ⊗≫ N.hom ▷ (H₁ ≫ F) ⊗≫
            σ' ◁ (tP.hom ≫ c.inv ▷ G₁) ▷ F ⊗≫
            σ' ◁ (ιs.inv ▷ (s ≫ J ≫ G₁ ≫ F) ≫
              (s ≫ s) ◁ (𝟙 (s ≫ J ≫ G₁ ≫ F) ⊗≫ c.hom ▷ (G₁ ≫ F) ⊗≫ tP.inv ▷ F ⊗≫
                𝟙 (K ≫ H₁ ≫ F))) ⊗≫
            σ' ◁ ιs.hom ▷ (K ≫ H₁ ≫ F) ⊗≫
            σ' ◁ K ◁ (ι.inv ▷ (H₁ ≫ F) ⊗≫ σ ◁ P.inv ⊗≫ 𝟙 (σ ≫ G₁ ≫ E)) ⊗≫
            σ' ◁ N.hom ▷ (G₁ ≫ E) ⊗≫ ι'.hom ▷ (K ≫ G₁ ≫ E) ⊗≫ 𝟙 (K ≫ G₁ ≫ E) := by
        rw [whisker_exchange, hs]; bicategory
      _ = 𝟙 (K ≫ G₁ ≫ E) ⊗≫ K ◁ P.hom ⊗≫ N.hom ▷ (H₁ ≫ F) ⊗≫
            σ' ◁ (tP.hom ≫ (c.inv ≫ c.hom) ▷ G₁ ≫ tP.inv) ▷ F ⊗≫
            σ' ◁ (ιs.inv ≫ ιs.hom) ▷ (K ≫ H₁ ≫ F) ⊗≫
            σ' ◁ K ◁ (ι.inv ▷ (H₁ ≫ F) ⊗≫ σ ◁ P.inv ⊗≫ 𝟙 (σ ≫ G₁ ≫ E)) ⊗≫
            σ' ◁ N.hom ▷ (G₁ ≫ E) ⊗≫ ι'.hom ▷ (K ≫ G₁ ≫ E) ⊗≫ 𝟙 (K ≫ G₁ ≫ E) := by
        rw [← whisker_exchange]; bicategory
      _ = 𝟙 (K ≫ G₁ ≫ E) ⊗≫ K ◁ P.hom ⊗≫
            (N.hom ▷ (H₁ ≫ F) ≫ (σ' ≫ K) ◁ (𝟙 (H₁ ≫ F) ⊗≫ ι.inv ▷ (H₁ ≫ F) ⊗≫ σ ◁ P.inv ⊗≫
              𝟙 (σ ≫ G₁ ≫ E))) ⊗≫
            σ' ◁ N.hom ▷ (G₁ ≫ E) ⊗≫ ι'.hom ▷ (K ≫ G₁ ≫ E) ⊗≫ 𝟙 (K ≫ G₁ ≫ E) := by
        rw [Iso.inv_hom_id c, id_whiskerRight, Category.id_comp, Iso.hom_inv_id tP,
          Iso.inv_hom_id ιs]
        bicategory
      _ = 𝟙 (K ≫ G₁ ≫ E) ⊗≫ K ◁ P.hom ⊗≫
            K ◁ (σ ◁ ι.inv) ▷ (H₁ ≫ F) ⊗≫ (K ≫ σ ≫ σ) ◁ P.inv ⊗≫
            (𝟙 (K ≫ σ ≫ σ) ⊗≫ N.hom ▷ σ ⊗≫ σ' ◁ N.hom ⊗≫ ι'.hom ▷ K ⊗≫ 𝟙 K) ▷ (G₁ ≫ E) ⊗≫
            𝟙 (K ≫ G₁ ≫ E) := by rw [← whisker_exchange]; bicategory
      _ = 𝟙 (K ≫ G₁ ≫ E) ⊗≫ K ◁ P.hom ⊗≫ K ◁ ι.inv ▷ (σ ≫ H₁ ≫ F) ⊗≫
            K ◁ ((σ ≫ σ) ◁ (𝟙 (σ ≫ H₁ ≫ F) ⊗≫ P.inv ⊗≫ 𝟙 (G₁ ≫ E)) ≫ ι.hom ▷ (G₁ ≫ E)) ⊗≫
            𝟙 (K ≫ G₁ ≫ E) := by rw [← hN, hσ]; bicategory
      _ = 𝟙 (K ≫ G₁ ≫ E) ⊗≫ K ◁ P.hom ⊗≫ K ◁ (ι.inv ≫ ι.hom) ▷ (σ ≫ H₁ ≫ F) ⊗≫
            K ◁ P.inv ⊗≫ 𝟙 (K ≫ G₁ ≫ E) := by rw [whisker_exchange]; bicategory
      _ = 𝟙 (K ≫ G₁ ≫ E) ⊗≫ K ◁ (P.hom ≫ P.inv) ⊗≫ 𝟙 (K ≫ G₁ ≫ E) := by
        rw [Iso.inv_hom_id]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  calc
    _ = 𝟙 (K ≫ G₁ ≫ E) ⊗≫ K ◁ P.hom ⊗≫ N.hom ▷ (H₁ ≫ F) ⊗≫
          σ' ◁ tP.hom ▷ F ⊗≫ σ' ◁ (c.inv ≫ c.hom) ▷ (G₁ ≫ F) ⊗≫ (σ' ≫ R) ◁ A.hom ⊗≫
          𝟙 (((σ' ≫ R) ≫ F₁) ≫ F) := by rw [Iso.inv_hom_id c]; bicategory
    _ = 𝟙 (K ≫ G₁ ≫ E) ⊗≫ K ◁ P.hom ⊗≫ N.hom ▷ (H₁ ≫ F) ⊗≫
          σ' ◁ (tP.hom ≫ c.inv ▷ G₁) ▷ F ⊗≫
          ((σ' ◁ c.hom) ▷ (G₁ ≫ F) ≫ (σ' ≫ R) ◁ A.hom) ⊗≫
          𝟙 (((σ' ≫ R) ≫ F₁) ≫ F) := by bicategory
    _ = 𝟙 (K ≫ G₁ ≫ E) ⊗≫ K ◁ P.hom ⊗≫ N.hom ▷ (H₁ ≫ F) ⊗≫
          σ' ◁ (tP.hom ≫ c.inv ▷ G₁) ▷ F ⊗≫
          (𝟙 ((σ' ≫ s) ≫ J ≫ G₁ ≫ F) ⊗≫ (σ' ≫ s) ◁ J ◁ A.hom ⊗≫
            𝟙 ((σ' ≫ s) ≫ J ≫ F₁ ≫ F)) ⊗≫ σ' ◁ c.hom ▷ (F₁ ≫ F) ⊗≫
          𝟙 (((σ' ≫ R) ≫ F₁) ≫ F) := by rw [← whisker_exchange]; bicategory
    _ = 𝟙 (K ≫ G₁ ≫ E) ⊗≫ K ◁ P.hom ⊗≫ N.hom ▷ (H₁ ≫ F) ⊗≫
          σ' ◁ (tP.hom ≫ c.inv ▷ G₁) ▷ F ⊗≫
          ((σ' ≫ s) ◁ ιs.inv) ▷ (J ≫ G₁ ≫ F) ⊗≫
          (σ' ≫ s) ◁ s ◁ (c.hom ▷ G₁ ≫ tP.inv) ▷ F ⊗≫
          ((σ' ≫ s) ≫ s ≫ K) ◁ (ι.inv ▷ (H₁ ≫ F) ⊗≫ σ ◁ P.inv ⊗≫ 𝟙 (σ ≫ G₁ ≫ E)) ⊗≫
          ((σ' ≫ s) ≫ s) ◁ N.hom ▷ (G₁ ≫ E) ⊗≫
          (𝟙 ((σ' ≫ s ≫ s ≫ σ' ≫ K) ≫ G₁ ≫ E) ⊗≫
            ((σ' ≫ s) ≫ s ≫ σ') ◁ tA.hom ▷ E ⊗≫
            (σ' ≫ s) ◁ PS.hom ▷ (G₁ ≫ E) ⊗≫ ((σ' ≫ s) ≫ F₂ ≫ σ) ◁ P.hom ⊗≫
            ((σ' ≫ s) ≫ F₂) ◁ ι.hom ▷ (H₁ ≫ F) ⊗≫ (σ' ≫ s) ◁ H.inv ▷ F ⊗≫
            𝟙 ((σ' ≫ s) ≫ J ≫ F₁ ≫ F)) ⊗≫ σ' ◁ c.hom ▷ (F₁ ≫ F) ⊗≫
          𝟙 (((σ' ≫ R) ≫ F₁) ≫ F) := by rw [e₁]; bicategory
    _ = 𝟙 (K ≫ G₁ ≫ E) ⊗≫
          (𝟙 (K ≫ G₁ ≫ E) ⊗≫ K ◁ P.hom ⊗≫ N.hom ▷ (H₁ ≫ F) ⊗≫
            σ' ◁ (tP.hom ≫ c.inv ▷ G₁) ▷ F ⊗≫
            ((σ' ≫ s) ◁ ιs.inv) ▷ (J ≫ G₁ ≫ F) ⊗≫
            (σ' ≫ s) ◁ s ◁ (c.hom ▷ G₁ ≫ tP.inv) ▷ F ⊗≫
            ((σ' ≫ s) ≫ s ≫ K) ◁ (ι.inv ▷ (H₁ ≫ F) ⊗≫ σ ◁ P.inv ⊗≫ 𝟙 (σ ≫ G₁ ≫ E)) ⊗≫
            ((σ' ≫ s) ≫ s) ◁ N.hom ▷ (G₁ ≫ E) ⊗≫ σ' ◁ ιs.hom ▷ (σ' ≫ K ≫ G₁ ≫ E) ⊗≫
            ι'.hom ▷ (K ≫ G₁ ≫ E) ⊗≫ 𝟙 (K ≫ G₁ ≫ E)) ⊗≫
          tA.hom ▷ E ⊗≫ G ◁ P.hom ⊗≫ L.inv ▷ (H₁ ≫ F) ⊗≫
          (σ' ≫ s) ◁ H.inv ▷ F ⊗≫ σ' ◁ c.hom ▷ (F₁ ≫ F) ⊗≫
          𝟙 (((σ' ≫ R) ≫ F₁) ≫ F) := by rw [e₂]; bicategory
    _ = _ := by rw [e₃]; bicategory

end Abstract

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom} {β γ : m ≅ braiding a a ≫ m}

/-- The passage of a colour by itself turned over is that of the reverse braiding. -/
theorem headPass_flip {Y : M}
    (hγ : pantsBraid m γ (tensorObj a Y) = (λ_ _).symm ≪≫
      whiskerRightIso (swapHeadInvolution a a (tensorObj a Y)).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (pantsBraid m β (tensorObj a Y)).symm) :
    Carries.flip (headPass α β Y) = headPass α γ Y := by
  rw [show Carries.flip (headPass α β Y) = _ from flip_passage
    (swapHeadInvolution a a (tensorObj a Y)) (pantsAssoc α Y) (pantsBraid m β (tensorObj a Y))]
  simp only [headPass, hγ]

variable (m) in
/-- The exchange in front of the pants undoes the slide past them. -/
theorem pantsSwap_slide (c : M) :
    (swapHead a a (tensorObj a c) ≫ tensorHom (𝟙 a) (swapHead a a c)) ◁ (pantsSwap m c).hom =
      𝟙 _ ⊗≫ swapHead a a (tensorObj a c) ◁
          (cancelTensorLeft a (swapHeadInvolution a a c)).hom ▷
            (swapHead a a (tensorObj a c) ≫ tensorHom (𝟙 a) (pantsHead m c)) ⊗≫
        (swapHeadInvolution a a (tensorObj a c)).hom ▷ tensorHom (𝟙 a) (pantsHead m c) ⊗≫
        tensorHom (𝟙 a) (pantsHead m c) ◁ (swapHeadInvolution a a c).inv ⊗≫
        (pantsSlide m c).inv ▷ swapHead a a c ⊗≫ 𝟙 _ := by
  have key : ∀ {x y z : M} {f : x ⟶ y} {f' : y ⟶ x} (j : WeakInverse f f') {h k : y ⟶ z}
      (Y : f ≫ h ≅ f ≫ k), f ◁ (j.whiskerLeftPreimage Y).inv = Y.inv :=
      fun {_ _ _ _ _} j _ _ Y => by
    rw [← Category.comp_id (_ ◁ _), ← Iso.hom_inv_id Y, ← Category.assoc,
      ← WeakInverse.whiskerLeft_whiskerLeftPreimage j Y, ← Bicategory.whiskerLeft_comp,
      Iso.inv_hom_id, Bicategory.whiskerLeft_id, Category.id_comp]
  dsimp only [pantsSwap, BicatSquare.invertSides, Iso.trans_hom, Iso.symm_hom]
  rw [Bicategory.whiskerLeft_comp]
  erw [key]
  dsimp [swapPairInverse, cancelTensorLeft, whiskerLeftIso, whiskerRightIso]
  bicategory

/-- The join carries the passage of the joined colours to the passage of their colour by itself. -/
theorem isCompatible_join_collide (q : ℕ)
    (hγ : pantsBraid m γ (slots a (q + 1)) = (λ_ _).symm ≪≫
      whiskerRightIso (swapHeadInvolution a a (slots a (q + 1))).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (pantsBraid m β (slots a (q + 1))).symm)
    (hj : (ColourMap.join α γ q).IsNatural α l) :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsAssoc α (slots a q)))
        (headPass α β (slots a q)))
      (BicatSquare.paste (Carries.shift (headPass α β (slots a q))) (pantsAssoc α (slots a q)))
      (pantsCarries m (pantsHead m (slots a q))) (headPass α β (slots a q)) := by
  have hM : BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (headPass α γ (slots a q)))
        (headPass α γ (slots a q)))
      (BicatSquare.paste (pantsHeadNat m (pantsHead m (slots a q))) (headPass α γ (slots a q)))
      (merge m α (q + 2) (Fin.succ 0)) (merge m α (q + 1) 0) := hj.merge (Fin.succ 0)
  rw [← headPass_flip hγ] at hM
  refine collide_of_merge (swapHeadInvolution a a (slots a (q + 1)))
    (swapHeadInvolution a a (slots a (q + 2)))
    (cancelTensorLeft a (swapHeadInvolution a a (slots a (q + 1))))
    (compTensorLeft a _ _) (compTensorLeft a _ _)
    (headPass α β (slots a q)) (pantsAssoc α (slots a q))
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsAssoc α (slots a q)))
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (headPass α β (slots a q)))
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (headPass α β (slots a q)).flip)
    (swapHeadNat (𝟙 a) (𝟙 a) (pantsHead m (slots a q)))
    (pantsHeadNat m (pantsHead m (slots a q))) (pantsSlide m (slots a (q + 1)))
    (pantsSwap m (slots a (q + 1))) ?_ ?_ ?_ ?_ ?_ hM
  · exact whiskerLeft_inv_of_isZigzag (isZigzag_swapHeadInvolution a a _)
  · refine whiskerLeft_inv_of_isZigzag ?_
    rw [cancelTensorLeft_eq]
    exact IsZigzag.map (SymmetricMonoidalHomomorphism.leftTensoring a)
      (isZigzag_swapHeadInvolution a a (slots a (q + 1)))
  · rw [tensor_id_eq_leftTensoring, tensor_id_eq_leftTensoring, cancelTensorLeft_eq,
      SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    exact mapPseudofunctor_flip (SymmetricMonoidalHomomorphism.leftTensoring a) _ _
  · refine (pantsSwap_slide m (slots a (q + 1))).trans ?_
    dsimp [swapPair, slots]
    bicategory
  · have h := swapHeadInvolution_natural (𝟙 a) (𝟙 a) (pantsHead m (slots a q))
    simp only [BicatSquare.IsCompatible] at h
    dsimp [BicatSquare.paste, BicatSquare.id, whiskerLeftIso, whiskerRightIso] at h
    calc
      _ = 𝟙 _ ⊗≫ (tensorHom (𝟙 a) (tensorHom (𝟙 a) (pantsHead m (slots a q))) ◁
            (swapHeadInvolution a a (slots a (q + 1))).hom ≫ (ρ_ _).hom ≫ (λ_ _).inv) ⊗≫ 𝟙 _ := by
        bicategory
      _ = _ := by rw [h]; bicategory

/-- A natural join carries exchanges when that of the reverse braiding is natural. -/
theorem isBraidNatural_join {q : ℕ} (hj : (ColourMap.join α β q).IsNatural α l)
    (hj' : (ColourMap.join α γ q).IsNatural α l)
    (hγ : pantsBraid m γ (slots a (q + 1)) = (λ_ _).symm ≪≫
      whiskerRightIso (swapHeadInvolution a a (slots a (q + 1))).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (pantsBraid m β (slots a (q + 1))).symm) :
    (ColourMap.join α β q).IsBraidNatural i β α l where
  toIsNatural := hj
  collide c d h e := by
    have k := isCompatible_join_collide q hγ hj'
    induction c using Fin.cases with
    | zero =>
      induction d using Fin.cases with
      | zero => exact absurd rfl h
      | succ d =>
        obtain rfl : d = 0 := (show (0 : Fin (q + 1)) = d from e).symm
        refine ⟨_, .flip 0, ?_⟩
        have e₁ : passDistinct m (q + 2) 0 (Fin.succ 0) h =
            (pantsCarries m (pantsHead m (slots a q))).flip := by
          rw [passDistinct_symm m _ _ h.symm, passDistinct_succ_zero m 0 h.symm]
          rfl
        rw [e₁]
        exact isCompatible_flip k
    | succ c =>
      induction d using Fin.cases with
      | zero =>
        obtain rfl : c = 0 := e
        refine ⟨_, .self 0, ?_⟩
        rw [passDistinct_succ_zero m 0 h]
        exact k
      | succ d => exact absurd (congrArg Fin.succ (show c = d from e)) h

end BordismPresentation.Push.Forest
