/-
The slide of a factor past pants commutes with the braiding of the pants.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PantsNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.MapSquare
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Flip
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidBlocks

/-!
# Slides past braided pants

A factor slides past an exchange within a pair by the braid relation, so it slides past the pants
at the head compatibly with the cell by which these absorb an exchange of their two factors.  So
colours behind a slot pass one another, and themselves, by the shifts of their passages.

## Main results

* `Push.Forest.swapPairSquare_braiding`: the slide past the braiding of a pair.
* `Push.Forest.pantsSlide_braid`: the slide past braided pants.
* `Push.Forest.pass_succ_succ`: two colours, possibly equal, pass behind a slot by the shift of
  their passage.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

section Abstract

variable {B : Type u} [Bicategory.{w, v} B]

/-- A pseudofunctor sends a cell between composites put together from three to their images. -/
theorem map₂_assembled {C : Type u} [Bicategory.{w, v} C] (F : B ⥤ᵖ C) {x y z t : B} {P : x ⟶ y}
    {k k' : y ⟶ z} {b : y ⟶ t} {g : t ⟶ z} {s : x ⟶ x} {P' : x ⟶ t}
    (η : k ≅ k') (θ : b ≫ g ≅ k') (ζ : s ≫ P' ≅ P ≫ b) :
    F.map₂Iso (whiskerLeftIso P (η ≪≫ θ.symm) ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso ζ.symm g ≪≫ α_ _ _ _) ≪≫ (F.mapComp s (P' ≫ g)).symm.symm =
      (F.mapComp P k).symm.symm ≪≫ whiskerLeftIso _ (F.map₂Iso η) ≪≫
        whiskerLeftIso _ ((F.mapComp b g).symm ≪≫ F.map₂Iso θ).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso
          ((F.mapComp s P').symm ≪≫ F.map₂Iso ζ ≪≫ (F.mapComp P b).symm.symm).symm _ ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso _ (F.mapComp P' g).symm := by
  ext
  change F.map₂ (P ◁ (η.hom ≫ θ.inv) ≫ (α_ P b g).inv ≫ ζ.inv ▷ g ≫ (α_ s P' g).hom) ≫
      (F.mapComp s (P' ≫ g)).hom = _
  simp [F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_associator, map₂_associator_inv]

/-- The square of an exchange turned along its associators, an inserted unit. -/
theorem mate_exchangeSquare {A A' Z : B} (e : A ≌ A') (e' : A ≌ Z) (b : A ⟶ A) :
    (BicatSquare.mate (e := e) (e' := e') (f := b) (g := e.inv ≫ b ≫ e'.hom)
      ((λ_ (b ≫ e'.hom)).symm ≪≫ whiskerRightIso e.unit _ ≪≫ α_ _ _ _)).inv =
      𝟙 _ ⊗≫ e.inv ◁ b ◁ e'.unit.hom ⊗≫ 𝟙 _ := by
  have z : e.inv ◁ e.unit.hom ⊗≫ e.counit.hom ▷ e.inv ⊗≫ 𝟙 e.inv =
      𝟙 (e.inv ≫ 𝟙 A) ⊗≫ 𝟙 e.inv := by
    have h := isZigzag_equivalence_inv e
    simp only [IsZigzag, Iso.symm_hom] at h
    calc
      _ = 𝟙 _ ⊗≫ e.inv ◁ e.unit.hom ⊗≫ (e.counit.hom ▷ e.inv ≫ (λ_ _).hom) := by bicategory
      _ = 𝟙 _ ⊗≫ e.inv ◁ (e.unit.hom ≫ e.unit.inv) ⊗≫ 𝟙 _ := by rw [h]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ e.inv ◁ b ◁ e'.unit.hom ⊗≫
          (e.inv ◁ e.unit.hom ⊗≫ e.counit.hom ▷ e.inv ⊗≫ 𝟙 e.inv) ▷
            (b ≫ e'.hom ≫ e'.inv) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [z]; bicategory

/-- Two exchanges with the members of a pair slide past the exchange within it. -/
theorem whiskered_pairBraid {P Q₀ P₁ Q₁ : B} {w : P ⟶ Q₀} {ts : P ⟶ P}
    {tA : P ⟶ P₁} {tb : P₁ ⟶ P₁} {S : P₁ ⟶ Q₁} {b : Q₁ ⟶ Q₁} {A : Q₁ ⟶ Q₀}
    {Ai : Q₀ ⟶ Q₁} (bx : w ≅ tA ≫ S ≫ A) (u : 𝟙 Q₁ ≅ A ≫ Ai)
    (sl : BicatSquare S S tb b) (Mt : BicatSquare tA tA ts tb)
    (Ma : BicatSquare Ai Ai (Ai ≫ b ≫ A) b) (BR : BicatSquare ts (Ai ≫ b ≫ A) w w)
    (hM : Ma.inv = 𝟙 _ ⊗≫ Ai ◁ b ◁ u.hom ⊗≫ 𝟙 _)
    (hBR : BR.hom = 𝟙 _ ⊗≫ bx.hom ▷ (Ai ≫ b ≫ A) ⊗≫
      (tA ≫ S) ◁ ((λ_ (b ≫ A)).symm ≪≫ whiskerRightIso u _ ≪≫ α_ A Ai (b ≫ A)).inv ⊗≫
      tA ◁ sl.inv ▷ A ⊗≫ Mt.inv ▷ (S ≫ A) ⊗≫ ts ◁ bx.inv) :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (whiskerRightIso bx Ai ≪⊗≫ whiskerLeftIso (tA ≫ S) u.symm ≪⊗≫ Iso.refl _ :
          BicatSquare tA Ai w S)
        (Iso.symm sl : BicatSquare tb b S S))
      (BicatSquare.paste BR
        (whiskerRightIso bx Ai ≪⊗≫ whiskerLeftIso (tA ≫ S) u.symm ≪⊗≫ Iso.refl _ :
          BicatSquare tA Ai w S))
      Mt.symm Ma.symm := by
  simp only [BicatSquare.IsCompatible, Iso.symm_hom]
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  rw [hM, hBR]
  dsimp [whiskerLeftIso, whiskerRightIso]
  calc
    _ = 𝟙 _ ⊗≫ (w ◁ (Ai ≫ b) ◁ u.hom ≫ bx.hom ▷ ((Ai ≫ b) ≫ A ≫ Ai)) ⊗≫
          (tA ≫ S) ◁ u.inv ▷ (b ≫ A ≫ Ai) ⊗≫ tA ◁ sl.inv ▷ (A ≫ Ai) ⊗≫
          Mt.inv ▷ (S ≫ A ≫ Ai) ⊗≫ ts ◁ (bx.inv ≫ bx.hom) ▷ Ai ⊗≫
          (ts ≫ tA ≫ S) ◁ u.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ bx.hom ▷ (Ai ≫ b) ⊗≫ (tA ≫ S) ◁ ((A ≫ Ai) ◁ b ◁ u.hom ≫
            u.inv ▷ (b ≫ A ≫ Ai)) ⊗≫ tA ◁ sl.inv ▷ (A ≫ Ai) ⊗≫
          (Mt.inv ▷ (S ≫ A ≫ Ai) ≫ (ts ≫ tA) ◁ S ◁ u.inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ bx.hom ▷ (Ai ≫ b) ⊗≫ (tA ≫ S) ◁ ((A ≫ Ai) ◁ b ◁ u.hom ≫
            u.inv ▷ (b ≫ A ≫ Ai)) ⊗≫
          tA ◁ (sl.inv ▷ (A ≫ Ai) ≫ (tb ≫ S) ◁ u.inv) ⊗≫ Mt.inv ▷ S ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ bx.hom ▷ (Ai ≫ b) ⊗≫ (tA ≫ S) ◁ ((A ≫ Ai) ◁ b ◁ u.hom ≫
            u.inv ▷ (b ≫ A ≫ Ai)) ⊗≫
          tA ◁ (S ≫ b) ◁ u.inv ⊗≫ tA ◁ sl.inv ⊗≫ Mt.inv ▷ S ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (θ := u.inv) (η := sl.inv)]; bicategory
    _ = 𝟙 _ ⊗≫ bx.hom ▷ (Ai ≫ b) ⊗≫ (tA ≫ S) ◁ u.inv ▷ b ⊗≫
          (tA ≫ S) ◁ b ◁ (u.hom ≫ u.inv) ⊗≫ tA ◁ sl.inv ⊗≫ Mt.inv ▷ S ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

section Braid

variable {A Q : B} {sh σ : A ⟶ A} {s : Q ⟶ Q} {P' TP : A ⟶ Q} (ιh : sh ≫ sh ≅ 𝟙 A)
  (ισ : σ ≫ σ ≅ 𝟙 A) (Br : sh ≫ σ ≫ sh ≅ σ ≫ sh ≫ σ)

/-- The braid relation mated along cancellations, from its other mate. -/
theorem braid_mate_snd
    (h : (Br.hom ▷ sh ⊗≫ σ ◁ Br.hom ⊗≫ ισ.hom ▷ (sh ≫ σ) ⊗≫ 𝟙 (sh ≫ σ)) =
      𝟙 ((sh ≫ σ ≫ sh) ≫ sh) ⊗≫ (sh ≫ σ) ◁ ιh.hom ⊗≫ 𝟙 (sh ≫ σ)) :
    𝟙 (sh ≫ σ) ⊗≫ ισ.inv ▷ (sh ≫ σ) ⊗≫ σ ◁ Br.inv ⊗≫ 𝟙 (σ ≫ sh ≫ σ ≫ sh) =
      𝟙 (sh ≫ σ) ⊗≫ (sh ≫ σ) ◁ ιh.inv ⊗≫ Br.hom ▷ sh ⊗≫ 𝟙 (σ ≫ sh ≫ σ ≫ sh) := by
  calc
    _ = 𝟙 (sh ≫ σ) ⊗≫ (sh ≫ σ) ◁ (ιh.inv ≫ ιh.hom) ⊗≫ ισ.inv ▷ (sh ≫ σ) ⊗≫ σ ◁ Br.inv ⊗≫
          𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 (sh ≫ σ) ⊗≫ (sh ≫ σ) ◁ ιh.inv ⊗≫
          (𝟙 ((sh ≫ σ ≫ sh) ≫ sh) ⊗≫ (sh ≫ σ) ◁ ιh.hom ⊗≫ 𝟙 (sh ≫ σ)) ⊗≫
            ισ.inv ▷ (sh ≫ σ) ⊗≫ σ ◁ Br.inv ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 (sh ≫ σ) ⊗≫ (sh ≫ σ) ◁ ιh.inv ⊗≫ Br.hom ▷ sh ⊗≫ σ ◁ Br.hom ⊗≫
          (ισ.hom ≫ ισ.inv) ▷ (sh ≫ σ) ⊗≫ σ ◁ Br.inv ⊗≫ 𝟙 _ := by rw [← h]; bicategory
    _ = 𝟙 (sh ≫ σ) ⊗≫ (sh ≫ σ) ◁ ιh.inv ⊗≫ Br.hom ▷ sh ⊗≫
          σ ◁ (Br.hom ≫ Br.inv) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The inserted pair of two exchanges of a factor passes an exchange of the other two. -/
theorem unit_braid
    (h₁ : 𝟙 (σ ≫ sh) ⊗≫ ιh.inv ▷ (σ ≫ sh) ⊗≫ sh ◁ Br.hom ⊗≫ 𝟙 (sh ≫ σ ≫ sh ≫ σ) =
      𝟙 (σ ≫ sh) ⊗≫ (σ ≫ sh) ◁ ισ.inv ⊗≫ Br.inv ▷ σ ⊗≫ 𝟙 (sh ≫ σ ≫ sh ≫ σ))
    (h₂ : 𝟙 (sh ≫ σ) ⊗≫ ισ.inv ▷ (sh ≫ σ) ⊗≫ σ ◁ Br.inv ⊗≫ 𝟙 (σ ≫ sh ≫ σ ≫ sh) =
      𝟙 (sh ≫ σ) ⊗≫ (sh ≫ σ) ◁ ιh.inv ⊗≫ Br.hom ▷ sh ⊗≫ 𝟙 (σ ≫ sh ≫ σ ≫ sh)) :
    𝟙 σ ⊗≫ ιh.inv ▷ σ ⊗≫ sh ◁ ισ.inv ▷ (sh ≫ σ) ⊗≫ (sh ≫ σ) ◁ Br.inv ⊗≫
        𝟙 (sh ≫ σ ≫ sh ≫ σ ≫ sh) =
      𝟙 σ ⊗≫ σ ◁ ιh.inv ⊗≫ (σ ≫ sh) ◁ ισ.inv ▷ sh ⊗≫ Br.inv ▷ (σ ≫ sh) ⊗≫
        𝟙 (sh ≫ σ ≫ sh ≫ σ ≫ sh) := by
  calc
    _ = 𝟙 σ ⊗≫ ιh.inv ▷ σ ⊗≫
          sh ◁ (𝟙 (sh ≫ σ) ⊗≫ ισ.inv ▷ (sh ≫ σ) ⊗≫ σ ◁ Br.inv ⊗≫ 𝟙 (σ ≫ sh ≫ σ ≫ sh)) ⊗≫
          𝟙 _ := by bicategory
    _ = 𝟙 σ ⊗≫ (ιh.inv ▷ (σ ≫ 𝟙 A) ≫ (sh ≫ sh) ◁ σ ◁ ιh.inv) ⊗≫ sh ◁ Br.hom ▷ sh ⊗≫
          𝟙 _ := by rw [h₂]; bicategory
    _ = 𝟙 σ ⊗≫ σ ◁ ιh.inv ⊗≫
          (𝟙 (σ ≫ sh) ⊗≫ ιh.inv ▷ (σ ≫ sh) ⊗≫ sh ◁ Br.hom ⊗≫ 𝟙 (sh ≫ σ ≫ sh ≫ σ)) ▷ sh ⊗≫
          𝟙 _ := by rw [← whisker_exchange]; bicategory
    _ = _ := by rw [h₁]; bicategory

/-- A slide past pants, inverted, commutes with the absorbed exchanges once the slide does. -/
theorem whiskered_slideInverse (j : s ≫ s ≅ 𝟙 Q) (PS : (sh ≫ σ) ≫ P' ≅ TP ≫ s)
    (pb : P' ≅ sh ≫ P') (Tc : TP ≅ σ ≫ TP) (J : P' ≫ s ⟶ (σ ≫ sh) ≫ TP)
    (hJ₀ : (sh ≫ σ) ◁ J = ((α_ (sh ≫ σ) P' s).symm ≪≫ whiskerRightIso PS s ≪≫ α_ TP s s ≪≫
      whiskerLeftIso TP j ≪≫ ρ_ TP ≪≫ (λ_ TP).symm ≪≫
      whiskerRightIso (ιh.symm ≪≫ whiskerLeftIso sh ((λ_ sh).symm ≪≫
        whiskerRightIso ισ.symm sh ≪≫ α_ σ σ sh) ≪≫ (α_ sh σ (σ ≫ sh)).symm) TP ≪≫
      α_ (sh ≫ σ) (σ ≫ sh) TP).hom)
    (hK : (sh ≫ σ) ◁ pb.hom ≫ (α_ (sh ≫ σ) sh P').inv ≫
        ((α_ sh σ sh).hom ≫ Br.hom) ▷ P' ≫ (α_ σ (sh ≫ σ) P').hom ≫ σ ◁ PS.hom ≫
          (α_ σ TP s).inv = PS.hom ≫ Tc.hom ▷ s)
    (hU : 𝟙 σ ⊗≫ ιh.inv ▷ σ ⊗≫ sh ◁ ισ.inv ▷ (sh ≫ σ) ⊗≫ (sh ≫ σ) ◁ Br.inv ⊗≫
        𝟙 (sh ≫ σ ≫ sh ≫ σ ≫ sh) =
      𝟙 σ ⊗≫ σ ◁ ιh.inv ⊗≫ (σ ≫ sh) ◁ ισ.inv ▷ sh ⊗≫ Br.inv ▷ (σ ≫ sh) ⊗≫
        𝟙 (sh ≫ σ ≫ sh ≫ σ ≫ sh)) :
    J ⊗≫ (σ ≫ sh) ◁ Tc.hom ⊗≫ Br.inv ▷ TP ⊗≫ 𝟙 (sh ≫ (σ ≫ sh) ≫ TP) =
      𝟙 _ ⊗≫ pb.hom ▷ s ⊗≫ sh ◁ J := by
  have i : (σ ≫ sh) ≫ (sh ≫ σ) ≅ 𝟙 A :=
    α_ _ _ _ ≪≫ whiskerLeftIso σ ((α_ _ _ _).symm ≪≫ whiskerRightIso ιh σ ≪≫ λ_ σ) ≪≫ ισ
  refine whiskerLeft_injective_of_iso i ?_
  have hJ : (sh ≫ σ) ◁ J = 𝟙 _ ⊗≫ PS.hom ▷ s ⊗≫ TP ◁ j.hom ⊗≫ ιh.inv ▷ TP ⊗≫
      sh ◁ ισ.inv ▷ (sh ≫ TP) ⊗≫ 𝟙 _ := by
    rw [hJ₀]; dsimp [whiskerLeftIso, whiskerRightIso]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ ((sh ≫ σ) ◁ J) ⊗≫ (sh ≫ σ ≫ σ ≫ sh) ◁ Tc.hom ⊗≫
          (sh ≫ σ) ◁ Br.inv ▷ TP ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ PS.hom ▷ s ⊗≫ TP ◁ j.hom ⊗≫
          ((𝟙 (𝟙 A) ⊗≫ ιh.inv ⊗≫ sh ◁ ισ.inv ▷ sh ⊗≫ 𝟙 (sh ≫ σ ≫ σ ≫ sh)) ▷ TP ≫
            (sh ≫ σ ≫ σ ≫ sh) ◁ Tc.hom) ⊗≫
          (sh ≫ σ) ◁ Br.inv ▷ TP ⊗≫ 𝟙 _ := by rw [hJ]; bicategory
    _ = 𝟙 _ ⊗≫ PS.hom ▷ s ⊗≫ (TP ◁ j.hom ≫ Tc.hom ▷ 𝟙 Q) ⊗≫
          (𝟙 σ ⊗≫ ιh.inv ▷ σ ⊗≫ sh ◁ ισ.inv ▷ (sh ≫ σ) ⊗≫ (sh ≫ σ) ◁ Br.inv ⊗≫
            𝟙 (sh ≫ σ ≫ sh ≫ σ ≫ sh)) ▷ TP ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (PS.hom ≫ Tc.hom ▷ s) ▷ s ⊗≫ (σ ≫ TP) ◁ j.hom ⊗≫
          σ ◁ ιh.inv ▷ TP ⊗≫ (σ ≫ sh) ◁ ισ.inv ▷ (sh ≫ TP) ⊗≫
          Br.inv ▷ (σ ≫ sh ≫ TP) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, hU]; bicategory
    _ = 𝟙 _ ⊗≫ (sh ≫ σ) ◁ pb.hom ▷ s ⊗≫ Br.hom ▷ (P' ≫ s) ⊗≫
          σ ◁ (𝟙 ((sh ≫ σ) ≫ P' ≫ s) ⊗≫ PS.hom ▷ s ⊗≫ TP ◁ j.hom ⊗≫ ιh.inv ▷ TP ⊗≫
            sh ◁ ισ.inv ▷ (sh ≫ TP) ⊗≫ 𝟙 ((sh ≫ σ) ≫ (σ ≫ sh) ≫ TP)) ⊗≫
          Br.inv ▷ (σ ≫ sh ≫ TP) ⊗≫ 𝟙 _ := by rw [← hK]; bicategory
    _ = 𝟙 _ ⊗≫ (sh ≫ σ) ◁ pb.hom ▷ s ⊗≫
          (Br.hom ▷ (P' ≫ s) ≫ (σ ≫ sh ≫ σ) ◁ J) ⊗≫
          Br.inv ▷ (σ ≫ sh ≫ TP) ⊗≫ 𝟙 _ := by rw [← hJ]; bicategory
    _ = 𝟙 _ ⊗≫ (sh ≫ σ) ◁ pb.hom ▷ s ⊗≫ (sh ≫ σ ≫ sh) ◁ J ⊗≫
          (Br.hom ≫ Br.inv) ▷ ((σ ≫ sh) ≫ TP) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- An exchange conjugates a braiding into the braid relation once it slides past it. -/
theorem conjugate_braid {pb : P' ≅ sh ≫ P'} {Tc : TP ≅ σ ≫ TP}
    (pS : σ ≫ sh ≫ TP ≅ P' ≫ s)
    (h : (pS.inv ≫ (α_ σ sh TP).inv) ⊗≫ (σ ≫ sh) ◁ Tc.hom ⊗≫ Br.inv ▷ TP ⊗≫
        𝟙 (sh ≫ (σ ≫ sh) ≫ TP) =
      𝟙 _ ⊗≫ pb.hom ▷ s ⊗≫ sh ◁ (pS.inv ≫ (α_ σ sh TP).inv)) :
    pS.hom ≫ pb.hom ▷ s ≫ (α_ sh P' s).hom ≫ sh ◁ pS.inv =
      (α_ σ sh TP).inv ≫ (σ ≫ sh) ◁ Tc.hom ≫ (α_ (σ ≫ sh) σ TP).inv ≫
        ((α_ σ sh σ).hom ≫ Br.inv) ▷ TP ≫ (α_ sh (σ ≫ sh) TP).hom ≫
          sh ◁ (α_ σ sh TP).hom := by
  calc
    _ = pS.hom ⊗≫ (𝟙 (P' ≫ s) ⊗≫ pb.hom ▷ s ⊗≫ sh ◁ (pS.inv ≫ (α_ σ sh TP).inv)) ⊗≫
          𝟙 (sh ≫ σ ≫ sh ≫ TP) := by bicategory
    _ = 𝟙 _ ⊗≫ (pS.hom ≫ pS.inv) ⊗≫ (σ ≫ sh) ◁ Tc.hom ⊗≫ Br.inv ▷ TP ⊗≫
          𝟙 (sh ≫ σ ≫ sh ≫ TP) := by rw [← h]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

end Braid

/-- A colour passing itself behind a slot, from the commutation of slide and braiding. -/
theorem passSelf_behind {A D Q : B} {sh σ : A ⟶ A} {s : D ⟶ D} {P' TP r R : A ⟶ D} {q : D ⟶ Q}
    (Br : sh ≫ σ ≫ sh ≅ σ ≫ sh ≫ σ) (N : r ≫ s ≅ sh ≫ r) (cmp : σ ≫ r ≅ R)
    (pS : σ ≫ sh ≫ TP ≅ P' ≫ s) (Tμ : r ≫ q ≅ TP ≫ q) (Te : r ≫ q ≅ R ≫ q)
    (pb : P' ≅ sh ≫ P') (Tc : TP ≅ σ ≫ TP)
    (hTe : Te.hom = Tμ.hom ⊗≫ Tc.hom ▷ q ⊗≫ σ ◁ Tμ.inv ⊗≫ cmp.hom ▷ q)
    (hK₀ : pS.hom ≫ pb.hom ▷ s ≫ (α_ sh P' s).hom ≫ sh ◁ pS.inv =
      (α_ σ sh TP).inv ≫ (σ ≫ sh) ◁ Tc.hom ≫ (α_ (σ ≫ sh) σ TP).inv ≫
        ((α_ σ sh σ).hom ≫ Br.inv) ▷ TP ≫ (α_ sh (σ ≫ sh) TP).hom ≫
          sh ◁ (α_ σ sh TP).hom) :
    let μ' : BicatSquare P' (s ≫ q) R (s ≫ q) :=
      BicatSquare.changeSides cmp (Iso.refl _)
        (BicatSquare.comp (pS : BicatSquare P' (sh ≫ TP) σ s)
          (BicatSquare.paste N Tμ : BicatSquare (sh ≫ TP) (s ≫ q) r q))
    (μ' ≪≫ whiskerRightIso pb _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ μ'.symm ≪≫
        (α_ _ _ _).symm).hom =
      (BicatSquare.changeSides cmp (Iso.refl _)
        (BicatSquare.comp
          (BicatSquare.changeEnds (α_ sh σ r ≪≫ whiskerLeftIso sh cmp)
            (α_ sh σ r ≪≫ whiskerLeftIso sh cmp)
            (BicatSquare.paste (Br.symm ≪≫ (α_ _ _ _).symm : BicatSquare (sh ≫ σ) (sh ≫ σ) σ sh)
              (Iso.symm N : BicatSquare r r sh s)))
          (BicatSquare.paste N Te : BicatSquare (sh ≫ R) (s ≫ q) r q))).hom := by
  have hK : pS.hom ⊗≫ pb.hom ▷ s ⊗≫ sh ◁ pS.inv =
      𝟙 _ ⊗≫ (σ ≫ sh) ◁ Tc.hom ⊗≫ Br.inv ▷ TP ⊗≫ 𝟙 (sh ≫ σ ≫ sh ≫ TP) := by
    simpa [bicategoricalComp] using hK₀
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.refl_hom, Iso.refl_inv, hTe]
  calc
    _ = 𝟙 _ ⊗≫ cmp.inv ▷ (s ≫ q) ⊗≫ σ ◁ N.hom ▷ q ⊗≫ (σ ≫ sh) ◁ Tμ.hom ⊗≫
          (pS.hom ⊗≫ pb.hom ▷ s ⊗≫ sh ◁ pS.inv) ▷ q ⊗≫ (sh ≫ σ ≫ sh) ◁ Tμ.inv ⊗≫
          (sh ≫ σ) ◁ N.inv ▷ q ⊗≫ sh ◁ cmp.hom ▷ (s ≫ q) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ cmp.inv ▷ (s ≫ q) ⊗≫ σ ◁ N.hom ▷ q ⊗≫ (σ ≫ sh) ◁ Tμ.hom ⊗≫
          (σ ≫ sh) ◁ Tc.hom ▷ q ⊗≫
          (Br.inv ▷ (TP ≫ q) ≫ (sh ≫ σ ≫ sh) ◁ Tμ.inv) ⊗≫
          (sh ≫ σ) ◁ N.inv ▷ q ⊗≫ sh ◁ cmp.hom ▷ (s ≫ q) ⊗≫ 𝟙 _ := by rw [hK]; bicategory
    _ = 𝟙 _ ⊗≫ cmp.inv ▷ (s ≫ q) ⊗≫ σ ◁ N.hom ▷ q ⊗≫ (σ ≫ sh) ◁ Tμ.hom ⊗≫
          (σ ≫ sh) ◁ Tc.hom ▷ q ⊗≫ (σ ≫ sh ≫ σ) ◁ Tμ.inv ⊗≫
          (σ ≫ sh) ◁ (cmp.hom ≫ cmp.inv) ▷ q ⊗≫ Br.inv ▷ (r ≫ q) ⊗≫
          (sh ≫ σ) ◁ N.inv ▷ q ⊗≫ sh ◁ cmp.hom ▷ (s ≫ q) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = _ := by bicategory

/-- A pseudofunctor keeps a passage put together from a merge and a braiding. -/
theorem mapPseudofunctor_passage {C : Type u} [Bicategory.{w, v} C] (F : B ⥤ᵖ C) {x y z : B}
    {P r : x ⟶ y} {g : y ⟶ z} {s : x ⟶ x} (μ : r ≫ g ≅ P ≫ g) (b : P ≅ s ≫ P) :
    (BicatSquare.mapPseudofunctor F (μ ≪≫ whiskerRightIso b g ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso s μ.symm ≪≫ (α_ _ _ _).symm : BicatSquare (s ≫ r) g r g)).hom =
      (BicatSquare.mapPseudofunctor F (μ : BicatSquare P g r g)).hom ⊗≫
        (F.map₂Iso b ≪≫ F.mapComp s P).hom ▷ F.map g ⊗≫
        F.map s ◁ (BicatSquare.mapPseudofunctor F (μ : BicatSquare P g r g)).inv ⊗≫
        (F.mapComp s r).inv ▷ F.map g := by
  simp only [BicatSquare.mapPseudofunctor, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom]
  simp [bicategoricalComp, map₂_associator_inv,
    F.map₂_associator, F.map₂_whisker_left, F.map₂_whisker_right]

end Abstract

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a X : M}

/-- The exchange of a factor with two, slid past the exchange of the two, as a square. -/
abbrev braidPast (a X : M) :
    BicatSquare (tensorHom (𝟙 a) (swapHead a a X)) (swapHead a a (tensorObj a X))
      (swapPair a a a X) (swapPair a a a X) :=
  α_ _ _ _ ≪≫ swapHeadBraid a a a X

/-- The exchange with a pair carries its braiding to the exchange within the pair. -/
theorem swapPairSquare_braiding :
    IsCompatible
      (BicatSquare.paste (swapPairSquare a a a X) (swapElbowSquare (braiding a a) a X))
      (BicatSquare.paste (braidPast a X) (swapPairSquare a a a X))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeSquare a a X).mate).symm
      (exchangeSquare a a (tensorObj a X)).mate.symm := by
  have hEL : swapElbowSquare (braiding a a) a X = (slideNat a a a X).symm := by
    ext
    simp [swapElbowSquare, slideNat]
  rw [hEL]
  have h := whiskered_pairBraid (blockExchange a a a X) (associator a a (tensorObj a X)).unit
    (slideNat a a a X) (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeSquare a a X).mate)
    (exchangeSquare a a (tensorObj a X)).mate (braidPast a X)
    (mate_exchangeSquare _ _ _) (by
      simp only [braidPast, Iso.trans_hom, swapHeadBraid_eq, blockSlide, Iso.symm_hom]
      dsimp [whiskerLeftIso, whiskerRightIso]
      bicategory)
  convert h using 2
  all_goals
    ext
    dsimp [swapPairSquare, whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp,
      BicategoricalCoherence.iso]
    bicategory

/-- The middle square of a slide is natural in its 1-morphism. -/
theorem swapElbowSquare_natural {x p r z : M} {f g : p ⟶ r} (η : f ≅ g) :
    IsCompatible (swapElbowSquare f x z) (swapElbowSquare g x z)
      (tensorIso (Iso.refl (𝟙 x)) (tensorIso η (Iso.refl (𝟙 z))))
      (tensorIso η (Iso.refl (𝟙 (tensorObj x z)))) := by
  have e : ∀ {p r : M} (f : p ⟶ r), swapElbowSquare f x z =
      (BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl f) (tensorId x z))
        (swapHeadNat (𝟙 x) f (𝟙 z))).symm := fun f => by ext; simp [swapElbowSquare]
  rw [e, e]
  refine (((swapHeadNat_natural (𝟙 (𝟙 x)) η.hom (𝟙 (𝟙 z))).changeSides ?_ ?_)).isCompatible_symm
  · simp
  · simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
    erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp [HomFunctor.tensorHom₂_id]

/-- The middle square of a slide at a composite is the pasting of the two squares. -/
theorem swapElbowSquare_comp {x p r t z : M} (f : p ⟶ r) (g : r ⟶ t) :
    IsCompatible
      (BicatSquare.paste (swapElbowSquare f x z) (swapElbowSquare g x z))
      (swapElbowSquare (f ≫ g) x z)
      (compTensorLeft x _ _ ≪≫ tensorIso (Iso.refl (𝟙 x)) (compTensorRight f g z))
      (compTensorRight f g (tensorObj x z)) := by
  have e : ∀ {p r : M} (f : p ⟶ r), swapElbowSquare f x z =
      (BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl f) (tensorId x z))
        (swapHeadNat (𝟙 x) f (𝟙 z))).symm := fun f => by ext; simp [swapElbowSquare]
  rw [e, e, e, ← BicatSquare.comp_symm]
  refine BicatSquare.IsNatural.isCompatible_symm ?_
  have h := swapHeadNat_natural (λ_ (𝟙 x)).hom (𝟙 (f ≫ g)) (λ_ (𝟙 z)).hom
  rw [swapHeadNat_comp] at h
  rw [BicatSquare.comp_changeSides_left, BicatSquare.comp_changeSides_right,
    BicatSquare.changeSides_changeSides]
  refine ((BicatSquare.isNatural_changeSides _ _ _).trans h).changeSides ?_ ?_
  · simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
      Category.assoc]
    simp
    erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
    simp
  · simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom,
      whiskerRightIso_hom, whiskerLeftIso_hom, Category.assoc]
    have hl : (tensorId x z).hom ▷ tensorHom (𝟙 x) (𝟙 z) ≫ 𝟙 _ ◁ (tensorId x z).hom ≫
        (λ_ (𝟙 (tensorObj x z))).hom =
        (tensorComp (𝟙 x) (𝟙 z) (𝟙 x) (𝟙 z)).hom ≫ tensorHom₂ (λ_ (𝟙 x)).hom (λ_ (𝟙 z)).hom ≫
          (tensorId x z).hom := by
      rw [show tensorHom₂ (λ_ (𝟙 x)).hom (λ_ (𝟙 z)).hom =
        SymmetricMonoidalBicategoryData.tensor.map₂
          (λ_ (Prod.mkHom (𝟙 x) (𝟙 z) : ((x, z) : M × M) ⟶ (x, z))).hom from rfl,
        SymmetricMonoidalBicategoryData.tensor.map₂_left_unitor]
      simp [tensorId, tensorComp]
    rw [whisker_exchange_assoc]
    erw [reassoc_of% (HomFunctor.tensorComp_natural (𝟙 f) (tensorId x z).hom (𝟙 g)
      (tensorId x z).hom)]
    erw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp,
      ← HomFunctor.tensorHom₂_comp]
    simp
    exact congrArg _ (by simpa [unitors_equal] using hl)

variable (m : tensorObj a a ⟶ a) (β : m ≅ braiding a a ≫ m)

/-- The braiding of the pants at the head through the square of the exchange. -/
theorem pantsBraid_eq (c : M) :
    pantsBraid m β c =
      whiskerLeftIso (associator a a c).inv
          (tensorIso β (Iso.refl _) ≪≫ (compTensorRight (braiding a a) m c).symm) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (exchangeSquare a a c).mate.symm (tensorHom m (𝟙 c)) ≪≫
        α_ _ _ _ := by
  ext
  simp only [pantsBraid, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]
  rw [mate_exchangeSquare (associator a a c) (associator a a c) (tensorHom (braiding a a) (𝟙 c))]
  generalize tensorIso β (Iso.refl (𝟙 c)) = T
  generalize compTensorRight (braiding a a) m c = C
  dsimp [whiskerLeftIso, whiskerRightIso, bicategoricalIsoComp, BicategoricalCoherence.iso]
  bicategory

/-- The slide of a factor past the pants commutes with the exchange absorbed by them. -/
theorem pantsSlide_braid :
    IsCompatible (pantsSlide m X) (BicatSquare.paste (braidPast a X) (pantsSlide m X))
      (tensorIso (Iso.refl (𝟙 a)) (pantsBraid m β X) ≪≫ (compTensorLeft a _ _).symm)
      (pantsBraid m β (tensorObj a X)) := by
  let PS := swapPairSquare a a a X
  have h₁ := (swapElbowSquare_natural β (x := a) (z := X)).pasteLeft PS
  have h₂ := (swapElbowSquare_comp (x := a) (z := X) (braiding a a) m).symm.pasteLeft PS
  have h₃ := (isCompatible_paste_assoc PS (swapElbowSquare (braiding a a) a X)
    (swapElbowSquare m a X)).symm
  have h₄ := (swapPairSquare_braiding (a := a) (X := X)).pasteRight (swapElbowSquare m a X)
  have h₅ := isCompatible_paste_assoc (braidPast a X) PS (swapElbowSquare m a X)
  have hc := (BicatSquare.isCompatible_changeEnds (compTensorLeft a _ _) (Iso.refl _)
    (BicatSquare.paste PS (swapElbowSquare m a X)))
  have h := hc.symm.trans (h₁.trans (h₂.trans (h₃.trans (h₄.trans
    (h₅.trans (hc.pasteLeft (braidPast a X)))))))
  convert h using 1
  any_goals rfl
  · rw [show BicatSquare.tensor (BicatSquare.id (𝟙 a)) (exchangeSquare a a X).mate =
      compTensorLeft a _ _ ≪≫ tensorIso (Iso.refl (𝟙 a)) (exchangeSquare a a X).mate ≪≫
        (compTensorLeft a _ _).symm from Iso.ext (tensor_id_hom _), pantsBraid_eq]
    simp only [SymmetricMonoidalHomomorphism.compTensorLeft_eq]
    exact map₂_assembled (SymmetricMonoidalHomomorphism.leftTensoring a)
      (tensorIso β (Iso.refl (𝟙 X))) (compTensorRight (braiding a a) m X)
      (exchangeSquare a a X).mate
  · rw [pantsBraid_eq]
    ext
    simp

/-- The exchange which moves the pants to the second place commutes with their braidings. -/
theorem pantsSwap_braid :
    (pantsSwap m X).hom ≫ (pantsBraid m β (tensorObj a X)).hom ▷ swapHead a a X ≫
        (α_ _ _ _).hom ≫ swapHead a a (tensorObj a X) ◁ (pantsSwap m X).inv =
      (α_ _ _ _).inv ≫
        (tensorHom (𝟙 a) (swapHead a a X) ≫ swapHead a a (tensorObj a X)) ◁
          (tensorIso (Iso.refl (𝟙 a)) (pantsBraid m β X) ≪≫ (compTensorLeft a _ _).symm).hom ≫
        (α_ _ _ _).inv ≫ ((α_ _ _ _).hom ≫ (swapHeadBraid a a a X).inv) ▷ _ ≫ (α_ _ _ _).hom ≫
          _ ◁ (α_ _ _ _).hom := by
  have h := whiskered_slideInverse (A := tensorObj a (tensorObj a (tensorObj a X)))
    (swapHeadInvolution a a (tensorObj a X)) (cancelTensorLeft a (swapHeadInvolution a a X))
    (swapHeadBraid a a a X) (swapHeadInvolution a a X) (pantsSlide m X)
    (pantsBraid m β (tensorObj a X))
    (tensorIso (Iso.refl (𝟙 a)) (pantsBraid m β X) ≪≫ (compTensorLeft a _ _).symm)
    ((pantsSwap m X).inv ≫ (α_ _ _ _).inv)
    (by
      dsimp only [pantsSwap, BicatSquare.invertSides, Iso.trans_inv, Iso.symm_inv]
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id,
        WeakInverse.whiskerLeft_whiskerLeftPreimage]
      refine congrArg Iso.hom ?_
      refine congrArg₂ _ rfl ?_
      ext
      simp [swapPairInverse, cancelTensorLeft])
    (by simpa [BicatSquare.IsCompatible, bicategoricalComp] using pantsSlide_braid (X := X) m β)
    (unit_braid _ _ _
      (braid_mate _ _ _ (by
        simpa [bicategoricalComp] using swapHeadBraid_swap_fst (a := a) (b := a) (c := a) (d := X)))
      (braid_mate_snd _ _ _ (by
        simpa [bicategoricalComp] using
          swapHeadBraid_swap_snd (a := a) (b := a) (c := a) (d := X))))
  exact conjugate_braid _ (pantsSwap m X) h

variable (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)

/-- A colour behind a slot passes itself by the shift of its passage by itself. -/
theorem passSelf_succ (q : ℕ) (c : Fin q) :
    passSelf m α β (q + 1) c.succ =
      (swapCarries (act m q c)).comp (passSelf m α β q c).shift := by
  ext
  refine passSelf_behind (swapHeadBraid a a a (slots a q))
    (swapHeadNat (𝟙 a) (𝟙 a) (act m q c)) (compTensorLeft a _ _) (pantsSwap m (slots a q))
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (merge m α q c))
    (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (passSelf m α β q c))
    (pantsBraid m β (slots a (q + 1)))
    (tensorIso (Iso.refl (𝟙 a)) (pantsBraid m β (slots a q)) ≪≫ (compTensorLeft a _ _).symm)
    ?_ (pantsSwap_braid m β)
  rw [tensor_id_eq_leftTensoring, tensor_id_eq_leftTensoring,
    SymmetricMonoidalHomomorphism.compTensorLeft_eq,
    SymmetricMonoidalHomomorphism.compTensorLeft_eq]
  exact mapPseudofunctor_passage (SymmetricMonoidalHomomorphism.leftTensoring a)
    (merge m α q c) (pantsBraid m β (slots a q))

/-- Two colours behind a slot, possibly equal, pass by the shift of their passage. -/
theorem pass_succ_succ (q : ℕ) (c d : Fin q) :
    pass m α β (q + 1) c.succ d.succ =
      (swapCarries (act m q c)).comp (pass m α β q c d).shift := by
  by_cases h : c = d
  · subst h
    simp only [pass, ↓reduceDIte]
    exact passSelf_succ m β α q c
  · simp only [pass, h, Fin.succ_inj, ↓reduceDIte]
    exact passDistinct_succ_succ m c d h

end BordismPresentation.Push.Forest
