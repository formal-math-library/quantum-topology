/-
The hexagon of pants at the head.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Respects
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Slots
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidTransport

/-!
# The hexagon at the head

The hexagon of a braiding at the head says that braiding a factor past a product of two is braiding
it past each.  For the reverse braiding it says that passing a colour by itself is the exchange
back followed by the associativity, up to the reverse braiding of the two newest slots.

## Main definitions

* `Push.Forest.headPass`: a colour passing itself at the head.
* `Push.Forest.HeadHexagon`: the hexagon at the head.

## Main results

* `Push.Forest.respects_headPass`: the reverse braiding respects the passage.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

section Abstract

variable {B : Type u} [Bicategory.{w, v} B] {T W Z : B} {σ' s : T ⟶ T} {A P' : T ⟶ W}
  {σ : W ⟶ W} {P : W ⟶ Z} (ι : σ' ≫ σ' ≅ 𝟙 T) (pA : A ≫ P ≅ P' ≫ P) (b : P' ≅ σ' ≫ P')
  (g : P ≅ σ ≫ P) (g' : P' ≅ σ' ≫ P') (tA : A ≅ s ≫ A) (S : (σ' ≫ s) ≫ P' ≅ A ≫ σ)

/-- The hexagon of a braiding read for its reverse. -/
theorem hexagon_reverse
    (hι : σ' ◁ ι.inv = 𝟙 _ ⊗≫ ι.inv ▷ σ' ⊗≫ 𝟙 _)
    (hg : g'.hom = 𝟙 P' ⊗≫ ι.inv ▷ P' ⊗≫ σ' ◁ b.inv ⊗≫ 𝟙 (σ' ≫ P'))
    (hx : 𝟙 (A ≫ P) ⊗≫ A ◁ g.hom ⊗≫ S.inv ▷ P ⊗≫ (σ' ≫ s) ◁ pA.inv ⊗≫ 𝟙 (σ' ≫ s ≫ A ≫ P) =
      𝟙 (A ≫ P) ⊗≫ pA.hom ⊗≫ g'.hom ▷ P ⊗≫ σ' ◁ pA.inv ⊗≫ σ' ◁ tA.hom ▷ P ⊗≫
        𝟙 (σ' ≫ s ≫ A ≫ P)) :
    𝟙 (A ≫ P) ⊗≫ tA.hom ▷ P ⊗≫ s ◁ pA.hom ⊗≫ ι.inv ▷ (s ≫ P' ≫ P) ⊗≫ σ' ◁ S.hom ▷ P ⊗≫
        𝟙 (σ' ≫ A ≫ σ ≫ P) =
      𝟙 (A ≫ P) ⊗≫ pA.hom ⊗≫ b.hom ▷ P ⊗≫ σ' ◁ pA.inv ⊗≫ σ' ◁ A ◁ g.hom ⊗≫
        𝟙 (σ' ≫ A ≫ σ ≫ P) := by
  symm
  calc
    _ = 𝟙 (A ≫ P) ⊗≫ pA.hom ⊗≫ b.hom ▷ P ⊗≫ σ' ◁ pA.inv ⊗≫
          σ' ◁ (𝟙 (A ≫ P) ⊗≫ A ◁ g.hom ⊗≫ S.inv ▷ P ⊗≫ (σ' ≫ s) ◁ pA.inv ⊗≫
            𝟙 (σ' ≫ s ≫ A ≫ P)) ⊗≫
          σ' ◁ (σ' ≫ s) ◁ pA.hom ⊗≫ σ' ◁ S.hom ▷ P ⊗≫ 𝟙 (σ' ≫ A ≫ σ ≫ P) := by
      symm
      calc
        _ = 𝟙 (A ≫ P) ⊗≫ pA.hom ⊗≫ b.hom ▷ P ⊗≫ σ' ◁ pA.inv ⊗≫ σ' ◁ A ◁ g.hom ⊗≫
              σ' ◁ S.inv ▷ P ⊗≫ σ' ◁ (σ' ≫ s) ◁ (pA.inv ≫ pA.hom) ⊗≫ σ' ◁ S.hom ▷ P ⊗≫
              𝟙 (σ' ≫ A ≫ σ ≫ P) := by bicategory
        _ = 𝟙 (A ≫ P) ⊗≫ pA.hom ⊗≫ b.hom ▷ P ⊗≫ σ' ◁ pA.inv ⊗≫ σ' ◁ A ◁ g.hom ⊗≫
              σ' ◁ (S.inv ≫ S.hom) ▷ P ⊗≫ 𝟙 (σ' ≫ A ≫ σ ≫ P) := by
          rw [Iso.inv_hom_id pA]; bicategory
        _ = _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 (A ≫ P) ⊗≫ pA.hom ⊗≫ b.hom ▷ P ⊗≫ σ' ◁ (pA.inv ≫ pA.hom) ⊗≫
          σ' ◁ g'.hom ▷ P ⊗≫ σ' ◁ σ' ◁ pA.inv ⊗≫ σ' ◁ σ' ◁ tA.hom ▷ P ⊗≫
          σ' ◁ (σ' ≫ s) ◁ pA.hom ⊗≫ σ' ◁ S.hom ▷ P ⊗≫ 𝟙 (σ' ≫ A ≫ σ ≫ P) := by
      rw [hx]; bicategory
    _ = 𝟙 (A ≫ P) ⊗≫ pA.hom ⊗≫ b.hom ▷ P ⊗≫ (σ' ◁ ι.inv) ▷ (P' ≫ P) ⊗≫
          σ' ◁ σ' ◁ b.inv ▷ P ⊗≫ σ' ◁ σ' ◁ pA.inv ⊗≫ σ' ◁ σ' ◁ tA.hom ▷ P ⊗≫
          σ' ◁ (σ' ≫ s) ◁ pA.hom ⊗≫ σ' ◁ S.hom ▷ P ⊗≫ 𝟙 (σ' ≫ A ≫ σ ≫ P) := by
      rw [Iso.inv_hom_id, hg]; bicategory
    _ = 𝟙 (A ≫ P) ⊗≫ pA.hom ⊗≫
          (𝟙 T ◁ b.hom ≫ ι.inv ▷ (σ' ≫ P')) ▷ P ⊗≫
          σ' ◁ σ' ◁ b.inv ▷ P ⊗≫ σ' ◁ σ' ◁ pA.inv ⊗≫ σ' ◁ σ' ◁ tA.hom ▷ P ⊗≫
          σ' ◁ (σ' ≫ s) ◁ pA.hom ⊗≫ σ' ◁ S.hom ▷ P ⊗≫ 𝟙 (σ' ≫ A ≫ σ ≫ P) := by
      rw [hι]; bicategory
    _ = 𝟙 (A ≫ P) ⊗≫ pA.hom ⊗≫ ι.inv ▷ (P' ≫ P) ⊗≫
          (σ' ≫ σ') ◁ (b.hom ≫ b.inv) ▷ P ⊗≫ σ' ◁ σ' ◁ pA.inv ⊗≫ σ' ◁ σ' ◁ tA.hom ▷ P ⊗≫
          σ' ◁ (σ' ≫ s) ◁ pA.hom ⊗≫ σ' ◁ S.hom ▷ P ⊗≫ 𝟙 (σ' ≫ A ≫ σ ≫ P) := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 (A ≫ P) ⊗≫ (𝟙 T ◁ pA.hom ≫ ι.inv ▷ (P' ≫ P)) ⊗≫
          σ' ◁ σ' ◁ pA.inv ⊗≫ σ' ◁ σ' ◁ tA.hom ▷ P ⊗≫
          σ' ◁ (σ' ≫ s) ◁ pA.hom ⊗≫ σ' ◁ S.hom ▷ P ⊗≫ 𝟙 (σ' ≫ A ≫ σ ≫ P) := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 (A ≫ P) ⊗≫ ι.inv ▷ (A ≫ P) ⊗≫ (σ' ≫ σ') ◁ (pA.hom ≫ pA.inv) ⊗≫
          σ' ◁ σ' ◁ (tA.hom ▷ P ⊗≫ s ◁ pA.hom) ⊗≫ σ' ◁ S.hom ▷ P ⊗≫
          𝟙 (σ' ≫ A ≫ σ ≫ P) := by
      rw [whisker_exchange]; bicategory
    _ = 𝟙 (A ≫ P) ⊗≫ (ι.inv ▷ (A ≫ P) ≫ (σ' ≫ σ') ◁ (tA.hom ▷ P ⊗≫ s ◁ pA.hom)) ⊗≫
          σ' ◁ S.hom ▷ P ⊗≫ 𝟙 (σ' ≫ A ≫ σ ≫ P) := by
      rw [Iso.hom_inv_id]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- An exchange undone on either side. -/
theorem whiskerLeft_inv_of_isZigzag {σ : T ⟶ T} {I : σ ≫ σ ≅ 𝟙 T} (z : IsZigzag I I) :
    σ ◁ I.inv = 𝟙 _ ⊗≫ I.inv ▷ σ ⊗≫ 𝟙 _ := by
  simp only [IsZigzag] at z
  rw [← cancel_mono (σ ◁ I.hom), ← cancel_mono (ρ_ _).hom]
  calc
    _ = (ρ_ σ).hom := by simp
    _ = 𝟙 _ ⊗≫ (I.inv ≫ I.hom) ▷ σ ⊗≫ 𝟙 _ := by rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ I.inv ▷ σ ⊗≫ ((α_ _ _ _).inv ≫ (α_ _ _ _).hom ≫ 𝟙 _ ≫ (α_ _ _ _).inv ≫
          (I.hom ▷ σ ≫ (λ_ _).hom)) := by bicategory
    _ = _ := by rw [z]; bicategory

variable {A₁ : T ⟶ W} (E : A ≅ A₁) (C : s ≫ A ≅ A₁)

/-- A braiding whose reverse satisfies the hexagon respects the passage by it. -/
theorem isNatural_reverse (z : IsZigzag ι ι)
    (hg : g' = (λ_ P').symm ≪≫ whiskerRightIso ι.symm _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ b.symm)
    (hx : A ◁ g.hom ≫ (α_ _ _ _).inv ≫ S.inv ▷ P ≫ (α_ _ _ _).hom ≫
        (σ' ≫ s) ◁ pA.inv ≫ (α_ _ _ _).hom =
      (pA ≪≫ whiskerRightIso g' P ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ pA.symm ≪≫
          (α_ _ _ _).symm).hom ≫ (α_ _ _ _).hom ≫
        σ' ◁ ((E ≪≫ C.symm).hom ▷ P ≫ (α_ _ _ _).hom)) :
    IsNatural (u := σ' ≫ A) (v := P)
      (pA ≪≫ whiskerRightIso b P ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ pA.symm ≪≫
        (α_ _ _ _).symm)
      (changeSides C (Iso.refl _)
        (BicatSquare.comp (u := σ' ≫ A) (v := P') (w := P) (f := s) (g := σ)
          ((λ_ _).symm ≪≫ whiskerRightIso ι.symm _ ≪≫ α_ _ _ _ ≪≫
            whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ S) ≪≫ (α_ _ _ _).symm) pA))
      E.hom g.hom := by
  have k := hexagon_reverse ι pA b g g' (E ≪≫ C.symm) S (whiskerLeft_inv_of_isZigzag z)
    (by rw [hg]; simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      whiskerLeftIso_hom]; bicategory) (by
      calc
        _ = 𝟙 (A ≫ P) ⊗≫ (A ◁ g.hom ≫ (α_ _ _ _).inv ≫ S.inv ▷ P ≫ (α_ _ _ _).hom ≫
            (σ' ≫ s) ◁ pA.inv ≫ (α_ _ _ _).hom) ⊗≫ 𝟙 (σ' ≫ s ≫ A ≫ P) := by bicategory
        _ = _ := by rw [hx]; simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
          whiskerLeftIso_hom]; bicategory)
  simp only [IsNatural, changeSides, BicatSquare.comp, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Iso.refl_hom, Bicategory.whiskerLeft_id,
    Category.comp_id] at k ⊢
  rw [← cancel_mono (α_ _ _ _).hom]
  calc
    _ = 𝟙 (A ≫ P) ⊗≫ (E ≪≫ C.symm).hom ▷ P ⊗≫ s ◁ pA.hom ⊗≫ ι.inv ▷ (s ≫ P' ≫ P) ⊗≫
          σ' ◁ S.hom ▷ P ⊗≫ 𝟙 (σ' ≫ A ≫ σ ≫ P) := by
      simp only [Iso.trans_hom, Iso.symm_hom]; bicategory
    _ = _ := k.trans (by bicategory)

end Abstract

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a}
  (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)

/-- A colour passes itself at the head by the braiding `β`. -/
abbrev headPass (β : m ≅ braiding a a ≫ m) (Y : M) :
    Carries (shift (pantsHead m Y)) (pantsHead m Y) (pantsHead m Y) :=
  pantsAssoc α Y ≪≫ whiskerRightIso (pantsBraid m β (tensorObj a Y)) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (pantsAssoc α Y).symm ≪≫ (α_ _ _ _).symm

/-- A braiding of the last two factors behind the first. -/
abbrev pantsBraidBehind (γ : m ≅ braiding a a ≫ m) (Y : M) :
    tensorHom (𝟙 a) (pantsHead m Y) ≅
      tensorHom (𝟙 a) (swapHead a a Y) ≫ tensorHom (𝟙 a) (pantsHead m Y) :=
  tensorIso (Iso.refl (𝟙 a)) (pantsBraid m γ Y) ≪≫ (compTensorLeft a _ _).symm

/-- The hexagon at the head: braiding past a product is braiding past each factor. -/
def HeadHexagon (γ : m ≅ braiding a a ≫ m) (Y : M) : Prop :=
  tensorHom (𝟙 a) (pantsHead m Y) ◁ (pantsBraid m γ Y).hom ≫ (α_ _ _ _).inv ≫
      (pantsSlide m Y).inv ▷ pantsHead m Y ≫ (α_ _ _ _).hom ≫
        swapPair a a a Y ◁ (pantsAssoc α Y).inv ≫ (α_ _ _ _).hom =
    (headPass α γ Y).hom ≫ (α_ _ _ _).hom ≫
      swapHead a a (tensorObj a Y) ◁
        ((pantsBraidBehind γ Y).hom ▷ pantsHead m Y ≫ (α_ _ _ _).hom)

variable {α} {β γ : m ≅ braiding a a ≫ m} {Y : M}

/-- With the hexagon of the reverse braiding, that braiding of the two newest slots respects the
passage of a colour by itself and the exchange back followed by the associativity. -/
theorem respects_headPass (hx : HeadHexagon α γ Y)
    (hγ : pantsBraid m γ (tensorObj a Y) = (λ_ _).symm ≪≫
      whiskerRightIso (swapHeadInvolution a a (tensorObj a Y)).symm _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (pantsBraid m β (tensorObj a Y)).symm) :
    Respects (pantsBraid m γ Y) (headPass α β Y)
      ((pantsSwapBack m Y).comp (pantsAssoc α Y)) :=
  isNatural_reverse (swapHeadInvolution a a (tensorObj a Y)) (pantsAssoc α Y)
    (pantsBraid m β (tensorObj a Y)) (pantsBraid m γ Y) (pantsBraid m γ (tensorObj a Y))
    (pantsSlide m Y) (tensorIso (Iso.refl (𝟙 a)) (pantsBraid m γ Y)) (compTensorLeft a _ _)
    (isZigzag_swapHeadInvolution a a _) hγ hx

end BordismPresentation.Push.Forest
