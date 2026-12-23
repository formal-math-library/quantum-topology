/-
The exchange which moves pants to the second place and the one which moves them back.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Respects
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Heads
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.BraidTransport
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Flip
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Square.InvertsPaste

/-!
# Moving the pants back and forth

The exchange carries the pants at the head to the shifted pants and these back.  Both cells come
from the slide of a factor past the pants, so each followed by the other respects the cancellation
of two exchanges.

## Main results

* `Push.Forest.respects_pantsSwapBack_pantsSwap`, `Push.Forest.respects_pantsSwap_pantsSwapBack`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

section Abstract

variable {B : Type u} [Bicategory.{w, v} B] {A D : B} {σ τ : A ⟶ A} {s : D ⟶ D} {P P' : A ⟶ D}

/-- A slide and the square inverting it carry back and forth to the cancellation. -/
theorem slide_back_forth (I : σ ≫ σ ≅ 𝟙 A) (J : τ ≫ τ ≅ 𝟙 A) (K : s ≫ s ≅ 𝟙 D)
    (z : IsZigzag I I) (SL : (σ ≫ τ) ≫ P' ≅ P ≫ s) (T : P' ≫ s ≅ (τ ≫ σ) ≫ P)
    (h : SL.inv ▷ s ⊗≫ (σ ≫ τ) ◁ T.hom ⊗≫ σ ◁ J.hom ▷ σ ▷ P ⊗≫ I.hom ▷ P ⊗≫ 𝟙 P =
      𝟙 ((P ≫ s) ≫ s) ⊗≫ P ◁ K.hom ⊗≫ 𝟙 P) :
    𝟙 ((τ ≫ τ) ≫ σ ≫ P) ⊗≫ τ ◁ T.inv ⊗≫
        I.inv ▷ (τ ≫ P' ≫ s) ⊗≫ σ ◁ SL.hom ▷ s ⊗≫ 𝟙 ((σ ≫ P) ≫ s ≫ s) =
      J.hom ▷ (σ ≫ P) ⊗≫ (σ ≫ P) ◁ K.inv := by
  have hσ : I.inv ▷ σ ⊗≫ σ ◁ I.hom = 𝟙 (𝟙 A ≫ σ) ⊗≫ 𝟙 (σ ≫ 𝟙 A) := by
    simp only [IsZigzag] at z
    calc
      _ = I.inv ▷ σ ⊗≫ ((α_ σ σ σ).hom ≫ σ ◁ I.hom ≫ (ρ_ σ).hom) ⊗≫ 𝟙 _ := by bicategory
      _ = (I.inv ≫ I.hom) ▷ σ ⊗≫ 𝟙 _ := by rw [← z]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory
  have e : SL.hom ▷ s =
      𝟙 (((σ ≫ τ) ≫ P') ≫ s) ⊗≫ (σ ≫ τ) ◁ T.hom ⊗≫ σ ◁ J.hom ▷ σ ▷ P ⊗≫ I.hom ▷ P ⊗≫
        P ◁ K.inv ⊗≫ 𝟙 ((P ≫ s) ≫ s) := by
    calc
      _ = SL.hom ▷ s ⊗≫ P ◁ (K.hom ≫ K.inv) ⊗≫ 𝟙 _ := by rw [Iso.hom_inv_id]; bicategory
      _ = SL.hom ▷ s ⊗≫ (𝟙 ((P ≫ s) ≫ s) ⊗≫ P ◁ K.hom ⊗≫ 𝟙 P) ⊗≫ P ◁ K.inv ⊗≫ 𝟙 _ := by
        bicategory
      _ = (SL.hom ≫ SL.inv) ▷ s ⊗≫ (σ ≫ τ) ◁ T.hom ⊗≫ σ ◁ J.hom ▷ σ ▷ P ⊗≫ I.hom ▷ P ⊗≫
            P ◁ K.inv ⊗≫ 𝟙 _ := by rw [← h]; bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  calc
    _ = 𝟙 _ ⊗≫ τ ◁ T.inv ⊗≫ I.inv ▷ (τ ≫ P' ≫ s) ⊗≫ σ ◁
          (𝟙 (((σ ≫ τ) ≫ P') ≫ s) ⊗≫ (σ ≫ τ) ◁ T.hom ⊗≫ σ ◁ J.hom ▷ σ ▷ P ⊗≫ I.hom ▷ P ⊗≫
            P ◁ K.inv ⊗≫ 𝟙 ((P ≫ s) ≫ s)) ⊗≫ 𝟙 _ := by rw [← e]
    _ = 𝟙 _ ⊗≫ τ ◁ T.inv ⊗≫ (I.inv ▷ (τ ≫ P' ≫ s) ≫ (σ ≫ σ) ◁ τ ◁ T.hom) ⊗≫
          (σ ≫ σ) ◁ J.hom ▷ σ ▷ P ⊗≫ σ ◁ I.hom ▷ P ⊗≫ (σ ≫ P) ◁ K.inv ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ τ ◁ (T.inv ≫ T.hom) ⊗≫
          (I.inv ▷ ((τ ≫ τ) ≫ σ ≫ P) ≫ (σ ≫ σ) ◁ J.hom ▷ (σ ≫ P)) ⊗≫
          σ ◁ I.hom ▷ P ⊗≫ (σ ≫ P) ◁ K.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ J.hom ▷ (σ ≫ P) ⊗≫ (I.inv ▷ σ ⊗≫ σ ◁ I.hom) ▷ P ⊗≫
          (σ ≫ P) ◁ K.inv ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id, ← whisker_exchange]; bicategory
    _ = _ := by rw [hσ]; bicategory

end Abstract

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (m : tensorObj a a ⟶ a)

/-- Moving the pants back and moving them again cancels as two exchanges do. -/
theorem respects_pantsSwapBack_pantsSwap (c : M) :
    Respects (swapHeadInvolution a a c) ((pantsSwapBack m c).comp (pantsSwap m c))
      (Carries.id (Forest.shift (pantsHead m c))) := by
  let T : pantsHead m (tensorObj a c) ≫ swapHead a a c ≅
      (tensorHom (𝟙 a) (swapHead a a c) ≫ swapHead a a (tensorObj a c)) ≫
        tensorHom (𝟙 a) (pantsHead m c) :=
    (BicatSquare.invertSides
      (Iso.symm (pantsSlide m c) :
        BicatSquare (swapPair a a a c) (swapHead a a c) (tensorHom (𝟙 a) (pantsHead m c))
          (pantsHead m (tensorObj a c)))
      (swapPairInverse c) ⟨(swapHeadInvolution a a c).symm, swapHeadInvolution a a c⟩)
  have hs := slide_back_forth (swapHeadInvolution a a (tensorObj a c))
    (cancelTensorLeft a (swapHeadInvolution a a c)) (swapHeadInvolution a a c)
    (isZigzag_swapHeadInvolution a a _) (pantsSlide m c) T ?_
  · simp only [Respects, BicatSquare.IsNatural, pantsSwap, pantsSwapBack, Carries.comp,
      Carries.id, cancelTensorLeft] at hs ⊢
    generalize compTensorLeft a (swapHead a a c) (swapHead a a c) = C at hs ⊢
    simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, Iso.refl_hom, Iso.symm_inv] at hs ⊢
    calc
      _ = 𝟙 _ ⊗≫ (C.inv ≫ C.hom) ▷ shift (pantsHead m c) ⊗≫
          (tensorIso (Iso.refl (𝟙 a)) (swapHeadInvolution a a c)).hom ▷
            shift (pantsHead m c) ⊗≫
          (tensorId a (tensorObj a (tensorObj a c))).hom ▷ shift (pantsHead m c) ⊗≫
          shift (pantsHead m c) ◁ ((swapHeadInvolution a a c).inv ≫
            (swapHeadInvolution a a c).hom) ⊗≫ 𝟙 _ := by
        rw [Iso.inv_hom_id, Iso.inv_hom_id]
        bicategory
      _ = 𝟙 _ ⊗≫ C.inv ▷ shift (pantsHead m c) ⊗≫
          ((C.hom ≫ (tensorIso (Iso.refl (𝟙 a)) (swapHeadInvolution a a c)).hom ≫
            (tensorId a (tensorObj a (tensorObj a c))).hom) ▷
              (swapHead a a (tensorObj a c) ≫ tensorHom (𝟙 a) (pantsHead m c)) ⊗≫
            (swapHead a a (tensorObj a c) ≫ tensorHom (𝟙 a) (pantsHead m c)) ◁
              (swapHeadInvolution a a c).inv) ⊗≫
          shift (pantsHead m c) ◁ (swapHeadInvolution a a c).hom := by bicategory
      _ = _ := by
        refine Eq.trans ?_ ((congrArg (fun t => 𝟙 (tensorHom (𝟙 a)
            (swapHead a a c ≫ swapHead a a c) ≫ shift (pantsHead m c)) ⊗≫
          C.inv ▷ shift (pantsHead m c) ⊗≫ t ⊗≫
            shift (pantsHead m c) ◁ (swapHeadInvolution a a c).hom) hs.symm).trans ?_)
        · bicategory
        · dsimp only [T]
          bicategory
  · have k := BicatSquare.isCompatible_paste_invertSides
      (Iso.symm (pantsSlide m c) :
        BicatSquare (swapPair a a a c) (swapHead a a c) (tensorHom (𝟙 a) (pantsHead m c))
          (pantsHead m (tensorObj a c)))
      (swapPairInverse c) ⟨(swapHeadInvolution a a c).symm, swapHeadInvolution a a c⟩
    have hu : (swapPairInverse (a := a) c).unit.symm.hom =
        𝟙 _ ⊗≫ swapHead a a (tensorObj a c) ◁
            (cancelTensorLeft a (swapHeadInvolution a a c)).hom ▷ swapHead a a (tensorObj a c) ⊗≫
          (swapHeadInvolution a a (tensorObj a c)).hom ⊗≫ 𝟙 _ := by
      simp only [swapPairInverse, WeakInverse.comp, cancelTensorLeft,
        Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_inv,
        whiskerRightIso_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv, Iso.prod_hom,
        Iso.prod_inv, Iso.refl_hom, Iso.refl_inv]
      bicategory
    simp only [IsCompatible] at k
    rw [hu] at k
    generalize cancelTensorLeft a (swapHeadInvolution a a c) = J at k ⊢
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
      whiskerRightIso_hom] at k
    calc
      _ = 𝟙 _ ⊗≫ (tensorHom (𝟙 a) (pantsHead m c) ◁ (swapHeadInvolution a a c).hom ≫
            (ρ_ (tensorHom (𝟙 a) (pantsHead m c))).hom ≫
              (λ_ (tensorHom (𝟙 a) (pantsHead m c))).inv) ⊗≫ 𝟙 _ := by
        rw [k]
        dsimp only [T]
        bicategory
      _ = _ := by bicategory

/-- Moving the pants and moving them back cancels as two exchanges do. -/
theorem respects_pantsSwap_pantsSwapBack (c : M) :
    Respects (swapHeadInvolution a a c) ((pantsSwap m c).comp (pantsSwapBack m c))
      (Carries.id (pantsHead m (tensorObj a c))) := by
  have h := respects_pantsSwapBack_pantsSwap m c
  simp only [Respects, Carries.comp, Carries.id] at h ⊢
  have k : BicatSquare.IsNatural
      (BicatSquare.comp (pantsSwapBack m c) (pantsSwap m c))
      (BicatSquare.idSides (Forest.shift (pantsHead m c)))
      (cancelTensorLeft a (swapHeadInvolution a a c)).hom (swapHeadInvolution a a c).hom := by
    convert ((BicatSquare.isNatural_changeSides _ _ _).trans h).trans
      (BicatSquare.isNatural_changeSides _ _ _).inv_cells using 1
    · simp [cancelTensorLeft]
    · simp
  have z : IsZigzag (cancelTensorLeft a (swapHeadInvolution a a c))
      (cancelTensorLeft a (swapHeadInvolution a a c)) := by
    rw [cancelTensorLeft_eq]
    exact (isZigzag_swapHeadInvolution a a c).map _
  have r := ((BicatSquare.Inverts.of_isNatural k).reverse _ z
    (isZigzag_swapHeadInvolution a a c)).isNatural
  refine r.changeSides ?_ ?_
  · simp
  · simp

variable {X Y : M} {p : tensorObj a X ⟶ X} {p' : tensorObj a Y ⟶ Y} {F : X ⟶ Y} {F' : Y ⟶ X}

/-- An identity behind a factor respects. -/
theorem respects_shift_id (p : tensorObj a X ⟶ X) :
    Respects (tensorId a X) (Carries.id p).shift (Carries.id (Forest.shift p)) := by
  have hT : BicatSquare.tensor (BicatSquare.id (𝟙 a)) (Carries.id p) =
      BicatSquare.changeSides (tensorIso (Iso.refl (𝟙 a)) (tensorId a X) ≪≫ tensorId a _).symm
        (tensorId a X).symm (BicatSquare.idSides (tensorHom (𝟙 a) p)) := by
    rw [BicatSquare.id_id, ← BicatSquare.changeSides_refl (BicatSquare.idSides (𝟙 a)), Carries.id,
      BicatSquare.tensor_changeSides, BicatSquare.tensor_idSides,
      BicatSquare.changeSides_changeSides, tensorIso_refl, Iso.trans_refl]
    congr 1
  simp only [Respects, Carries.shift]
  rw [hT, swapHeadNat_id, BicatSquare.paste_changeSides, BicatSquare.paste_idSides, Carries.id]
  refine (BicatSquare.isNatural_refl _).changeSides ?_ ?_
  · simp only [Iso.symm_hom, Iso.trans_inv, PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂Iso_inv,
      Iso.prod_hom, Iso.prod_inv, Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp]
    erw [← HomFunctor.tensorHom₂_comp]
    simp [HomFunctor.tensorHom₂_id]
  · simp

/-- Cancelling carrying cells behind a factor cancel. -/
theorem Respects.shift_cancel {e : Carries p p' F} {e' : Carries p' p F'} {ι : F ≫ F' ≅ 𝟙 X}
    (h : Respects ι (e.comp e') (Carries.id p)) :
    Respects (cancelTensorLeft a ι) (e.shift.comp e'.shift) (Carries.id (Forest.shift p)) :=
  (respects_compTensorLeft e e').trans (h.shift.trans (respects_shift_id p))

end BordismPresentation.Push.Forest
