/-
Two pants moved back past a slot commute with the exchange.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.SlideExchange
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ExchangeRespects
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.SlideTwice.PairMove

/-!
# Moving pants past two slots

The cells which move pants back past two slots are the slides of two factors behind squares of
exchanges, so they commute with the exchange of the slots: on the exchanges this is coherence, past
the pants it is that of the two slides.

## Main results

* `Push.Forest.isNatural_backWords`: the exchanges in front of the slides.
* `Push.Forest.respects_pantsSwapBack_braid`: the cells which move pants back.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicategoricalCoherence BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}

variable (a) in
/-- The square of exchanges in front of a slide which moves pants back. -/
def backWord (X : M) :
    BicatSquare (swapHead a a (tensorObj a X)) (𝟙 _) (tensorHom (𝟙 a) (swapHead a a X))
      (swapPair a a a X) :=
  ρ_ _ ≪≫ (λ_ _).symm ≪≫ whiskerRightIso (swapHeadInvolution a a _).symm _ ≪≫ α_ _ _ _

variable (a) in
/-- The square of exchanges in front of such a slide behind a further slot. -/
def backWordBehind (X : M) :
    BicatSquare
      (swapHead a a (tensorObj a (tensorObj a X)) ≫ tensorHom (𝟙 a) (swapHead a a (tensorObj a X)))
      (swapHead a a (tensorObj a (tensorObj a X)))
      (tensorHom (𝟙 a) (tensorHom (𝟙 a) (swapHead a a X)))
      (tensorHom (𝟙 a) (swapPair a a a X)) :=
  BicatSquare.changeEnds (Iso.refl _) (whiskerLeftIso _ (tensorId a _) ≪≫ ρ_ _)
    (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) (swapHead a a X))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (backWord a X)))

/-- The squares of exchanges in front of the slides commute with the exchange. -/
theorem isNatural_backWords (L : List PUnit.{1}) :
    BicatSquare.IsNatural
      (BicatSquare.comp (swapPast a (tensorObj a (nest (fun _ => a) L)))
        (BicatSquare.comp (backWordBehind a (nest (fun _ => a) L))
          (backWord a (tensorObj a (nest (fun _ => a) L)))))
      (BicatSquare.comp
        (BicatSquare.comp (backWordBehind a (nest (fun _ => a) L))
          (backWord a (tensorObj a (nest (fun _ => a) L))))
        (BicatSquare.id (tensorHom (𝟙 a) (tensorHom (𝟙 a) (swapHead a a (nest (fun _ => a) L))))))
      (braidBehind a (nest (fun _ => a) L) ≪≫ (α_ _ _ _).symm).hom
      (pairBraid a a a a (nest (fun _ => a) L)).hom := by
  let o : PUnit.{1} := PUnit.unit
  let back : ∀ l : List PUnit.{1}, WordSquare (.swap o o (o :: l)) (.id _)
      (.lift o (.swap o o l)) (.comp (.swap o o (o :: l)) (.lift o (.swap o o l))) :=
    fun l => .trans (.rightUnit _) <| .trans (.symm (.leftUnit _)) <|
      .trans (.whiskerRight (.symm (.involution o o (o :: l))) _) (.assoc _ _ _)
  let behind := WordSquare.changeEnds (.refl _)
    (.trans (.whiskerLeft _ (.liftId o _)) (.rightUnit _))
    (WordSquare.paste (.symm (.slide o o (.swap o o L))) ((back L).behind o))
  let past : WordSquare
      (.comp (.swap o o (o :: o :: L)) (.lift o (.swap o o (o :: L))))
      (.comp (.swap o o (o :: o :: L)) (.lift o (.swap o o (o :: L))))
      (.lift o (.swap o o (o :: L))) (.swap o o (o :: o :: L)) :=
    .trans (.symm (.braid o o o (o :: L))) (.symm (.assoc _ _ _))
  let e := SwapWord.lift o (.lift o (.swap o o L))
  let idle : WordSquare (.id _) (.id _) e e := .trans (.rightUnit _) (.symm (.leftUnit _))
  let side : SwapMove
      (.comp (.lift o (.swap o o (o :: L)))
        (.comp (.lift o (.lift o (.swap o o L))) (.lift o (.swap o o (o :: L)))))
      (.comp (.lift o (.lift o (.swap o o L)))
        (.comp (.lift o (.swap o o (o :: L))) (.lift o (.lift o (.swap o o L))))) :=
    .trans (.whiskerLeft _ (.liftComp o _ _)) <| .trans (.liftComp o _ _) <|
      .trans (.lift o (.braid o o o L))
        (.symm (.trans (.whiskerLeft _ (.liftComp o _ _)) (.liftComp o _ _)))
  have hb : behind.eval (fun _ : PUnit.{1} => a) = backWordBehind a (nest (fun _ => a) L) := by
    change BicatSquare.changeEnds _ _ (BicatSquare.paste _
      (((back L).behind o).eval (fun _ : PUnit.{1} => a))) = _
    rw [eval_behind]
    rfl
  have h := congrArg Iso.hom (SwapMove.eval_eq (fun _ : PUnit.{1} => a)
    (.trans (.whiskerRight (.trans side (.symm (.assoc _ _ _))) _)
      ((behind.comp (back (o :: L))).comp idle))
    (.trans (past.comp (behind.comp (back (o :: L))))
      (.whiskerLeft _ (SwapMove.pairBraid o o o o L))))
  simp only [SwapMove.eval] at h
  rw [hb, SwapMove.pairBraid_eval] at h
  exact h

variable (m : tensorObj a a ⟶ a)

/-- The cell which moves pants back is a slide behind a square of exchanges. -/
theorem isCompatible_backWord (X : M) :
    BicatSquare.IsCompatible (BicatSquare.paste (backWord a X) (pantsSlide m X))
      (pantsSwapBack m X) (Iso.refl _) (λ_ _) := by
  simp only [IsCompatible]
  simp only [backWord, pantsSwapBack, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Iso.refl_hom]
  bicategory

/-- The same behind a slot. -/
theorem isCompatible_backWordBehind (X : M) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (backWordBehind a X)
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsSlide m X)))
      (pantsSwapBack m X).shift (shiftTwice (pantsHead m X)) (Iso.refl _) := by
  have k := (((BicatSquare.isCompatible_changeEnds (Iso.refl _)
    (whiskerLeftIso (swapHead a a (tensorObj a (tensorObj a X))) (tensorId a _) ≪≫ ρ_ _)
    (BicatSquare.paste (swapHeadNat (𝟙 a) (𝟙 a) (swapHead a a X))
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (backWord a X)))).symm.pasteRight
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsSlide m X))).trans
    ((BicatSquare.isCompatible_paste_assoc _ _ _).trans
      (((isCompatible_compTensorLeft (𝟙 a) _ _).trans
        ((BicatSquare.isCompatible_refl (BicatSquare.id (𝟙 a))).tensor
          (isCompatible_backWord m X))).pasteLeft _)))
  rw [backWordBehind]
  convert k using 1
  · ext
    simp only [shiftTwice, Iso.refl_symm, tensorIso_refl, Iso.trans_refl, Iso.trans_hom,
      whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight, Category.id_comp]
  · ext
    have h := compTensorLeft_id_comp a (pantsHead m (tensorObj a X))
    generalize compTensorLeft a (𝟙 _) (pantsHead m (tensorObj a X)) = C at h ⊢
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
      whiskerRightIso_hom, Iso.refl_hom] at h ⊢
    symm
    calc
      _ = 𝟙 _ ⊗≫ swapHead a a (tensorObj a (tensorObj a X)) ◁
          ((tensorId a _).inv ▷ tensorHom (𝟙 a) (pantsHead m (tensorObj a X)) ≫ C.hom ≫
            tensorHom₂ (𝟙 (𝟙 a)) (λ_ (pantsHead m (tensorObj a X))).hom) ⊗≫ 𝟙 _ := by
        simp only [PrelaxFunctor.map₂Iso_hom, Iso.prod_hom, Iso.refl_hom]
        bicategory
      _ = _ := by rw [h]; bicategory

/-- Moving pants back past two slots commutes with their exchange. -/
theorem respects_pantsSwapBack_braid (q : ℕ) :
    Respects (swapHeadBraid a a a (slots a q))
      ((swapCarries (pantsHead m (slots a q))).comp
        ((pantsSwapBack m (slots a q)).shift.comp (pantsSwapBack m (slots a (q + 1)))))
      ((pantsSwapBack m (slots a q)).shift.comp
        ((pantsSwapBack m (slots a (q + 1))).comp
          (pantsHeadNat m (swapHead a a (slots a q))))) := by
  have h := (forall_slots (a := a) (P := fun X => BicatSquare.IsNatural
      (BicatSquare.comp (swapPast a (tensorObj a X))
        (BicatSquare.comp (backWordBehind a X) (backWord a (tensorObj a X))))
      (BicatSquare.comp (BicatSquare.comp (backWordBehind a X) (backWord a (tensorObj a X)))
        (BicatSquare.id (tensorHom (𝟙 a) (tensorHom (𝟙 a) (swapHead a a X)))))
      (braidBehind a X ≪≫ (α_ _ _ _).symm).hom (pairBraid a a a a X).hom)
    (fun L => isNatural_backWords L) q).paste (pantsSlide_exchange (X := slots a q) m)
  simp only [secondFirst] at h
  rw [BicatSquare.comp_paste, BicatSquare.comp_paste, BicatSquare.comp_paste,
    BicatSquare.comp_paste] at h
  have hB := (isCompatible_backWordBehind m (slots a q)).comp
    (isCompatible_backWord m (tensorObj a (slots a q)))
  have k := h.congr ((BicatSquare.isCompatible_changeEnds _ _ _).comp hB)
    (hB.comp (BicatSquare.isCompatible_id_paste _))
  have k' := k.trans (BicatSquare.isNatural_comp_assoc _ _ _)
  simp only [Respects, Carries.comp]
  rw [BicatSquare.comp_changeSides_right, BicatSquare.changeSides_changeSides,
    BicatSquare.comp_changeSides_right, BicatSquare.changeSides_changeSides]
  refine k'.changeSides ?_ (by simp)
  simp only [braidBehind]
  generalize compTensorLeft a (tensorHom (𝟙 a) (swapHead a a (slots a q)))
    (swapHead a a (tensorObj a (slots a q))) = C₁
  generalize compTensorLeft a (swapHead a a (tensorObj a (slots a q)))
    (tensorHom (𝟙 a) (swapHead a a (slots a q))) = C₂
  generalize compTensorLeft a (swapHead a a (tensorObj a (slots a q))) _ = C₃
  generalize compTensorLeft a (tensorHom (𝟙 a) (swapHead a a (slots a q))) _ = C₄
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, whiskerLeftIso_hom, whiskerLeftIso_inv,
    Category.assoc, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]

end BordismPresentation.Push.Forest
