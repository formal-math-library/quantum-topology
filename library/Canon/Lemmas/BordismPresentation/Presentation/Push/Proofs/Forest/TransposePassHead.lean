/-
The exchange of the two newest slots commutes with passages past these.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.TransposeOlder
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.HeadsNatural

/-!
# Transpositions and passages of the two newest colours

An older colour passes either of the two newest ones by exchanges and the slide of the pants.
Moving the pants back and forth past two slots respects the exchange of these, so the
transposition commutes with these passages.

## Main results

* `Push.Forest.pantsSwapBack_natural`: the exchange which moves the pants back is natural.
* `Push.Forest.isCompatible_transpose_pass_zero`, `Push.Forest.isCompatible_transpose_pass_one`,
  and the flipped `Push.Forest.isCompatible_transpose_zero_pass`,
  `Push.Forest.isCompatible_transpose_one_pass`: the passages of an older colour and the two
  newest.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (m : tensorObj a a ⟶ a)

/-- The exchange which moves the pants back is natural. -/
theorem pantsSwapBack_natural {X Y : M} (F : X ⟶ Y) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapHeadNat (𝟙 a) (𝟙 a) F))
        (pantsHeadNat m (tensorHom (𝟙 a) F)))
      (BicatSquare.paste (Carries.shift (pantsHeadNat m F)) (swapHeadNat (𝟙 a) (𝟙 a) F))
      (pantsSwapBack m X) (pantsSwapBack m Y) := by
  dsimp only [pantsSwapBack, Carries.shift]
  repeat' first
    | with_reducible first
      | apply IsCompatible.pasteLeft
      | apply IsCompatible.pasteRight
      | exact pantsSlide_natural m F
      | exact (swapHeadInvolution_natural _ _ _).symm
      | exact (isCompatible_id_paste _).symm
      | exact isCompatible_refl _
      | apply IsCompatible.trans
    | exact isCompatible_paste_assoc _ _ _
    | exact (isCompatible_paste_assoc _ _ _).symm

/-- Moving pants back and forth past two slots respects their exchange. -/
theorem respects_backForth_braid (q : ℕ) :
    Respects (swapHeadBraid a a a (slots a q))
      ((pantsSwapBack m (slots a (q + 1))).comp
        (Carries.comp (pantsHeadNat m (swapHead a a (slots a q))) (pantsSwap m (slots a (q + 1)))))
      ((pantsSwap m (slots a q)).shift.comp
        ((swapCarries (pantsHead m (slots a q))).comp (pantsSwapBack m (slots a q)).shift)) := by
  let B := pantsSwapBack m (slots a (q + 1))
  let S := pantsSwap m (slots a (q + 1))
  let g : Carries (pantsHead m (tensorObj a (tensorObj a (slots a q))))
      (pantsHead m (tensorObj a (tensorObj a (slots a q))))
      (tensorHom (𝟙 a) (swapHead a a (slots a q))) := pantsHeadNat m (swapHead a a (slots a q))
  let B₁ := (pantsSwapBack m (slots a q)).shift
  let S₁ := (pantsSwap m (slots a q)).shift
  let σ := swapCarries (pantsHead m (slots a q))
  have hc := (respects_pantsSwap_pantsSwapBack m (slots a q)).shift_cancel
  have hd := respects_pantsSwapBack_pantsSwap m (slots a (q + 1))
  have k := ((respects_leftUnitor (B.comp g)).symm.trans
    ((hc.symm.whiskerRight (B.comp g)).trans ((respects_assoc S₁ B₁ (B.comp g)).trans
      ((respects_pantsSwapBack_braid m q).symm.whiskerLeft S₁))))
  have k' := (respects_assoc B g S).symm.trans ((k.whiskerRight S).trans
    ((respects_assoc S₁ (σ.comp (B₁.comp B)) S).trans
      (((respects_assoc σ (B₁.comp B) S).trans
        (((respects_assoc B₁ B S).trans ((hd.whiskerLeft B₁).trans
          (respects_rightUnitor B₁))).whiskerLeft σ)).whiskerLeft S₁)))
  convert k' using 1
  refine forall_slots (a := a) (P := fun X => swapHeadBraid a a a X =
    (α_ _ _ _).symm ≪≫ whiskerRightIso ((λ_ _).symm ≪≫
        whiskerRightIso (cancelTensorLeft a (swapHeadInvolution a a X)).symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (swapHeadBraid a a a X).symm) _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
        whiskerLeftIso _ (swapHeadInvolution a a (tensorObj a X)) ≪≫ ρ_ _))) (fun L => ?_) q
  let o : PUnit.{1} := PUnit.unit
  let B₀ : SwapMove
      (.comp (.swap o o (o :: L)) (.comp (.lift o (.swap o o L)) (.swap o o (o :: L))))
      (.comp (.lift o (.swap o o L)) (.comp (.swap o o (o :: L)) (.lift o (.swap o o L)))) :=
    .braid o o o L
  let I : SwapMove (.comp (.swap o o (o :: L)) (.swap o o (o :: L))) (.id _) :=
    .involution o o (o :: L)
  let J : SwapMove (.comp (.lift o (.swap o o L)) (.lift o (.swap o o L))) (.id _) :=
    .trans (.liftComp o _ _) (.trans (.lift o (.involution o o L)) (.liftId o _))
  exact SwapMove.eval_eq (fun _ : PUnit.{1} => a) B₀
    (.trans (.symm (.assoc _ _ _)) (.trans (.whiskerRight (.trans (.symm (.leftUnit _))
        (.trans (.whiskerRight (.symm J) _) (.trans (.assoc _ _ _)
          (.whiskerLeft _ (.symm B₀))))) _)
      (.trans (.assoc _ _ _) (.whiskerLeft _ (.trans (.assoc _ _ _)
        (.whiskerLeft _ (.trans (.assoc _ _ _)
          (.trans (.whiskerLeft _ I) (.rightUnit _)))))))))

/-- The transposition commutes with the passage of the newest colour by an older one. -/
theorem isCompatible_swapCarries_head (q : ℕ) (c : Fin q) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapCarries (act m q c)))
        (pantsSwap m (slots a q)))
      (BicatSquare.paste (pantsSwap m (slots a q)).shift (swapCarries (act m q c)))
      ((pantsSwapBack m (slots a (q + 1))).comp (pantsHeadNat m (Forest.shift (act m q c))))
      ((swapCarries (pantsHead m (slots a q))).comp
        ((pantsSwapBack m (slots a q)).comp (pantsHeadNat m (act m q c))).shift) := by
  let p := act m q c
  let P := (pantsHeadNat m p : Carries (pantsHead m (tensorObj a (slots a q)))
    (pantsHead m (slots a q)) (tensorHom (𝟙 a) p))
  have hn := respects_of_isCompatible (pantsSwap_natural (a := a) p m)
  have h₁ := ((((respects_pantsHeadNat_comp m (swapHead a a (slots a q))
      (tensorHom (𝟙 a) p)).symm.whiskerRight
      (pantsSwap m (slots a q))).trans ((respects_assoc _ _ _).trans
        ((hn.whiskerLeft _).trans (respects_assoc _ _ _).symm))).whiskerLeft
      (pantsSwapBack m (slots a (q + 1)))).trans (respects_assoc _ _ _).symm
  have h₂ := (respects_assoc (pantsSwapBack m (slots a (q + 1))) _ (pantsSwap m (slots a q))).trans
    (h₁.trans (((respects_backForth_braid m q).whiskerRight (Carries.shift P)).trans
      ((respects_assoc _ _ _).trans (((respects_assoc _ _ _).trans
        ((respects_compTensorLeft (pantsSwapBack m (slots a q)) P).whiskerLeft
          (swapCarries (pantsHead m (slots a q))))).whiskerLeft
            (pantsSwap m (slots a q)).shift))))
  refine Respects.isCompatible ?_
  convert h₂ using 1
  ext
  simp only [swapCarries, swapPast, shiftTwice, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  bicategory

/-- The transposition commutes with the passage of the second newest colour by an older one. -/
theorem isCompatible_swapCarries_second (q : ℕ) (c : Fin q) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapCarries (act m q c)))
        (pantsSwapBack m (slots a q)))
      (BicatSquare.paste (pantsSwapBack m (slots a q)).shift (swapCarries (act m q c)))
      ((swapCarries (pantsHead m (slots a q))).comp
        ((pantsSwapBack m (slots a q)).comp (pantsHeadNat m (act m q c))).shift)
      ((pantsSwapBack m (slots a (q + 1))).comp (pantsHeadNat m (Forest.shift (act m q c)))) := by
  let p := act m q c
  let P := (pantsHeadNat m p : Carries (pantsHead m (tensorObj a (slots a q)))
    (pantsHead m (slots a q)) (tensorHom (𝟙 a) p))
  let B := pantsSwapBack m (slots a (q + 1))
  let B₁ := (pantsSwapBack m (slots a q)).shift
  let σ := swapCarries (pantsHead m (slots a q))
  let g : Carries (pantsHead m (tensorObj a (tensorObj a (slots a q))))
      (pantsHead m (tensorObj a (tensorObj a (slots a q))))
      (tensorHom (𝟙 a) (swapHead a a (slots a q))) := pantsHeadNat m (swapHead a a (slots a q))
  let N : Carries (pantsHead m (tensorObj a (tensorObj a (slots a q))))
      (pantsHead m (tensorObj a (slots a q))) _ := pantsHeadNat m (tensorHom (𝟙 a) p)
  have hn := respects_of_isCompatible (pantsSwapBack_natural (a := a) m p)
  have h₁ := (((respects_compTensorLeft (pantsSwapBack m (slots a q)) P).symm.whiskerLeft
      σ).whiskerRight (pantsSwapBack m (slots a q))).trans
    ((respects_assoc σ _ _).trans ((((respects_assoc B₁ _ _).trans
      (hn.whiskerLeft B₁)).trans (respects_assoc B₁ B N).symm).whiskerLeft σ))
  have h₂ := h₁.trans ((respects_assoc σ (B₁.comp B) N).symm.trans
    (((respects_pantsSwapBack_braid m q).whiskerRight N).trans
      ((respects_assoc B₁ (B.comp g) N).trans
        (((respects_assoc B g N).trans
          ((respects_pantsHeadNat_comp m (swapHead a a (slots a q))
      (tensorHom (𝟙 a) p)).whiskerLeft B)).whiskerLeft B₁))))
  refine Respects.isCompatible ?_
  convert h₂ using 1
  ext
  simp only [swapCarries, swapPast, shiftTwice, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  bicategory

/-- The passage of an older colour and the newest, flipped, by the exchange back. -/
theorem passDistinct_zero_succ {q : ℕ} (c : Fin q) (h : (0 : Fin (q + 1)) ≠ c.succ) :
    passDistinct m (q + 1) 0 c.succ h =
      (pantsSwapBack m (slots a q)).comp (pantsHeadNat m (act m q c)) := by
  rw [passDistinct, dif_neg (Fin.not_lt_zero _)]
  exact pantsCarries_flip m (act m q c)

/-- The passage of an older colour and the second newest, flipped. -/
theorem passDistinct_one_succ_succ {q : ℕ} (c : Fin q)
    (h : (Fin.succ 0 : Fin (q + 2)) ≠ c.succ.succ) :
    passDistinct m (q + 2) (Fin.succ 0) c.succ.succ h =
      (swapCarries (pantsHead m (slots a q))).comp
        ((pantsSwapBack m (slots a q)).comp (pantsHeadNat m (act m q c))).shift := by
  have h' : (0 : Fin (q + 1)) ≠ c.succ := fun e => h (congrArg Fin.succ e)
  rw [← passDistinct_zero_succ m c h']
  exact passDistinct_succ_succ m 0 c.succ h'

/-- The transposition commutes with the passage of the newest colour and an older one. -/
theorem isCompatible_transpose_zero_pass (q : ℕ) (c : Fin q) (h : (0 : Fin (q + 2)) ≠ c.succ.succ)
    (h' : (ColourMap.transpose m q).toFun 0 ≠ (ColourMap.transpose m q).toFun c.succ.succ) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          ((ColourMap.transpose m q).carries c.succ.succ))
        ((ColourMap.transpose m q).carries 0))
      (BicatSquare.paste ((ColourMap.transpose m q).carries 0).shift
        ((ColourMap.transpose m q).carries c.succ.succ))
      (passDistinct m (q + 2) 0 c.succ.succ h)
      (passDistinct m (q + 2) ((ColourMap.transpose m q).toFun 0)
        ((ColourMap.transpose m q).toFun c.succ.succ) h') := by
  have e := passDistinct_zero_succ m c.succ h
  have e' := passDistinct_one_succ_succ m c h'
  change IsCompatible
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapCarries (act m q c)))
      (pantsSwap m (slots a q)))
    (BicatSquare.paste (pantsSwap m (slots a q)).shift (swapCarries (act m q c)))
    (passDistinct m (q + 2) 0 c.succ.succ h)
    (passDistinct m (q + 2) (Fin.succ 0) c.succ.succ h')
  rw [e, e']
  exact isCompatible_swapCarries_head m q c

/-- The transposition commutes with the passage of the second newest colour and an older one. -/
theorem isCompatible_transpose_one_pass (q : ℕ) (c : Fin q)
    (h : (Fin.succ 0 : Fin (q + 2)) ≠ c.succ.succ)
    (h' : (ColourMap.transpose m q).toFun (Fin.succ 0) ≠
      (ColourMap.transpose m q).toFun c.succ.succ) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          ((ColourMap.transpose m q).carries c.succ.succ))
        ((ColourMap.transpose m q).carries (Fin.succ 0)))
      (BicatSquare.paste ((ColourMap.transpose m q).carries (Fin.succ 0)).shift
        ((ColourMap.transpose m q).carries c.succ.succ))
      (passDistinct m (q + 2) (Fin.succ 0) c.succ.succ h)
      (passDistinct m (q + 2) ((ColourMap.transpose m q).toFun (Fin.succ 0))
        ((ColourMap.transpose m q).toFun c.succ.succ) h') := by
  have e := passDistinct_one_succ_succ m c h
  have e' := passDistinct_zero_succ m c.succ h'
  change IsCompatible
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapCarries (act m q c)))
      (pantsSwapBack m (slots a q)))
    (BicatSquare.paste (pantsSwapBack m (slots a q)).shift (swapCarries (act m q c)))
    (passDistinct m (q + 2) (Fin.succ 0) c.succ.succ h)
    (passDistinct m (q + 2) 0 c.succ.succ h')
  rw [e, e']
  exact isCompatible_swapCarries_second m q c

/-- The transposition commutes with the passage of an older colour and the newest. -/
theorem isCompatible_transpose_pass_zero (q : ℕ) (c : Fin q) (h : c.succ.succ ≠ (0 : Fin (q + 2)))
    (h' : (ColourMap.transpose m q).toFun c.succ.succ ≠ (ColourMap.transpose m q).toFun 0) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) ((ColourMap.transpose m q).carries 0))
        ((ColourMap.transpose m q).carries c.succ.succ))
      (BicatSquare.paste ((ColourMap.transpose m q).carries c.succ.succ).shift
        ((ColourMap.transpose m q).carries 0))
      (passDistinct m (q + 2) c.succ.succ 0 h)
      (passDistinct m (q + 2) ((ColourMap.transpose m q).toFun c.succ.succ)
        ((ColourMap.transpose m q).toFun 0) h') := by
  rw [passDistinct_symm m 0 c.succ.succ h.symm, passDistinct_symm m _ _ h'.symm]
  exact isCompatible_flip (isCompatible_transpose_zero_pass m q c h.symm h'.symm)

/-- The transposition commutes with the passage of an older colour and the second newest. -/
theorem isCompatible_transpose_pass_one (q : ℕ) (c : Fin q)
    (h : c.succ.succ ≠ (Fin.succ 0 : Fin (q + 2)))
    (h' : (ColourMap.transpose m q).toFun c.succ.succ ≠
      (ColourMap.transpose m q).toFun (Fin.succ 0)) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          ((ColourMap.transpose m q).carries (Fin.succ 0)))
        ((ColourMap.transpose m q).carries c.succ.succ))
      (BicatSquare.paste ((ColourMap.transpose m q).carries c.succ.succ).shift
        ((ColourMap.transpose m q).carries (Fin.succ 0)))
      (passDistinct m (q + 2) c.succ.succ (Fin.succ 0) h)
      (passDistinct m (q + 2) ((ColourMap.transpose m q).toFun c.succ.succ)
        ((ColourMap.transpose m q).toFun (Fin.succ 0)) h') := by
  rw [passDistinct_symm m (Fin.succ 0) c.succ.succ h.symm, passDistinct_symm m _ _ h'.symm]
  exact isCompatible_flip (isCompatible_transpose_one_pass m q c h.symm h'.symm)

end BordismPresentation.Push.Forest
