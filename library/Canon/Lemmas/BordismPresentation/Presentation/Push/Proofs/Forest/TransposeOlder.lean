/-
The exchange of the two newest slots commutes with the cells of older colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.SlideConjugate
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.RespectsCube
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Flip

/-!
# Transpositions and older colours

The merge of a colour behind two slots, and the exchange of two such colours, move past both slots
and happen behind them.  Moving past the slots respects the exchange of these, and so does what
happens behind them.

## Main results

* `Push.Forest.isCompatible_transpose_merge`, `Push.Forest.isCompatible_transpose_pass`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (m : tensorObj a a ⟶ a)

/-- Cells moved behind two slots commute with the exchange of these if what moves them does. -/
theorem isCompatible_swapCarries_behind {q : ℕ} {p r : tensorObj a (slots a q) ⟶ slots a q}
    {p₀ : tensorObj a (tensorObj a (slots a q)) ⟶ tensorObj a (slots a q)}
    {p₁ : tensorObj a (tensorObj a (tensorObj a (slots a q))) ⟶
      tensorObj a (tensorObj a (slots a q))}
    {p₂ : tensorObj a (tensorObj a (tensorObj a (tensorObj a (slots a q)))) ⟶
      tensorObj a (tensorObj a (tensorObj a (slots a q)))}
    (S' : Carries p₂ (Forest.shift p₁) (swapHead a a (tensorObj a (slots a q))))
    (S : Carries p₁ (Forest.shift p₀) (swapHead a a (slots a q)))
    (g : Carries p₂ p₂ (tensorHom (𝟙 a) (swapHead a a (slots a q)))) (e : Carries p₀ p r)
    (h : Respects (α_ _ _ _ ≪≫ swapHeadBraid a a a (slots a q))
      ((S'.comp S.shift).comp (swapCarries p₀)) (g.comp (S'.comp S.shift))) :
    IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapCarries r))
        (swapCarries p))
      (BicatSquare.paste g (swapCarries r))
      (S'.comp (S.comp e.shift).shift) (S'.comp (S.comp e.shift).shift) := by
  let P := S'.comp S.shift
  have hM := ((respects_compTensorLeft S e.shift).symm.whiskerLeft S').trans
    (respects_assoc S' S.shift e.shift.shift).symm
  have k := (hM.whiskerRight (swapCarries p)).trans
    ((respects_assoc P e.shift.shift (swapCarries p)).trans
      (((respects_swapHeadNat e).whiskerLeft P).trans
        ((respects_assoc P (swapCarries p₀) e.shift.shift).symm.trans
          ((h.whiskerRight e.shift.shift).trans
            ((respects_assoc g P e.shift.shift).trans (hM.symm.whiskerLeft g))))))
  refine Respects.isCompatible ?_
  convert k using 1
  ext
  simp only [swapCarries, swapPast, shiftTwice, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  bicategory

variable (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)

/-- The transposition commutes with the merge of an older colour. -/
theorem isCompatible_transpose_merge (q : ℕ) (c : Fin q) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          ((ColourMap.transpose m q).carries c.succ.succ))
        ((ColourMap.transpose m q).carries c.succ.succ))
      (BicatSquare.paste (pantsHeadNat m (ColourMap.transpose m q).hom)
        ((ColourMap.transpose m q).carries c.succ.succ))
      (merge m α (q + 2) c.succ.succ)
      (merge m α (q + 2) ((ColourMap.transpose m q).toFun c.succ.succ)) :=
  isCompatible_swapCarries_behind (pantsSwap m (slots a (q + 1))) (pantsSwap m (slots a q))
    (pantsHeadNat m (swapHead a a (slots a q))) (merge m α q c) (respects_pantsSwap_braid m q)

/-- The transposition commutes with the exchange of two older colours. -/
theorem isCompatible_transpose_pass (q : ℕ) (c d : Fin q) (h : c.succ.succ ≠ d.succ.succ)
    (h' : (ColourMap.transpose m q).toFun c.succ.succ ≠
      (ColourMap.transpose m q).toFun d.succ.succ) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          ((ColourMap.transpose m q).carries d.succ.succ))
        ((ColourMap.transpose m q).carries c.succ.succ))
      (BicatSquare.paste ((ColourMap.transpose m q).carries c.succ.succ).shift
        ((ColourMap.transpose m q).carries d.succ.succ))
      (passDistinct m (q + 2) c.succ.succ d.succ.succ h)
      (passDistinct m (q + 2) ((ColourMap.transpose m q).toFun c.succ.succ)
        ((ColourMap.transpose m q).toFun d.succ.succ) h') := by
  have hcd : c ≠ d := fun e => h (by rw [e])
  have e : passDistinct m (q + 2) c.succ.succ d.succ.succ h =
      (swapCarries (Forest.shift (act m q c))).comp
        ((swapCarries (act m q c)).comp (passDistinct m q c d hcd).shift).shift := by
    rw [← passDistinct_succ_succ m c d hcd]
    exact passDistinct_succ_succ m c.succ d.succ fun e => h (congrArg Fin.succ e)
  change IsCompatible
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapCarries (act m q d)))
      (swapCarries (act m q c)))
    (BicatSquare.paste (swapCarries (act m q c)).shift (swapCarries (act m q d)))
    (passDistinct m (q + 2) c.succ.succ d.succ.succ h)
    (passDistinct m (q + 2) c.succ.succ d.succ.succ h)
  rw [e]
  exact isCompatible_swapCarries_behind _ _ _ (passDistinct m q c d hcd)
    ((respects_assoc _ _ _).trans (respects_swapHeadBraid (act m q c)))

end BordismPresentation.Push.Forest
