/-
The exchange of the two newest slots commutes with the exchange of their colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PantsPass

/-!
# Transpositions and their two colours

The two newest colours pass by the square of pants on pants, behind a slide.  Two multiplications
pass in one way, so exchanging the slots first and exchanging them last agree.

## Main results

* `Push.Forest.isCompatible_transpose_pass_zero_one`,
  `Push.Forest.isCompatible_transpose_pass_one_zero`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (m : tensorObj a a ⟶ a)

/-- The transposition commutes with the exchange of the newest colour and the next. -/
theorem isCompatible_transpose_pass_zero_one (q : ℕ) (h : (0 : Fin (q + 2)) ≠ Fin.succ 0)
    (h' : (ColourMap.transpose m q).toFun 0 ≠ (ColourMap.transpose m q).toFun (Fin.succ 0)) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          ((ColourMap.transpose m q).carries (Fin.succ 0)))
        ((ColourMap.transpose m q).carries 0))
      (BicatSquare.paste ((ColourMap.transpose m q).carries 0).shift
        ((ColourMap.transpose m q).carries (Fin.succ 0)))
      (passDistinct m (q + 2) 0 (Fin.succ 0) h)
      (passDistinct m (q + 2) ((ColourMap.transpose m q).toFun 0)
        ((ColourMap.transpose m q).toFun (Fin.succ 0)) h') := by
  let P := pantsHead m (slots a q)
  let R : Carries (Forest.shift (pantsHead m (slots a (q + 1)))) (pantsHead m (slots a (q + 1)))
      (Forest.shift P) :=
    (pantsSwapBack m (slots a (q + 1))).comp (pantsHeadNat m P)
  have e : passDistinct m (q + 2) 0 (Fin.succ 0) h = R := pantsCarries_flip m P
  have e' : passDistinct m (q + 2) (Fin.succ 0) 0 h.symm = R.flip := by
    rw [← e]
    exact passDistinct_symm m 0 (Fin.succ 0) h
  change IsCompatible
    (BicatSquare.paste
      (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsSwapBack m (slots a q)))
      (pantsSwap m (slots a q)))
    (BicatSquare.paste (pantsSwap m (slots a q)).shift (pantsSwapBack m (slots a q)))
    (passDistinct m (q + 2) 0 (Fin.succ 0) h) (passDistinct m (q + 2) (Fin.succ 0) 0 h.symm)
  rw [e, e']
  exact congrArg Iso.hom (passPair_eq m m (slots a q))

/-- The transposition commutes with the exchange of the second newest colour and the newest. -/
theorem isCompatible_transpose_pass_one_zero (q : ℕ) (h : (Fin.succ 0 : Fin (q + 2)) ≠ 0)
    (h' : (ColourMap.transpose m q).toFun (Fin.succ 0) ≠ (ColourMap.transpose m q).toFun 0) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) ((ColourMap.transpose m q).carries 0))
        ((ColourMap.transpose m q).carries (Fin.succ 0)))
      (BicatSquare.paste ((ColourMap.transpose m q).carries (Fin.succ 0)).shift
        ((ColourMap.transpose m q).carries 0))
      (passDistinct m (q + 2) (Fin.succ 0) 0 h)
      (passDistinct m (q + 2) ((ColourMap.transpose m q).toFun (Fin.succ 0))
        ((ColourMap.transpose m q).toFun 0) h') := by
  rw [passDistinct_symm m 0 (Fin.succ 0) h.symm,
    passDistinct_symm m ((ColourMap.transpose m q).toFun 0)
      ((ColourMap.transpose m q).toFun (Fin.succ 0)) h'.symm]
  exact isCompatible_flip (isCompatible_transpose_pass_zero_one m q h.symm h'.symm)

end BordismPresentation.Push.Forest
