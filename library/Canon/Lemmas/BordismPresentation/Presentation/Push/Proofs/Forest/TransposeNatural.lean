/-
The transposition of the two newest colours is natural.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.TransposeOlder
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.TransposePassHead
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.TransposePair
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.TransposeAbsorb
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.TransposeMergeLow

/-!
# The transposition of colours is natural

The exchange of the two newest slots commutes with the merge and the absorption of every colour and
with the passage of two colours, colour by colour, so transposing is a natural map of colours.

## Main results

* `Push.Forest.isCompatible_transpose_exchange`, `Push.Forest.ColourMap.isNatural_transpose`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (m : tensorObj a a ⟶ a)

/-- The transposition commutes with the exchange of any two colours. -/
theorem isCompatible_transpose_exchange (q : ℕ) (c d : Fin (q + 2)) (h : c ≠ d)
    (h' : (ColourMap.transpose m q).toFun c ≠ (ColourMap.transpose m q).toFun d) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) ((ColourMap.transpose m q).carries d))
        ((ColourMap.transpose m q).carries c))
      (BicatSquare.paste ((ColourMap.transpose m q).carries c).shift
        ((ColourMap.transpose m q).carries d))
      (passDistinct m (q + 2) c d h)
      (passDistinct m (q + 2) ((ColourMap.transpose m q).toFun c)
        ((ColourMap.transpose m q).toFun d) h') := by
  induction c using Fin.cases with
  | zero =>
    induction d using Fin.cases with
    | zero => exact absurd rfl h
    | succ d =>
      induction d using Fin.cases with
      | zero => exact isCompatible_transpose_pass_zero_one m q h h'
      | succ d => exact isCompatible_transpose_zero_pass m q d h h'
  | succ c =>
    induction c using Fin.cases with
    | zero =>
      induction d using Fin.cases with
      | zero => exact isCompatible_transpose_pass_one_zero m q h h'
      | succ d =>
        induction d using Fin.cases with
        | zero => exact absurd rfl h
        | succ d => exact isCompatible_transpose_one_pass m q d h h'
    | succ c =>
      induction d using Fin.cases with
      | zero => exact isCompatible_transpose_pass_zero m q c h h'
      | succ d =>
        induction d using Fin.cases with
        | zero => exact isCompatible_transpose_pass_one m q c h h'
        | succ d => exact isCompatible_transpose_pass m q c d h h'

variable {m} {i : unit ⟶ a}
  {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom}

/-- **The transposition of the two newest colours is natural.** -/
theorem ColourMap.isNatural_transpose (q : ℕ) :
    (ColourMap.transpose (m := m) q).IsNatural α l where
  merge c := by
    induction c using Fin.cases with
    | zero => exact isCompatible_transpose_merge_zero m α q
    | succ c =>
      induction c using Fin.cases with
      | zero => exact isCompatible_transpose_merge_one m α q
      | succ c => exact isCompatible_transpose_merge m α q c
  absorb c := isCompatible_absorb_transpose l c
  pass c d h h' := isCompatible_transpose_exchange m q c d h h'

end BordismPresentation.Push.Forest
