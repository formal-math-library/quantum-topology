/-
An inserted pair carrying the merge of a colour.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PairShiftMerge
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ActMap

/-!
# The pair and the merges behind it

A colour past a pair is carried by the slide of the pair and two passages of colours.  Each of
these carries the merge of a colour to its merge, so the colour past the pair does so as well.

## Main results

* `Push.Forest.isCompatible_pairMerge`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom} {β : m ≅ braiding a a ≫ m} {q : ℕ}

/-- A colour past a pair carries the merge of a colour behind it to its merge. -/
theorem isCompatible_pairMerge (ht : ∀ q, (ColourMap.transpose (m := m) q).IsNatural α l)
    (hj : ∀ q, (ColourMap.join α β q).IsNatural α l) (k : unit ⟶ tensorObj a a)
    (x y c : Fin q) :
    IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pairCarries m α β k x y c))
        (pairCarries m α β k x y c))
      (BicatSquare.paste (pantsHeadNat m (pairAct m k x y)) (pairCarries m α β k x y c))
      (merge m α q c) (merge m α q c) := by
  have hs := isCompatible_carriesComp (pantsSwap_natural (act m q y) m)
    (isCompatible_shift (isCompatible_merge_pass ht hj q c y))
  have h₂ := hs.comp (isCompatible_merge_pass ht hj q c x)
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at h₂
  have h₂₃ : IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          ((pass m α β q c y).shift.comp (pass m α β q c x)))
        ((pass m α β q c y).shift.comp (pass m α β q c x)))
      (BicatSquare.paste (pantsHeadNat m (tensorHom (𝟙 a) (act m q y) ≫ act m q x))
        ((pass m α β q c y).shift.comp (pass m α β q c x)))
      (merge m α (q + 2) c.succ.succ) (merge m α q c) := by
    rw [tensor_carriesComp, pantsHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides,
      BicatSquare.paste_changeSides]
    exact h₂.changeSides _ _
  have h := (isCompatible_pairShiftMerge k (merge m α q c)).comp h₂₃
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at h
  rw [pairCarries_eq]
  change IsCompatible
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a))
        ((pairShiftCarries k (act m q c)).comp
          ((pass m α β q c y).shift.comp (pass m α β q c x))))
      ((pairShiftCarries k (act m q c)).comp
        ((pass m α β q c y).shift.comp (pass m α β q c x))))
    (BicatSquare.paste
      (pantsHeadNat m (coevHead k (slots a q) ≫ tensorHom (𝟙 a) (act m q y) ≫ act m q x))
      ((pairShiftCarries k (act m q c)).comp
        ((pass m α β q c y).shift.comp (pass m α β q c x))))
    (merge m α q c) (merge m α q c)
  rw [tensor_carriesComp, pantsHeadNat_comp]
  unfold Carries.comp at h ⊢
  rw [BicatSquare.paste_changeSides, BicatSquare.paste_changeSides]
  exact h.changeSides _ _

end BordismPresentation.Push.Forest
