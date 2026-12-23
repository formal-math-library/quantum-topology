/-
The action of a colour commutes with the cells of the pants at the head.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Behind
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.UnitKelly

/-!
# Acting by a colour is natural at the newest slot

The action of a colour carries the newest slot to that colour by the merge.  The associativity
and the left unit of the pants at the slots then go to the merge and the absorption of the colour:
at the newest colour these are the pentagon and Kelly's lemma at the head, and an older colour is
reached by the transpositions, whose naturality is assumed.

## Main results

* `Push.Forest.isCompatible_merge_act`, `Push.Forest.isCompatible_absorb_act`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicategoricalCoherence BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom}

/-- The associativity of pants at the slots goes along the action of a colour to its merge. -/
theorem isCompatible_merge_act (hP : ∀ q, HeadPentagon α (slots a q))
    (ht : ∀ q, (ColourMap.transpose (m := m) q).IsNatural α l) : ∀ (q : ℕ) (c : Fin q),
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (merge m α q c))
        (merge m α q c))
      (BicatSquare.paste (pantsHeadNat m (act m q c)) (merge m α q c))
      (pantsAssoc α (slots a q)) (merge m α q c)
  | 0, c => c.elim0
  | q + 1, c => by
    induction c using Fin.cases with
    | zero => exact hP q
    | succ c =>
      have h₀ : BicatSquare.IsCompatible
          (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsSwap m (slots a q)))
            (pantsSwap m (slots a q)))
          (BicatSquare.paste (pantsHeadNat m (swapHead a a (slots a q)))
            (pantsSwap m (slots a q)))
          (pantsAssoc α (slots a (q + 1))) (merge m α (q + 2) (Fin.succ 0)) := (ht q).merge 0
      have h := h₀.comp (isCompatible_carriesComp
        (pantsSwap_natural (act m q c) m) (isCompatible_shift (isCompatible_merge_act hP ht q c)))
      rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at h
      change BicatSquare.IsCompatible
        (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a))
          ((pantsSwap m (slots a q)).comp (merge m α q c).shift))
          ((pantsSwap m (slots a q)).comp (merge m α q c).shift))
        (BicatSquare.paste (pantsHeadNat m (swapHead a a (slots a q) ≫ tensorHom (𝟙 a) _))
          ((pantsSwap m (slots a q)).comp (merge m α q c).shift))
        (pantsAssoc α (slots a (q + 1))) (merge m α (q + 1) c.succ)
      rw [tensor_carriesComp, pantsHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides,
        BicatSquare.paste_changeSides]
      exact h.changeSides _ _

/-- The left unit of the pants at the slots goes along the action of a colour to its
absorption. -/
theorem isCompatible_absorb_act {r : tensorHom (𝟙 a) i ≫ m ≅ (rightUnitor a).inv}
    (hP : ∀ q, HeadPentagon α (slots a q)) (hT : ∀ q, HeadTriangle α l r (slots a q))
    (ht : ∀ q, (ColourMap.transpose (m := m) q).IsNatural α l) : ∀ (q : ℕ) (c : Fin q),
    BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i (act m q c)) (merge m α q c))
      (BicatSquare.id (act m q c)) (pantsLeftUnit l (slots a q)) (absorb m l q c)
  | 0, c => c.elim0
  | q + 1, c => by
    induction c using Fin.cases with
    | zero => exact pantsAssoc_leftUnit (hP q) (hT q) (hT (q + 1))
    | succ c =>
      have hs : BicatSquare.IsCompatible
          (BicatSquare.paste (cupHeadNat i (tensorHom (𝟙 a) (act m q c)))
            (merge m α q c).shift)
          (BicatSquare.id (tensorHom (𝟙 a) (act m q c)))
          (absorb m l (q + 2) (Fin.succ 0)) (absorb m l (q + 1) c.succ) := by
        have h := ((cupSwap_natural i (act m q c)).pasteRight
          (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (merge m α q c)))
        exact (isCompatible_paste_assoc _ _ _).symm.trans (h.trans
          ((isCompatible_compTensorLeft _ _ _).trans
            (((isCompatible_refl _).tensor (isCompatible_absorb_act hP hT ht q c)).trans
              (isCompatible_tensor_id _ _))))
      have h₀ : BicatSquare.IsCompatible
          (BicatSquare.paste (cupHeadNat i (swapHead a a (slots a q))) (pantsSwap m (slots a q)))
          (BicatSquare.id (swapHead a a (slots a q))) (pantsLeftUnit l (slots a (q + 1)))
          (absorb m l (q + 2) (Fin.succ 0)) := (ht q).absorb 0
      have h := h₀.comp hs
      rw [← BicatSquare.comp_paste, BicatSquare.id_comp] at h
      change BicatSquare.IsCompatible
        (BicatSquare.paste (cupHeadNat i (swapHead a a (slots a q) ≫ tensorHom (𝟙 a) _))
          ((pantsSwap m (slots a q)).comp (merge m α q c).shift))
        (BicatSquare.id (swapHead a a (slots a q) ≫ tensorHom (𝟙 a) _))
        (pantsLeftUnit l (slots a (q + 1))) (absorb m l (q + 1) c.succ)
      rw [cupHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides,
        BicatSquare.changeSides_refl]
      exact h

end BordismPresentation.Push.Forest
