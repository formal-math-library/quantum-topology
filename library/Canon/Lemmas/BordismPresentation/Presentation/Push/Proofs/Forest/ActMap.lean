/-
The action of a colour commutes with the merges and absorptions of older colours.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.BraidSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Behind

/-!
# Acting by a colour is natural at older slots

The action of a colour carries an older colour by the passage of the two.  By the newest colour
this is the map joining the two newest colours, and an older one is reached by the transpositions,
behind which it is the same action.  So the merge and the absorption of a colour go along the
action of any colour, itself included, as soon as the joins and the transpositions are natural.

## Main results

* `Push.Forest.isCompatible_merge_pass`, `Push.Forest.isCompatible_absorb_pass`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicategoricalCoherence BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom} {β : m ≅ braiding a a ≫ m}

variable (α β) in
/-- The newest colour passes an older one by the inverse slide of the pants. -/
theorem pass_zero_succ {q : ℕ} (c : Fin q) :
    pass m α β (q + 1) 0 c.succ =
      (pantsSwapBack m (slots a q)).comp (pantsHeadNat m (act m q c)) := by
  rw [pass, dif_neg (Fin.succ_ne_zero c).symm, passDistinct, dif_neg (Fin.not_lt_zero _)]
  exact pantsCarries_flip m (act m q c)

variable (α β) in
/-- An older colour passes the newest by the slide of the pants. -/
theorem pass_succ_zero {q : ℕ} (c : Fin q) :
    pass m α β (q + 1) c.succ 0 = pantsCarries m (act m q c) := by
  rw [pass, dif_neg (Fin.succ_ne_zero c)]
  exact passDistinct_succ_zero m c _

/-- The merge of a colour goes along the action of any colour. -/
theorem isCompatible_merge_pass (ht : ∀ q, (ColourMap.transpose (m := m) q).IsNatural α l)
    (hj : ∀ q, (ColourMap.join α β q).IsNatural α l) : ∀ (q : ℕ) (x c : Fin q),
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pass m α β q x c))
        (pass m α β q x c))
      (BicatSquare.paste (pantsHeadNat m (act m q c)) (pass m α β q x c))
      (merge m α (q + 1) x.succ) (merge m α q x)
  | 0, x, _ => x.elim0
  | q + 1, x, c => by
    induction c using Fin.cases with
    | zero =>
      have h := (hj q).merge x.succ
      induction x using Fin.cases with
      | zero =>
        rw [show pass m α β (q + 1) 0 0 = passSelf m α β (q + 1) 0 from dif_pos rfl]
        exact h
      | succ y =>
        rw [pass_succ_zero α β y]
        exact h
    | succ c =>
      induction x using Fin.cases with
      | zero =>
        have h₀ : BicatSquare.IsCompatible
            (BicatSquare.paste
              (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pantsSwapBack m (slots a q)))
              (pantsSwapBack m (slots a q)))
            (BicatSquare.paste (pantsHeadNat m (swapHead a a (slots a q)))
              (pantsSwapBack m (slots a q)))
            (merge m α (q + 2) (Fin.succ 0)) (pantsAssoc α (slots a (q + 1))) :=
          (ht q).merge (Fin.succ 0)
        have h := h₀.comp (pantsAssoc_natural m α (act m q c))
        rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at h
        rw [pass_zero_succ α β c]
        change BicatSquare.IsCompatible
          (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a))
            ((pantsSwapBack m (slots a q)).comp (pantsHeadNat m (act m q c))))
            ((pantsSwapBack m (slots a q)).comp (pantsHeadNat m (act m q c))))
          (BicatSquare.paste (pantsHeadNat m (swapHead a a (slots a q) ≫ tensorHom (𝟙 a) _))
            ((pantsSwapBack m (slots a q)).comp (pantsHeadNat m (act m q c))))
          (merge m α (q + 2) (Fin.succ 0)) (pantsAssoc α (slots a q))
        rw [tensor_carriesComp, pantsHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides,
          BicatSquare.paste_changeSides]
        exact h.changeSides _ _
      | succ y =>
        have h₀ : BicatSquare.IsCompatible
            (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (swapCarries (act m q y)))
              (swapCarries (act m q y)))
            (BicatSquare.paste (pantsHeadNat m (swapHead a a (slots a q)))
              (swapCarries (act m q y)))
            (merge m α (q + 2) y.succ.succ) (merge m α (q + 2) y.succ.succ) :=
          (ht q).merge y.succ.succ
        have h := h₀.comp (isCompatible_carriesComp (pantsSwap_natural (act m q c) m)
          (isCompatible_shift (isCompatible_merge_pass ht hj q y c)))
        rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at h
        rw [pass_succ_succ]
        change BicatSquare.IsCompatible
          (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a))
            ((swapCarries (act m q y)).comp (pass m α β q y c).shift))
            ((swapCarries (act m q y)).comp (pass m α β q y c).shift))
          (BicatSquare.paste (pantsHeadNat m (swapHead a a (slots a q) ≫ tensorHom (𝟙 a) _))
            ((swapCarries (act m q y)).comp (pass m α β q y c).shift))
          (merge m α (q + 2) y.succ.succ) (merge m α (q + 1) y.succ)
        rw [tensor_carriesComp, pantsHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides,
          BicatSquare.paste_changeSides]
        exact h.changeSides _ _

/-- The absorption of a cup by a colour goes along the action of any colour. -/
theorem isCompatible_absorb_pass (ht : ∀ q, (ColourMap.transpose (m := m) q).IsNatural α l)
    (hj : ∀ q, (ColourMap.join α β q).IsNatural α l) : ∀ (q : ℕ) (x c : Fin q),
    BicatSquare.IsCompatible
      (BicatSquare.paste (cupHeadNat i (act m q c)) (pass m α β q x c))
      (BicatSquare.id (act m q c)) (absorb m l (q + 1) x.succ) (absorb m l q x)
  | 0, x, _ => x.elim0
  | q + 1, x, c => by
    induction c using Fin.cases with
    | zero =>
      have h := (hj q).absorb x.succ
      induction x using Fin.cases with
      | zero =>
        rw [show pass m α β (q + 1) 0 0 = passSelf m α β (q + 1) 0 from dif_pos rfl]
        exact h
      | succ y =>
        rw [pass_succ_zero α β y]
        exact h
    | succ c =>
      induction x using Fin.cases with
      | zero =>
        have h₀ : BicatSquare.IsCompatible
            (BicatSquare.paste (cupHeadNat i (swapHead a a (slots a q)))
              (pantsSwapBack m (slots a q)))
            (BicatSquare.id (swapHead a a (slots a q)))
            (absorb m l (q + 2) (Fin.succ 0)) (pantsLeftUnit l (slots a (q + 1))) :=
          (ht q).absorb (Fin.succ 0)
        have h := h₀.comp (pantsLeftUnit_natural (act m q c) l)
        rw [← BicatSquare.comp_paste, BicatSquare.id_comp] at h
        rw [pass_zero_succ α β c]
        change BicatSquare.IsCompatible
          (BicatSquare.paste (cupHeadNat i (swapHead a a (slots a q) ≫ tensorHom (𝟙 a) _))
            ((pantsSwapBack m (slots a q)).comp (pantsHeadNat m (act m q c))))
          (BicatSquare.id (swapHead a a (slots a q) ≫ tensorHom (𝟙 a) _))
          (absorb m l (q + 2) (Fin.succ 0)) (pantsLeftUnit l (slots a q))
        rw [cupHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides,
          BicatSquare.changeSides_refl]
        exact h
      | succ y =>
        have h₀ : BicatSquare.IsCompatible
            (BicatSquare.paste (cupHeadNat i (swapHead a a (slots a q))) (swapCarries (act m q y)))
            (BicatSquare.id (swapHead a a (slots a q)))
            (absorb m l (q + 2) y.succ.succ) (absorb m l (q + 2) y.succ.succ) :=
          (ht q).absorb y.succ.succ
        have hs : BicatSquare.IsCompatible
            (BicatSquare.paste (cupHeadNat i (tensorHom (𝟙 a) (act m q c)))
              (pass m α β q y c).shift)
            (BicatSquare.id (tensorHom (𝟙 a) (act m q c)))
            (absorb m l (q + 2) y.succ.succ) (absorb m l (q + 1) y.succ) := by
          have h := (cupSwap_natural i (act m q c)).pasteRight
            (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pass m α β q y c))
          exact (isCompatible_paste_assoc _ _ _).symm.trans (h.trans
            ((isCompatible_compTensorLeft _ _ _).trans
              (((isCompatible_refl _).tensor (isCompatible_absorb_pass ht hj q y c)).trans
                (isCompatible_tensor_id _ _))))
        have h := h₀.comp hs
        rw [← BicatSquare.comp_paste, BicatSquare.id_comp] at h
        rw [pass_succ_succ]
        change BicatSquare.IsCompatible
          (BicatSquare.paste (cupHeadNat i (swapHead a a (slots a q) ≫ tensorHom (𝟙 a) _))
            ((swapCarries (act m q y)).comp (pass m α β q y c).shift))
          (BicatSquare.id (swapHead a a (slots a q) ≫ tensorHom (𝟙 a) _))
          (absorb m l (q + 2) y.succ.succ) (absorb m l (q + 1) y.succ)
        rw [cupHeadNat_comp, Carries.comp, BicatSquare.paste_changeSides,
          BicatSquare.changeSides_refl]
        exact h

end BordismPresentation.Push.Forest
