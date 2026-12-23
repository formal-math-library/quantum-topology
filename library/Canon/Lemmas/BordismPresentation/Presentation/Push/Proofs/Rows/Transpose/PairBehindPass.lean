/-
A pair of an older colour carries the newest colour as it carries the slots behind it.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.CupPantsPass
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ActMap
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Behind
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares.Behind
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Transpose.CoevPants
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Transpose.PairBehind

/-!
# The newest colour past a pair of the older

Read as a pair behind the newest slot, a pair of the second colour carries the newest colour by
its square, given that transpositions and joins are natural.

## Main results

* `Push.Forest.respects_pairBehind_newest`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a}
  {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  (β : m ≅ braiding a a ≫ m) {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom}

/-- The merge of the second colour respects the passages of the newest by it. -/
theorem respects_merge_pass_newest {q : ℕ}
    (ht : (ColourMap.transpose (m := m) (q + 1)).IsNatural α l)
    (hj : (ColourMap.join α β q).IsNatural α l) :
    Respects (merge m α (q + 2) (Fin.succ 0))
      ((pass m α β (q + 2) 0 (Fin.succ 0)).shift.comp (pass m α β (q + 2) 0 (Fin.succ 0)))
      ((pantsCarries m (act m (q + 2) 0)).comp (pass m α β (q + 2) 0 (Fin.succ 0))) := by
  have hne : ((ColourMap.transpose m (q + 1)).comp (ColourMap.join α β q).behind).toFun
      (Fin.succ 0) ≠
      ((ColourMap.transpose m (q + 1)).comp (ColourMap.join α β q).behind).toFun 0 :=
    (Fin.succ_ne_zero (0 : Fin (q + 1))).symm
  have h := (ht.comp hj.behind).pass (Fin.succ 0) 0 (Fin.succ_ne_zero 0) hne
  have h₀ : (0 : Fin (q + 2)) ≠ Fin.succ 0 := (Fin.succ_ne_zero 0).symm
  change BicatSquare.IsCompatible
    (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a))
      ((pantsSwap m (slots a (q + 1))).comp (pantsAssoc α (slots a q)).shift))
      ((pantsSwapBack m (slots a (q + 1))).comp (pantsHeadNat m (pantsHead m (slots a q)))))
    (BicatSquare.paste
      ((pantsSwapBack m (slots a (q + 1))).comp (pantsHeadNat m (pantsHead m (slots a q)))).shift
      ((pantsSwap m (slots a (q + 1))).comp (pantsAssoc α (slots a q)).shift))
    (passDistinct m (q + 3) (Fin.succ (0 : Fin (q + 2))) 0 (Fin.succ_ne_zero 0))
    (passDistinct m (q + 2) 0 (Fin.succ 0) h₀) at h
  have e : passDistinct m (q + 2) 0 (Fin.succ 0) h₀ =
      (pantsSwapBack m (slots a (q + 1))).comp (pantsHeadNat m (act m (q + 1) 0)) := by
    rw [← pass_zero_succ α β (0 : Fin (q + 1)), pass, dif_neg h₀]
  rw [passDistinct_succ_zero, e] at h
  rw [pass_zero_succ]
  exact respects_of_isCompatible h

/-- **The newest colour past a pair of the second is its square at the pair behind it.** -/
theorem respects_pairBehind_newest {q : ℕ} (k : unit ⟶ tensorObj a a)
    (ht : (ColourMap.transpose (m := m) (q + 1)).IsNatural α l)
    (hj : (ColourMap.join α β q).IsNatural α l) :
    Respects (pairBehind m α k (0 : Fin (q + 1)))
      (pairCarries m α β k (Fin.succ 0) (Fin.succ 0) 0)
      (pantsHeadNat m (pairAct m k (0 : Fin (q + 1)) 0)) := by
  let p : tensorObj a (slots a (q + 2)) ⟶ slots a (q + 2) := act m (q + 2) 0
  let pc := pass m α β (q + 2) 0 (Fin.succ 0)
  let p₀ := pantsHead m (slots a q)
  let z := k ≫ m
  have h₁ : Respects (loopPadded m α k (Fin.succ (0 : Fin (q + 1))))
      (pairCarries m α β k (Fin.succ 0) (Fin.succ 0) 0) ((cupCarries z p).comp pc) :=
    ((respects_merge_pass_newest β ht hj).whiskerLeft _).trans
      ((respects_assoc _ _ _).symm.trans ((respects_coevPants k m p).whiskerRight pc))
  have e : pc = (pantsSwapBack m (slots a (q + 1))).comp (pantsHeadNat m p₀) := pass_zero_succ α β 0
  have h₂ : Respects (cupThenShift z p₀) ((cupCarries z p).comp pc)
      (pantsHeadNat m (cupHead z (slots a (q + 1)) ≫ p₀)) := by
    rw [e]
    exact (respects_assoc _ _ _).symm.trans
      (((respects_cupSwap_newest z m).whiskerRight _).trans (respects_pantsHeadNat_comp m _ _))
  refine (h₁.trans (h₂.trans ?_))
  exact pantsHeadNat_natural m (loopPadded m α k (0 : Fin (q + 1))).inv

end BordismPresentation.Push.Forest
