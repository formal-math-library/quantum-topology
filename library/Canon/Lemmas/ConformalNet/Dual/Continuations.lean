/-
Continuations of embeddings of bicoloured intervals, and embeddings into the standard interval.
-/
import Canon.ConformalNet.Fusion
import Canon.Lemmas.ConformalNet.Dual.Padded
import Canon.Lemmas.Port.Analysis.IncreasingSqueeze

/-!
# Continuations of embeddings

An embedding of bicoloured intervals continues to the left and to the right parts: it is the
padded embedding, restricted. Every bicoloured interval embeds into each one that holds `[-1, 1]`,
by a squeeze that leaves a neighbourhood of the colour change alone.

## Main results

* `ConformalNet.BiInterval.Emb.exists_isLeftContinuation`,
  `ConformalNet.BiInterval.Emb.exists_isRightContinuation`: the continuations.
* `ConformalNet.BiInterval.nonempty_emb`: the embeddings into a large interval.
-/

open Set
open scoped ContDiff NNReal

noncomputable section

namespace ConformalNet.BiInterval

variable {I J : BiInterval}

/-- **Every embedding continues to the left parts.** -/
theorem Emb.exists_isLeftContinuation (f : Emb I J) :
    ∃ f' : Emb I.leftPart J.leftPart, IsLeftContinuation f f' := by
  have hb : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
  let e : Emb I.leftPart (J.pad 0 (1 / 3)) := (f.pad 0 (1 / 3)).comp
    (Emb.incl (show I.lo - ((0 : ℝ≥0) : ℝ) ≤ I.lo by simp)
      (show (1 / 3 : ℝ) ≤ I.hi + ((1 / 3 : ℝ≥0) : ℝ) by linarith [I.hi_pos]))
  have hneg : ∀ (x : I.leftPart.toInterval.carrier) (hx : (x : ℝ) ≤ 0),
      (e.toFun x : ℝ) = f.toFun ⟨x, x.2.1, hx.trans I.hi_pos.le⟩ := fun x hx => by
    refine (Emb.pad_apply_nonpos f _ ⟨x, x.2.1, hx.trans I.hi_pos.le⟩ hx ?_).trans (sub_zero _)
    exact (sub_zero (x : ℝ)).symm
  have hpos : ∀ x : I.leftPart.toInterval.carrier, 0 ≤ (x : ℝ) → (e.toFun x : ℝ) = x :=
    fun x hx => Emb.pad_apply_mid f _ (le_of_eq_of_le neg_zero hx) (x.2.2.trans_eq hb.symm)
  have hm : ∀ x, (e.toFun x : ℝ) ∈ J.leftPart.toInterval.carrier := fun x => by
    refine ⟨(sub_zero J.lo).ge.trans (e.toFun x).2.1, ?_⟩
    rcases lt_or_ge (x : ℝ) 0 with hx | hx
    · exact (e.apply_neg hx).le.trans (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    · exact (hpos x hx).trans_le x.2.2
  refine ⟨⟨⟨fun x => ⟨_, hm x⟩, e.exists_extension⟩, e.eq_self_near⟩, fun x => ⟨hpos x, ?_⟩⟩
  intro y hy h0
  exact (hneg x (hy ▸ h0)).trans (congrArg (fun u => (f.toFun u : ℝ)) (Subtype.ext hy.symm))

/-- **Every embedding continues to the right parts.** -/
theorem Emb.exists_isRightContinuation (f : Emb I J) :
    ∃ f' : Emb I.rightPart J.rightPart, IsRightContinuation f f' := by
  have ha : ((1 / 3 : ℝ≥0) : ℝ) = 1 / 3 := by norm_num
  let e : Emb I.rightPart (J.pad (1 / 3) 0) := (f.pad (1 / 3) 0).comp
    (Emb.incl (show I.lo - ((1 / 3 : ℝ≥0) : ℝ) ≤ -(1 / 3) by linarith [I.lo_neg])
      (show I.hi ≤ I.hi + ((0 : ℝ≥0) : ℝ) by simp))
  have hpos : ∀ (x : I.rightPart.toInterval.carrier) (hx : 0 ≤ (x : ℝ)),
      (e.toFun x : ℝ) = f.toFun ⟨x, I.lo_neg.le.trans hx, x.2.2⟩ := fun x hx => by
    refine (Emb.pad_apply_nonneg f _ ⟨x, I.lo_neg.le.trans hx, x.2.2⟩ hx ?_).trans (add_zero _)
    exact (add_zero (x : ℝ)).symm
  have hneg : ∀ x : I.rightPart.toInterval.carrier, (x : ℝ) ≤ 0 → (e.toFun x : ℝ) = x :=
    fun x hx => Emb.pad_apply_mid f _ ((congrArg Neg.neg ha).trans_le x.2.1) hx
  have hm : ∀ x, (e.toFun x : ℝ) ∈ J.rightPart.toInterval.carrier := fun x => by
    refine ⟨?_, (e.toFun x).2.2.trans_eq (add_zero J.hi)⟩
    rcases le_or_gt (x : ℝ) 0 with hx | hx
    · exact x.2.1.trans_eq (hneg x hx).symm
    · exact (show (-(1 / 3) : ℝ) ≤ 0 by norm_num).trans (e.apply_pos hx).le
  refine ⟨⟨⟨fun x => ⟨_, hm x⟩, e.exists_extension⟩, e.eq_self_near⟩, fun x => ⟨hneg x, ?_⟩⟩
  intro y hy h0
  exact (hpos x (hy ▸ h0)).trans (congrArg (fun u => (f.toFun u : ℝ)) (Subtype.ext hy.symm))

/-- **Every interval embeds into one that holds `[-1, 1]`.** -/
theorem nonempty_emb (I : BiInterval) {J : BiInterval} (h₁ : J.lo ≤ -1) (h₂ : 1 ≤ J.hi) :
    Nonempty (Emb I J) := by
  obtain ⟨g, hg, hd, hfix, hlt⟩ := Port.exists_bounded_squeeze (a := 1 / 2) (b := 1) (by norm_num)
  have hmono : StrictMono g := strictMono_of_deriv_pos hd
  let F : ℝ → ℝ := fun t => -g (-g t)
  have hF : ∀ t, deriv F t ≠ 0 := fun t => by
    have h₀ : ∀ s, HasDerivAt g (deriv g s) s := fun s =>
      ((hg.differentiable (by simp)) s).hasDerivAt
    have h := ((h₀ (-g t)).comp t (h₀ t).fun_neg).fun_neg
    rw [show deriv F t = _ from h.deriv]
    simp only [mul_neg, neg_neg]
    exact (mul_pos (hd _) (hd _)).ne'
  have hm : ∀ t, F t ∈ Icc (-1 : ℝ) 1 := fun t => by
    refine ⟨neg_le_neg (hlt _).le, ?_⟩
    show -g (-g t) ≤ 1
    rcases le_or_gt (-g t) (1 / 2) with h | h
    · rw [hfix _ h, neg_neg]
      exact (hlt t).le
    · linarith [hmono.monotone h.le, hfix (1 / 2) le_rfl]
  refine ⟨⟨Interval.Emb.ofFun F (hg.comp hg.neg).neg (fun t _ => hF t)
    fun t _ => ⟨h₁.trans (hm t).1, (hm t).2.trans h₂⟩, 1 / 2, by norm_num, fun x hx => ?_⟩⟩
  obtain ⟨hl, hr⟩ := abs_lt.1 hx
  show -g (-g (x : ℝ)) = x
  rw [hfix (x : ℝ) hr.le, hfix _ (by linarith), neg_neg]

end ConformalNet.BiInterval
