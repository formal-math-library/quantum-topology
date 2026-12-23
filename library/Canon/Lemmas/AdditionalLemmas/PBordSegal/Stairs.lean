import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.StrandProfile

/-!
# Smooth stairs

A smooth function on the line that is constant on finitely many disjoint intervals, with given
increasing values, and rises strictly between them.

## Main definitions

* `AdditionalLemmas.PBordSegal.stairs u w p`: the stairs with the value `p c` on `[u c, w c]`.

## Main results

* `AdditionalLemmas.PBordSegal.stairs_eq`: the values on the intervals.
* `AdditionalLemmas.PBordSegal.deriv_stairs_pos`: the stairs rise strictly between the intervals.
* `AdditionalLemmas.PBordSegal.contDiff_stairs`: they depend smoothly on all parameters.
-/

open Set

noncomputable section

namespace AdditionalLemmas.PBordSegal

variable {k : ℕ} {u w p : Fin (k + 1) → ℝ} {x : ℝ}

/-- The **smooth stairs** with the steps `[u c, w c]` at the heights `p c`: from the end `w c` of a
step to the beginning of the next one they rise by a smooth transition. -/
def stairs (u w p : Fin (k + 1) → ℝ) (x : ℝ) : ℝ :=
  p 0 + ∑ c : Fin k, (p c.succ - p c.castSucc) *
    Real.smoothTransition ((x - w c.castSucc) / (u c.succ - w c.castSucc))

/-- The differences of neighbouring values up to `c` add up to the difference of the ends. -/
theorem sum_sub_ite (p : Fin (k + 1) → ℝ) (c : Fin (k + 1)) :
    ∑ i : Fin k, (if i.castSucc < c then p i.succ - p i.castSucc else 0) = p c - p 0 := by
  induction c using Fin.induction with
  | zero => simp
  | succ c ih =>
    have h : ∀ i : Fin k, (if i.castSucc < c.succ then p i.succ - p i.castSucc else 0) =
        (if i.castSucc < c.castSucc then p i.succ - p i.castSucc else 0) +
          if i = c then p i.succ - p i.castSucc else 0 := fun i => by
      rcases lt_trichotomy i c with h | rfl | h
      · simp [Fin.castSucc_lt_succ_iff, h, h.le, h.ne]
      · simp
      · simp [Fin.castSucc_lt_succ_iff, h.not_ge, h.ne', h.not_gt]
    simp only [h, Finset.sum_add_distrib, ih, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring

section Steps

variable (hu : ∀ c, u c ≤ w c) (hw : ∀ c : Fin k, w c.castSucc < u c.succ)

include hu hw

/-- The ends of the steps increase. -/
theorem monotone_ends : Monotone w :=
  Fin.monotone_iff_le_succ.2 fun c => (hw c).le.trans (hu c.succ)

/-- The beginnings of the steps increase. -/
theorem monotone_beginnings : Monotone u :=
  Fin.monotone_iff_le_succ.2 fun c => (hu c.castSucc).trans (hw c).le

/-- On the step `[u c, w c]` the stairs have the value `p c`. -/
theorem stairs_eq {c : Fin (k + 1)} (hx : x ∈ Icc (u c) (w c)) : stairs u w p x = p c := by
  have h : ∀ i : Fin k, (p i.succ - p i.castSucc) *
      Real.smoothTransition ((x - w i.castSucc) / (u i.succ - w i.castSucc)) =
        if i.castSucc < c then p i.succ - p i.castSucc else 0 := fun i => by
    have hi := sub_pos.2 (hw i)
    split_ifs with hc
    · rw [Real.smoothTransition.one_of_one_le, mul_one]
      rw [one_le_div hi]
      linarith [monotone_beginnings hu hw (Fin.castSucc_lt_iff_succ_le.1 hc), hx.1]
    · rw [Real.smoothTransition.zero_of_nonpos, mul_zero]
      exact div_nonpos_of_nonpos_of_nonneg
        (by linarith [monotone_ends hu hw (not_lt.1 hc), hx.2]) hi.le
  rw [stairs, Finset.sum_congr rfl fun i _ => h i, sum_sub_ite]
  ring

end Steps

/-- A point between the first and the last step that lies on no step lies in a gap. -/
theorem exists_gap (h₀ : u 0 ≤ x) (h₁ : x ≤ w (Fin.last k)) (hx : ∀ c, x ∉ Icc (u c) (w c)) :
    ∃ c : Fin k, x ∈ Ioo (w c.castSucc) (u c.succ) := by
  have key : ∀ c : Fin (k + 1), x < u c → ∃ c : Fin k, x ∈ Ioo (w c.castSucc) (u c.succ) := by
    intro c
    induction c using Fin.induction with
    | zero => exact fun h => absurd h h₀.not_gt
    | succ c ih =>
      intro h
      rcases lt_or_ge x (u c.castSucc) with hc | hc
      · exact ih hc
      · exact ⟨c, not_le.1 fun h' => hx _ ⟨hc, h'⟩, h⟩
  exact key (Fin.last k) (not_le.1 fun h => hx _ ⟨h, h₁⟩)

/-- The slope of the stairs. -/
theorem hasDerivAt_stairs (u w p : Fin (k + 1) → ℝ) (x : ℝ) :
    HasDerivAt (stairs u w p) (∑ c : Fin k, (p c.succ - p c.castSucc) *
      (deriv Real.smoothTransition ((x - w c.castSucc) / (u c.succ - w c.castSucc)) /
        (u c.succ - w c.castSucc))) x := by
  have h : ∀ c : Fin k, HasDerivAt (fun x => Real.smoothTransition
      ((x - w c.castSucc) / (u c.succ - w c.castSucc)))
      (deriv Real.smoothTransition ((x - w c.castSucc) / (u c.succ - w c.castSucc)) /
        (u c.succ - w c.castSucc)) x := fun c => by
    have h := ((hasDerivAt_id' x).sub_const (w c.castSucc)).div_const (u c.succ - w c.castSucc)
    have hθ := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      ((x - w c.castSucc) / (u c.succ - w c.castSucc))).hasDerivAt
    exact (hθ.comp x h).congr_deriv (mul_one_div _ _)
  exact (HasDerivAt.fun_sum fun c _ => (h c).const_mul _).const_add _

section Rise

variable (hw : ∀ c : Fin k, w c.castSucc < u c.succ)

include hw

/-- Stairs with increasing values never fall. -/
theorem deriv_stairs_nonneg (hp : Monotone p) (x : ℝ) : 0 ≤ deriv (stairs u w p) x := by
  rw [(hasDerivAt_stairs u w p x).deriv]
  exact Finset.sum_nonneg fun c _ => mul_nonneg (sub_nonneg.2 (hp c.castSucc_le_succ))
    (div_nonneg Real.smoothTransition.monotone.deriv_nonneg (sub_pos.2 (hw c)).le)

/-- **In the gaps the stairs rise strictly.** -/
theorem deriv_stairs_pos (hp : StrictMono p) {c : Fin k}
    (hx : x ∈ Ioo (w c.castSucc) (u c.succ)) : 0 < deriv (stairs u w p) x := by
  rw [(hasDerivAt_stairs u w p x).deriv]
  have h := sub_pos.2 (hw c)
  refine Finset.sum_pos' (fun c _ => mul_nonneg (sub_nonneg.2 (hp.monotone c.castSucc_le_succ))
    (div_nonneg Real.smoothTransition.monotone.deriv_nonneg (sub_pos.2 (hw c)).le))
    ⟨c, Finset.mem_univ c, mul_pos (sub_pos.2 (hp c.castSucc_lt_succ)) (div_pos ?_ h)⟩
  exact FloerTheory.BorderedUniqueness.Lower.deriv_smoothTransition_pos
    (div_pos (sub_pos.2 hx.1) h) ((div_lt_one h).2 (sub_lt_sub_right hx.2 _))

end Rise

/-- The stairs stay between the first and the last value. -/
theorem stairs_mem_Icc (hp : Monotone p) (x : ℝ) : stairs u w p x ∈ Icc (p 0) (p (Fin.last k)) := by
  have h := sum_sub_ite p (Fin.last k)
  simp only [Fin.castSucc_lt_last, if_true] at h
  have h0 : ∀ c : Fin k, 0 ≤ p c.succ - p c.castSucc := fun c =>
    sub_nonneg.2 (hp c.castSucc_le_succ)
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun c _ =>
    mul_nonneg (h0 c) (Real.smoothTransition.nonneg _)), ?_⟩
  have := Finset.sum_le_sum fun (c : Fin k) (_ : c ∈ Finset.univ) =>
    mul_le_of_le_one_right (h0 c) (Real.smoothTransition.le_one
      ((x - w c.castSucc) / (u c.succ - w c.castSucc)))
  rw [stairs]
  linarith

/-- **The stairs depend smoothly on all parameters** as long as the gaps are open. -/
theorem contDiff_stairs {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {n : ℕ∞}
    {u w p : Fin (k + 1) → S → ℝ} {f : S → ℝ} (hu : ∀ c, ContDiff ℝ n (u c))
    (hw : ∀ c, ContDiff ℝ n (w c)) (hp : ∀ c, ContDiff ℝ n (p c)) (hf : ContDiff ℝ n f)
    (h : ∀ (c : Fin k) (s : S), u c.succ s - w c.castSucc s ≠ 0) :
    ContDiff ℝ n fun s => stairs (u · s) (w · s) (p · s) (f s) :=
  (hp 0).add (ContDiff.sum fun c _ => ((hp _).sub (hp _)).mul (Real.smoothTransition.contDiff.comp
    ((hf.sub (hw _)).div ((hu _).sub (hw _)) (h c))))

end AdditionalLemmas.PBordSegal
