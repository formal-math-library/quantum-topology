/-
Odd powers of the absolute value, times a power, are not smooth at zero.
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.Real

/-!
# Odd powers of the absolute value

The function `x ↦ x ^ k * |x| ^ (2 * m + 1)` on the real line has `k + 2 * m` continuous
derivatives and no more: its next derivative is a positive constant on the right of zero and the
opposite constant on the left.

* `Real.not_contDiffAt_pow_mul_abs_pow`: it is not smooth at zero.
* `Real.not_eventually_sq_eq`: no smooth function has the square of `x + x * |x| ^ (2 * m + 1)`.
-/

open Filter Set Topology
open scoped ContDiff Nat

namespace Real

/-- A power times an odd power of the absolute value is not smooth at zero. -/
theorem not_contDiffAt_pow_mul_abs_pow (k m : ℕ) :
    ¬ ContDiffAt ℝ ∞ (fun x : ℝ => x ^ k * |x| ^ (2 * m + 1)) 0 := by
  intro h
  set f : ℝ → ℝ := fun x => x ^ k * |x| ^ (2 * m + 1)
  set n := k + (2 * m + 1)
  have hpow : ∀ x : ℝ, iteratedDeriv n (fun y : ℝ => y ^ n) x = n ! := fun x => by
    simp [Nat.descFactorial_self]
  have hc : ContinuousAt (iteratedDeriv n f) 0 := by
    have hi : ContDiffAt ℝ 0 (iteratedFDeriv ℝ n f) 0 :=
      h.iteratedFDeriv_right (by rw [zero_add]; exact mod_cast le_top)
    exact hi.continuousAt.eval_const _
  have hr : ∀ᶠ x in 𝓝[>] (0 : ℝ), iteratedDeriv n f x = n ! := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← hpow x]
    refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [show f y = y ^ k * |y| ^ (2 * m + 1) from rfl, abs_of_pos hy, ← pow_add]
  have hl : ∀ᶠ x in 𝓝[<] (0 : ℝ), iteratedDeriv n f x = -n ! := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [← hpow x, ← iteratedDeriv_fun_neg]
    refine Filter.EventuallyEq.iteratedDeriv_eq n ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    rw [show f y = y ^ k * |y| ^ (2 * m + 1) from rfl, abs_of_neg hy, Odd.neg_pow ⟨m, rfl⟩,
      mul_neg, ← pow_add]
  have h1 := tendsto_nhds_unique ((hc.mono_left nhdsWithin_le_nhds).congr' hr) tendsto_const_nhds
  have h2 := tendsto_nhds_unique ((hc.mono_left nhdsWithin_le_nhds).congr' hl) tendsto_const_nhds
  have h3 : (0 : ℝ) < n ! := by positivity
  linarith

/-- No function that is smooth at zero has the square of `x + x * |x| ^ (2 * m + 1)` near zero:
neither this function nor its absolute value is smooth there. -/
theorem not_eventually_sq_eq (m : ℕ) {u : ℝ → ℝ} (hu : ContDiffAt ℝ ∞ u 0) :
    ¬ ∀ᶠ x in 𝓝 0, u x ^ 2 = (x + x * |x| ^ (2 * m + 1)) ^ 2 := by
  intro h
  set w : ℝ → ℝ := fun x => x + x * |x| ^ (2 * m + 1)
  have hw0 : ∀ x, x ≠ 0 → w x ≠ 0 := fun x hx => by
    rw [show w x = x * (1 + |x| ^ (2 * m + 1)) by simp only [w]; ring]
    exact mul_ne_zero hx (by positivity)
  have hw : Continuous w := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h.and
    (((hu.of_le (m := 1) (mod_cast le_top)).eventually (by simp)).mono fun x hx =>
      hx.continuousAt))
  have key : ∀ s : Set ℝ, IsPreconnected s → s ⊆ Metric.ball 0 ε → (∀ x ∈ s, x ≠ 0) →
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ ∀ x ∈ s, a * u x = w x := fun s hs hb h0 => by
    rcases hs.eq_or_eq_neg_of_sq_eq (fun x hx => (hball x (hb hx)).2.continuousWithinAt)
      hw.continuousOn (fun x hx => (hball x (hb hx)).1) fun {x} hx => hw0 x (h0 x hx) with e | e
    · exact ⟨1, Or.inl rfl, fun x hx => by rw [e hx, one_mul]⟩
    · exact ⟨-1, Or.inr rfl, fun x hx => by rw [e hx, Pi.neg_apply, neg_one_mul, neg_neg]⟩
  obtain ⟨a, ha, hr⟩ := key (Ioo 0 ε) isPreconnected_Ioo
    (fun x hx => by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    fun x hx => hx.1.ne'
  obtain ⟨b, hb, hl⟩ := key (Ioo (-ε) 0) isPreconnected_Ioo
    (fun x hx => by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    fun x hx => hx.2.ne
  have h0 : u 0 = 0 := by simpa using (hball 0 (Metric.mem_ball_self hε)).1
  have hs : ContDiffAt ℝ ∞ (fun x => a * u x) 0 := contDiffAt_const.mul hu
  by_cases hab : a = b
  · refine not_contDiffAt_pow_mul_abs_pow 1 m ((hs.sub contDiffAt_id).congr_of_eventuallyEq ?_)
    filter_upwards [Metric.ball_mem_nhds 0 hε] with x hx
    rw [Real.ball_eq_Ioo] at hx
    have : a * u x = w x := by
      rcases lt_trichotomy x 0 with hx0 | rfl | hx0
      · rw [hab]; exact hl x ⟨by linarith [hx.1], hx0⟩
      · simp [h0, w]
      · exact hr x ⟨hx0, by linarith [hx.2]⟩
    simp [this, w]
  · have hba : b = -a := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
    refine not_contDiffAt_pow_mul_abs_pow 0 0
      ((hs.sub (contDiffAt_id.pow (2 * m + 2))).congr_of_eventuallyEq ?_)
    filter_upwards [Metric.ball_mem_nhds 0 hε] with x hx
    rw [Real.ball_eq_Ioo] at hx
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · have := hl x ⟨by linarith [hx.1], hx0⟩
      simp only [w, hba, abs_of_neg hx0, Odd.neg_pow ⟨m, rfl⟩] at this
      simp only [abs_of_neg hx0, id]
      linear_combination this
    · simp [h0]
    · have := hr x ⟨hx0, by linarith [hx.2]⟩
      simp only [w, abs_of_pos hx0] at this
      simp only [abs_of_pos hx0, id]
      linear_combination -this

end Real
