/-
Arguments of ratios to two moving centres.
-/
import Canon.Lemmas.Topology.LogChange
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan

/-!
# How far two centres are turned

A point of the sphere seen from two centres of the plane has a ratio, `1` at infinity.  For a path
between circles about the centres that is moved with them, the change of the argument of the ratio
tells how far the ends are turned about their centres.  As long as the real parts of the
differences keep their signs, all arguments are arctangents of slopes.

## Main definitions

* `Canon.CraneYetter.centreRatio`: the ratio;
* `Canon.CraneYetter.lineAngle`: the angle of the line through a vector that is not vertical.

## Main results

* `Canon.CraneYetter.centreRatio_square`: the changes around a square;
* `Canon.CraneYetter.im_logChange_centreRatio`: the change along a path in a gap;
* `Canon.CraneYetter.im_logChange_passing`: a vector that turns past a half of the imaginary axis.
-/

open Set Filter Topology OnePoint Complex
open unitInterval
open scoped Real

noncomputable section

namespace Canon.CraneYetter

/-- The ratio of the vectors from two centres, `1` at infinity. -/
def centreRatio (a b : ℂ) : OnePoint ℂ → ℂ
  | ∞ => 1
  | (w : ℂ) => (w - a) / (w - b)

theorem centreRatio_coe (a b w : ℂ) : centreRatio a b (w : OnePoint ℂ) = (w - a) / (w - b) := rfl

theorem centreRatio_ne_zero {a b : ℂ} {p : OnePoint ℂ} (ha : p ≠ a) (hb : p ≠ b) :
    centreRatio a b p ≠ 0 := by
  induction p using OnePoint.rec
  · exact one_ne_zero
  · exact div_ne_zero (sub_ne_zero.2 fun e => ha (congrArg _ e))
      (sub_ne_zero.2 fun e => hb (congrArg _ e))

/-- The ratio is continuous off the second centre. -/
theorem continuous_centreRatio {T : Type*} [TopologicalSpace T] {a b : T → ℂ}
    {X : T → OnePoint ℂ} (ha : Continuous a) (hb : Continuous b) (hX : Continuous X)
    (h : ∀ t, X t ≠ b t) : Continuous fun t => centreRatio (a t) (b t) (X t) := by
  let D : OnePoint ℂ × ℂ → ℂ := fun q => q.1.elim 0 fun w => (w - q.2)⁻¹
  have key : ∀ q : OnePoint ℂ × ℂ, q.1 ≠ q.2 → ContinuousAt D q := by
    rintro ⟨p, c⟩ hpc
    induction p using OnePoint.rec with
    | coe w =>
      refine ((isOpenEmbedding_coe.prodMap IsOpenEmbedding.id).continuousAt_iff (x := (w, c))).1 ?_
      exact (continuousAt_fst.sub continuousAt_snd).inv₀
        (sub_ne_zero.2 fun e => hpc (congrArg _ e))
    | infty =>
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      have hV : ((↑) '' (Metric.closedBall (0 : ℂ) (‖c‖ + 1 + ε⁻¹))ᶜ ∪ {∞} : Set (OnePoint ℂ)) ∈
          𝓝 ∞ :=
        hasBasis_nhds_infty.mem_of_mem ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
      filter_upwards [prod_mem_nhds hV (Metric.ball_mem_nhds c one_pos)] with q hq
      obtain ⟨p, d⟩ := q
      induction p using OnePoint.rec with
      | infty => simpa [D] using hε
      | coe w =>
        rcases hq.1 with ⟨u, hu, e⟩ | e
        · rw [OnePoint.coe_injective e] at hu
          simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hu
          have hd : ‖d‖ ≤ ‖c‖ + 1 := by
            have := hq.2
            rw [mem_ball_iff_norm] at this
            linarith [norm_le_norm_add_norm_sub' d c]
          have := norm_sub_norm_le w d
          have hpos : 0 < ε⁻¹ := inv_pos.2 hε
          simp only [D, OnePoint.elim_some, OnePoint.elim_infty, dist_zero_right, norm_inv]
          rw [inv_lt_comm₀ (by linarith) hε]
          linarith
        · exact absurd e (OnePoint.coe_ne_infty w)
  have e : (fun t => centreRatio (a t) (b t) (X t)) =
      fun t => 1 + (b t - a t) * D (X t, b t) := by
    funext t
    have ht := h t
    revert ht
    generalize X t = p
    induction p using OnePoint.rec
    · intro; simp [centreRatio, D]
    · intro ht
      have : ∀ {w : ℂ}, (w : OnePoint ℂ) ≠ (b t : ℂ) → w - b t ≠ 0 := fun hw =>
        sub_ne_zero.2 fun e => hw (congrArg _ e)
      simp only [centreRatio, D, OnePoint.elim_some]
      field_simp [this ht]
      ring
  rw [e]
  exact continuous_const.add ((hb.sub ha).mul
    (continuous_iff_continuousAt.2 fun t =>
      ContinuousAt.comp (f := fun t => (X t, b t)) (key _ (h t)) (hX.prodMk hb).continuousAt))

/-- **The changes around a square**: a path from a circle about one centre to one about the other,
moved with the centres. -/
theorem centreRatio_square {a b ea eb : I → ℂ} {X : I × I → OnePoint ℂ} (ha : Continuous a)
    (hb : Continuous b) (hea : Continuous ea) (heb : Continuous eb) (hX : Continuous X)
    (hXa : ∀ p, X p ≠ a p.1) (hXb : ∀ p, X p ≠ b p.1) (h0 : ∀ t, X (t, 0) = ↑(a t + ea t))
    (h1 : ∀ t, X (t, 1) = ↑(b t + eb t)) :
    logChange (fun s => centreRatio (a 1) (b 1) (X (1, s))) + logChange ea + logChange eb =
      logChange (fun s => centreRatio (a 0) (b 0) (X (0, s))) +
        logChange (fun t => a t - b t + ea t) + logChange (fun t => b t - a t + eb t) := by
  set G : I × I → ℂ := fun q => centreRatio (a q.2) (b q.2) (X (q.2, q.1))
  have hG : Continuous G := continuous_centreRatio (ha.comp continuous_snd) (hb.comp continuous_snd)
    (hX.comp (continuous_snd.prodMk continuous_fst)) fun q => hXb _
  have hG0 : ∀ q, G q ≠ 0 := fun q => centreRatio_ne_zero (hXa _) (hXb _)
  have hl : ∀ t, a t - b t + ea t ≠ 0 := fun t e => hXb (t, 0) (by
    rw [h0, show a t + ea t = b t by linear_combination e])
  have hr : ∀ t, eb t ≠ 0 := fun t e => hXb (t, 1) (by rw [h1, e, add_zero])
  have e0 : ea = fun t => G (0, t) * (a t - b t + ea t) := funext fun t => by
    simp only [G, h0, centreRatio_coe]
    rw [show a t + ea t - b t = a t - b t + ea t by ring, div_mul_cancel₀ _ (hl t)]
    ring
  have e1 : (fun t => b t - a t + eb t) = fun t => G (1, t) * eb t := funext fun t => by
    simp only [G, h1, centreRatio_coe]
    rw [add_sub_cancel_left, div_mul_cancel₀ _ (hr t)]
    ring
  have hb' := logChange_boundary hG hG0
  have k0 : logChange ea =
      logChange (fun t => G (0, t)) + logChange fun t => a t - b t + ea t := by
    conv_lhs => rw [e0]
    exact logChange_mul (hG.comp (continuous_const.prodMk continuous_id)) (fun t => hG0 (0, t))
      ((ha.sub hb).add hea) hl
  have k1 : logChange (fun t => b t - a t + eb t) =
      logChange (fun t => G (1, t)) + logChange eb := by
    rw [e1]
    exact logChange_mul (hG.comp (continuous_const.prodMk continuous_id)) (fun t => hG0 (1, t))
      heb hr
  rw [k0, k1]
  linear_combination hb'.symm

/-- The angle, strictly between `-π / 2` and `π / 2`, of the line through a vector whose real part
is not zero.  A vertical vector gets the value `0`, which is not the angle of its line. -/
def lineAngle (z : ℂ) : ℝ := Real.arctan (z.im / z.re)

theorem lineAngle_neg (z : ℂ) : lineAngle (-z) = lineAngle z := by
  simp [lineAngle, neg_div_neg_eq]

theorem lineAngle_of_im_eq_zero {z : ℂ} (h : z.im = 0) : lineAngle z = 0 := by
  simp [lineAngle, h]

/-- A vector in its line. -/
theorem exists_eq_mul_exp_lineAngle {z : ℂ} (h : z.re ≠ 0) :
    ∃ r : ℝ, 0 < z.re * r ∧ z = r * exp (lineAngle z * Complex.I) := by
  have hN : 0 < √(1 + (z.im / z.re) ^ 2) := by positivity
  refine ⟨z.re * √(1 + (z.im / z.re) ^ 2), ?_, ?_⟩
  · rw [← mul_assoc]
    exact mul_pos (mul_self_pos.2 h) hN
  · apply Complex.ext <;>
      simp only [lineAngle, mul_re, mul_im, ofReal_re, ofReal_im, exp_ofReal_mul_I_re,
        exp_ofReal_mul_I_im, Real.cos_arctan, Real.sin_arctan, zero_mul, sub_zero, add_zero] <;>
      field_simp

theorem arg_pos_mul_exp {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo (-π) π) :
    ((r : ℂ) * exp (θ * Complex.I)).arg = θ ∧ (r : ℂ) * exp (θ * Complex.I) ∈ slitPlane := by
  have h : ((r : ℂ) * exp (θ * Complex.I)).arg = θ := by
    rw [exp_mul_I]
    exact arg_mul_cos_add_sin_mul_I hr ⟨hθ.1, hθ.2.le⟩
  exact ⟨h, mem_slitPlane_iff_arg.2 ⟨by rw [h]; exact hθ.2.ne,
    mul_ne_zero (ofReal_ne_zero.2 hr.ne') (exp_ne_zero _)⟩⟩

/-- While the real part keeps its sign the argument changes as the angle of the line. -/
theorem im_logChange_of_re_ne {γ : I → ℂ} (hc : Continuous γ) (h : ∀ s, (γ s).re ≠ 0) :
    (logChange γ).im = lineAngle (γ 1) - lineAngle (γ 0) := by
  have hsign : ∀ s, 0 < (γ 0).re * (γ s).re := fun s => by
    by_contra! hs
    have hs' : (γ 0).re * (γ s).re < 0 := hs.lt_of_ne (mul_ne_zero (h 0) (h s))
    rcases mul_neg_iff.1 hs' with ⟨p, q⟩ | ⟨p, q⟩
    · obtain ⟨u, hu⟩ := intermediate_value_univ s 0 (continuous_re.comp hc) ⟨q.le, p.le⟩
      exact h u hu
    · obtain ⟨u, hu⟩ := intermediate_value_univ 0 s (continuous_re.comp hc) ⟨p.le, q.le⟩
      exact h u hu
  set c : ℂ := (((γ 0).re : ℝ) : ℂ)
  have hval : ∀ s, (c * γ s).arg = lineAngle (γ s) ∧ c * γ s ∈ slitPlane := fun s => by
    obtain ⟨r, hr, e⟩ := exists_eq_mul_exp_lineAngle (h s)
    rw [show c * γ s = (((γ 0).re * r : ℝ) : ℂ) * exp (lineAngle (γ s) * Complex.I) by
      conv_lhs => rw [e]
      push_cast [c]
      ring]
    refine arg_pos_mul_exp ?_ ⟨?_, ?_⟩
    · nlinarith [hsign s, hr, mul_self_pos.2 (h s)]
    all_goals
      unfold lineAngle
      linarith [Real.neg_pi_div_two_lt_arctan ((γ s).im / (γ s).re), Real.pi_pos,
        Real.arctan_lt_pi_div_two ((γ s).im / (γ s).re)]
  rw [← logChange_const_mul (ofReal_ne_zero.2 (h 0)) hc (fun s e => h s (by rw [e]; rfl)),
    logChange_of_mem_slitPlane (by fun_prop) fun s => (hval s).2, sub_im, log_im, log_im,
    (hval 1).1, (hval 0).1]

/-- Where the signs of the real parts from the centres have the product of that of `k`. -/
theorem arg_mul_ratio {k : ℝ} {u v : ℂ} (h : 0 < k * (u.re * v.re)) :
    ((k : ℂ) * (u / v)).arg = lineAngle u - lineAngle v ∧ (k : ℂ) * (u / v) ∈ slitPlane := by
  have hu : u.re ≠ 0 := fun e => by simp [e] at h
  have hv : v.re ≠ 0 := fun e => by simp [e] at h
  obtain ⟨r, hr, eu⟩ := exists_eq_mul_exp_lineAngle hu
  obtain ⟨r', hr', ev⟩ := exists_eq_mul_exp_lineAngle hv
  have hr0 : r' ≠ 0 := fun e => by simp [e] at hr'
  rw [show (k : ℂ) * (u / v) = ((k * (r / r') : ℝ) : ℂ) *
      exp (((lineAngle u - lineAngle v : ℝ) : ℂ) * Complex.I) by
    conv_lhs => rw [eu, ev]
    push_cast
    rw [sub_mul, exp_sub]
    field_simp]
  refine arg_pos_mul_exp ?_ ⟨?_, ?_⟩
  · have h1 : 0 < k * (r * r') := by
      nlinarith [mul_pos (mul_pos h hr) hr', mul_self_pos.2 (mul_ne_zero hu hv)]
    rw [show k * (r / r') = k * (r * r') / r' ^ 2 by field_simp]
    positivity
  all_goals
    unfold lineAngle
    linarith [Real.neg_pi_div_two_lt_arctan (u.im / u.re),
      Real.arctan_lt_pi_div_two (u.im / u.re),
      Real.neg_pi_div_two_lt_arctan (v.im / v.re), Real.arctan_lt_pi_div_two (v.im / v.re)]

/-- **Along a gap**: a path from the horizontal ends of two circles on which the signs from the
centres have the product of that of `k`. -/
theorem im_logChange_centreRatio {k : ℝ} {a b x y : ℂ} {X : I → OnePoint ℂ} (hX : Continuous X)
    (hgap : ∀ s, ∀ w : ℂ, X s = w → 0 < k * ((w - a).re * (w - b).re))
    (htop : ∀ s, X s = ∞ → 0 < k) (h0 : X 0 = ↑(a + x)) (h1 : X 1 = ↑(b + y)) (hx : x.im = 0)
    (hy : y.im = 0) :
    (logChange fun s => centreRatio a b (X s)).im =
      lineAngle (b - a + y) + lineAngle (a - b + x) := by
  have hne : ∀ s, X s ≠ a ∧ X s ≠ b := fun s => by
    constructor <;> intro e <;> simpa using hgap s _ e
  have hslit : ∀ s, (k : ℂ) * centreRatio a b (X s) ∈ slitPlane := fun s => by
    have hg := hgap s
    have ht := htop s
    revert hg ht
    generalize X s = p
    induction p using OnePoint.rec
    · intro _ ht; simpa [centreRatio, slitPlane] using ht rfl
    · intro hg _; exact (arg_mul_ratio (hg _ rfl)).2
  have hk : (k : ℂ) ≠ 0 := fun e => by simpa [e] using slitPlane_ne_zero (hslit 0)
  have hc := continuous_centreRatio (a := fun _ => a) (b := fun _ => b) continuous_const
    continuous_const hX fun s => (hne s).2
  rw [← logChange_const_mul hk hc fun s => centreRatio_ne_zero (hne s).1 (hne s).2,
    logChange_of_mem_slitPlane (γ := fun s => (k : ℂ) * centreRatio a b (X s))
      (continuous_const.mul hc) hslit, sub_im, log_im, log_im]
  simp only [h0, h1, centreRatio_coe]
  rw [(arg_mul_ratio (hgap 0 _ h0)).1, (arg_mul_ratio (hgap 1 _ h1)).1]
  simp only [add_sub_cancel_left, lineAngle_of_im_eq_zero hx, lineAngle_of_im_eq_zero hy]
  rw [show b + y - a = b - a + y by ring, show a + x - b = a - b + x by ring]
  ring

/-- **A vector that turns past the upper half of the imaginary axis**, from the left to the
right. -/
theorem im_logChange_passing {γ : I → ℂ} (hc : Continuous γ) (h0 : (γ 0).re < 0)
    (h1 : 0 < (γ 1).re) (h : ∀ s, (γ s).re ≠ 0 ∨ 0 < (γ s).im) :
    (logChange γ).im = lineAngle (γ 1) - lineAngle (γ 0) - π := by
  have hslit : ∀ s, -Complex.I * γ s ∈ slitPlane := fun s => by
    rw [mem_slitPlane_iff]
    rcases h s with e | e
    · exact .inr (by simpa using e)
    · exact .inl (by simpa using e)
  have hexp : ∀ θ : ℝ, -Complex.I * exp (θ * Complex.I) =
      exp (((θ - π / 2 : ℝ) : ℂ) * Complex.I) := fun θ => by
    rw [show (((θ - π / 2 : ℝ) : ℂ) * Complex.I) =
        θ * Complex.I + (-(π / 2 * Complex.I)) by push_cast; ring, exp_add, exp_neg,
      exp_pi_div_two_mul_I, inv_I]
    ring
  have a1 : (-Complex.I * γ 1).arg = lineAngle (γ 1) - π / 2 := by
    obtain ⟨r, hr, e⟩ := exists_eq_mul_exp_lineAngle h1.ne'
    conv_lhs => rw [e, mul_left_comm, hexp]
    refine (arg_pos_mul_exp (pos_of_mul_pos_right hr h1.le) ⟨?_, ?_⟩).1 <;>
    · unfold lineAngle
      linarith [Real.neg_pi_div_two_lt_arctan ((γ 1).im / (γ 1).re),
        Real.arctan_lt_pi_div_two ((γ 1).im / (γ 1).re)]
  have a0 : (-Complex.I * γ 0).arg = lineAngle (γ 0) + π / 2 := by
    obtain ⟨r, hr, e⟩ := exists_eq_mul_exp_lineAngle h0.ne
    conv_lhs => rw [e, mul_left_comm, hexp]
    rw [show (((lineAngle (γ 0) - π / 2 : ℝ) : ℂ) * Complex.I) =
      ((lineAngle (γ 0) + π / 2 : ℝ) : ℂ) * Complex.I - π * Complex.I by push_cast; ring, exp_sub,
      exp_pi_mul_I,
      div_neg, div_one, mul_neg, ← neg_mul, ← ofReal_neg]
    refine (arg_pos_mul_exp (by nlinarith) ⟨?_, ?_⟩).1 <;>
    · unfold lineAngle
      linarith [Real.neg_pi_div_two_lt_arctan ((γ 0).im / (γ 0).re),
        Real.arctan_lt_pi_div_two ((γ 0).im / (γ 0).re)]
  rw [← logChange_const_mul (neg_ne_zero.2 Complex.I_ne_zero) hc fun s e => by simpa [e] using h s,
    logChange_of_mem_slitPlane (γ := fun s => -Complex.I * γ s) (continuous_const.mul hc) hslit,
    sub_im, log_im, log_im, a0, a1]
  ring

end Canon.CraneYetter

end
