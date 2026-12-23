/-
The curve along which the plane of a drawing is bent up to the top sheet of the handlebody.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Bending a plane upwards

The curve `(bendAlong t, bendUp h t)` of the plane runs along the first axis up to `t = 9/10` and
straight up from `t = 19/20` on.  In a thin strip about it the coordinates along the normal are
injective with positive Jacobian.

## Main definitions

* `DGGPR.StateSpace.Handlebody.bendAlong`, `DGGPR.StateSpace.Handlebody.bendUp`: the curve.
* `DGGPR.StateSpace.Handlebody.bendMap`: the coordinates along its normal.

## Main results

* `DGGPR.StateSpace.Handlebody.exists_bendWidth`: the width of the strip.
* `DGGPR.StateSpace.Handlebody.eq_of_bendMap_eq`,
  `DGGPR.StateSpace.Handlebody.bendJacobian_pos`.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace DGGPR.StateSpace.Handlebody

/-- The share of the upward direction at the time `t`. -/
def bendShare (t : ℝ) : ℝ := Real.smoothTransition (20 * t - 18)

theorem bendShare_of_le {t : ℝ} (h : t ≤ 9 / 10) : bendShare t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem bendShare_of_ge {t : ℝ} (h : 19 / 20 ≤ t) : bendShare t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem contDiff_bendShare : ContDiff ℝ ∞ bendShare :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

theorem deriv_bendShare_nonneg (t : ℝ) : 0 ≤ deriv bendShare t :=
  Monotone.deriv_nonneg (g := bendShare) fun _ _ h => Real.smoothTransition.monotone (by linarith)

theorem deriv_bendShare_eq_zero {t : ℝ} (h : t < 9 / 10 ∨ 19 / 20 < t) :
    deriv bendShare t = 0 := by
  rcases h with h | h
  · rw [(show bendShare =ᶠ[𝓝 t] fun _ => (0 : ℝ) from by
      filter_upwards [eventually_lt_nhds h] with s hs using bendShare_of_le hs.le).deriv_eq,
      deriv_const]
  · rw [(show bendShare =ᶠ[𝓝 t] fun _ => (1 : ℝ) from by
      filter_upwards [eventually_gt_nhds h] with s hs using bendShare_of_ge hs.le).deriv_eq,
      deriv_const]

/-- The first coordinate of the curve. -/
def bendAlong (t : ℝ) : ℝ := 6 * (t * (1 - bendShare t) + 19 / 20 * bendShare t) - 3

/-- The height of the curve. -/
def bendUp (h t : ℝ) : ℝ := h * ((t - 9 / 10) * bendShare t)

variable (h : ℝ)

theorem contDiff_bendAlong : ContDiff ℝ ∞ bendAlong :=
  (contDiff_const.mul ((contDiff_id.mul (contDiff_const.sub contDiff_bendShare)).add
    (contDiff_const.mul contDiff_bendShare))).sub contDiff_const

theorem contDiff_bendUp : ContDiff ℝ ∞ (bendUp h) :=
  contDiff_const.mul ((contDiff_id.sub contDiff_const).mul contDiff_bendShare)

theorem bendAlong_of_le {t : ℝ} (ht : t ≤ 9 / 10) : bendAlong t = 6 * t - 3 := by
  simp [bendAlong, bendShare_of_le ht]

theorem bendUp_of_le {t : ℝ} (ht : t ≤ 9 / 10) : bendUp h t = 0 := by
  simp [bendUp, bendShare_of_le ht]

theorem bendAlong_of_ge {t : ℝ} (ht : 19 / 20 ≤ t) : bendAlong t = 27 / 10 := by
  simp [bendAlong, bendShare_of_ge ht]
  norm_num

theorem bendUp_of_ge {t : ℝ} (ht : 19 / 20 ≤ t) : bendUp h t = h * (t - 9 / 10) := by
  simp [bendUp, bendShare_of_ge ht]

theorem hasDerivAt_bendShare (t : ℝ) : HasDerivAt bendShare (deriv bendShare t) t :=
  (contDiff_bendShare.differentiable (by simp) t).hasDerivAt

theorem deriv_bendAlong (t : ℝ) : deriv bendAlong t =
    6 * (1 - bendShare t + (19 / 20 - t) * deriv bendShare t) := by
  have hs := hasDerivAt_bendShare t
  have hd : HasDerivAt bendAlong _ t :=
    (((((hasDerivAt_id t).mul (hs.const_sub 1)).add (hs.const_mul (19 / 20 : ℝ))).const_mul
      (6 : ℝ)).sub_const (3 : ℝ))
  rw [hd.deriv]
  simp
  ring

theorem deriv_bendUp (t : ℝ) : deriv (bendUp h) t =
    h * (bendShare t + (t - 9 / 10) * deriv bendShare t) := by
  have hd : HasDerivAt (bendUp h) _ t :=
    (((hasDerivAt_id t).sub_const (9 / 10 : ℝ)).mul (hasDerivAt_bendShare t)).const_mul h
  rw [hd.deriv]
  simp

/-- The curve moves forward in the sum of its coordinates. -/
theorem bendSpeed_pos (hh : 0 < h) (t : ℝ) : 0 < deriv bendAlong t + deriv (bendUp h) t := by
  rw [deriv_bendAlong, deriv_bendUp]
  have h0 : 0 ≤ bendShare t := Real.smoothTransition.nonneg _
  have h1 : bendShare t ≤ 1 := Real.smoothTransition.le_one _
  have hd := deriv_bendShare_nonneg t
  have hm : 0 ≤ (6 * (19 / 20 - t) + h * (t - 9 / 10)) * deriv bendShare t := by
    by_cases hc : t < 9 / 10 ∨ 19 / 20 < t
    · simp [deriv_bendShare_eq_zero hc]
    · simp only [not_or, not_lt] at hc
      exact mul_nonneg (by nlinarith) hd
  have : 0 < 6 * (1 - bendShare t) + h * bendShare t := by
    rcases eq_or_lt_of_le h0 with e | e
    · rw [← e]; norm_num
    · nlinarith
  linarith

/-- The point at the offset `u` along the normal of the curve at the time `t`. -/
def bendMap (t u : ℝ) : ℝ × ℝ :=
  (bendAlong t - u * deriv (bendUp h) t, bendUp h t + u * deriv bendAlong t)

/-- The Jacobian of the coordinates along the normal. -/
def bendJacobian (t u : ℝ) : ℝ :=
  (deriv bendAlong t - u * deriv (deriv (bendUp h)) t) * deriv bendAlong t +
    (deriv (bendUp h) t + u * deriv (deriv bendAlong) t) * deriv (bendUp h) t

/-- The bound on the second derivatives that makes a strip of half width `u` regular. -/
def bendRegular (t u : ℝ) : Prop :=
  |u| * (|deriv (deriv (bendUp h)) t - deriv (deriv bendAlong) t| +
      |deriv (deriv bendAlong) t + deriv (deriv (bendUp h)) t|) <
    deriv bendAlong t + deriv (bendUp h) t

theorem continuous_deriv_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (deriv (deriv f)) :=
  ((contDiff_infty_iff_deriv.1 (contDiff_infty_iff_deriv.1 hf).2).2).continuous

theorem hasDerivAt_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  ((contDiff_infty_iff_deriv.1 hf).2.differentiable (by simp) t).hasDerivAt

/-- A thin strip is regular over the unit interval. -/
theorem exists_bendWidth (hh : 0 < h) :
    ∃ w > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, |u| ≤ w → bendRegular h t u := by
  let R : ℝ → ℝ := fun t => (|deriv (deriv (bendUp h)) t - deriv (deriv bendAlong) t| +
      |deriv (deriv bendAlong) t + deriv (deriv (bendUp h)) t|) /
        (deriv bendAlong t + deriv (bendUp h) t)
  have hB := continuous_deriv_deriv contDiff_bendAlong
  have hZ := continuous_deriv_deriv (contDiff_bendUp h)
  have hR : Continuous R :=
    ((hZ.sub hB).abs.add (hB.add hZ).abs).div
      ((contDiff_bendAlong.continuous_deriv (by simp)).add
        ((contDiff_bendUp h).continuous_deriv (by simp))) fun t => (bendSpeed_pos h hh t).ne'
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hR).bddAbove (α := ℝ)
  refine ⟨1 / (|M| + 1), by positivity, fun t ht u hu => ?_⟩
  have hP := bendSpeed_pos h hh t
  have h1 : R t ≤ |M| := (hM ⟨t, ht, rfl⟩).trans (le_abs_self M)
  rw [le_div_iff₀ (by positivity)] at hu
  rw [div_le_iff₀ hP] at h1
  show |u| * _ < _
  rcases eq_or_lt_of_le (abs_nonneg u) with e | e
  · rw [← e, zero_mul]; exact hP
  · nlinarith [mul_le_mul_of_nonneg_left h1 e.le, mul_pos e hP,
      mul_le_mul_of_nonneg_right hu hP.le]

/-- In a regular strip the Jacobian is positive. -/
theorem bendJacobian_pos {t u : ℝ} (hr : bendRegular h t u) : 0 < bendJacobian h t u := by
  simp only [bendRegular] at hr
  simp only [bendJacobian]
  set B := deriv bendAlong t
  set Z := deriv (bendUp h) t
  set B' := deriv (deriv bendAlong) t
  set Z' := deriv (deriv (bendUp h)) t
  set a := u * (Z' - B') with ha
  set b := u * (B' + Z') with hb
  have hab : |a| + |b| < B + Z := by rw [ha, hb, abs_mul, abs_mul, ← mul_add]; exact hr
  have e : 2 * ((B - u * Z') * B + (Z + u * B') * Z) =
      (B + Z) ^ 2 + (Z - B) ^ 2 + (Z - B) * b - (B + Z) * a := by
    rw [ha, hb]; ring
  have hP : 0 < B + Z := lt_of_le_of_lt (add_nonneg (abs_nonneg a) (abs_nonneg b)) hab
  have h1 : (B + Z) * a ≤ (B + Z) * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) hP.le
  have h3 : -((Z - B) * b) ≤ |Z - B| * |b| := by rw [← abs_mul]; exact neg_le_abs _
  have h4 : (B + Z) * |b| < (B + Z) * (B + Z - |a|) :=
    mul_lt_mul_of_pos_left (by linarith) hP
  have h5 : |b| * |b| ≤ (B + Z) * |b| :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg a]) (abs_nonneg b)
  nlinarith [sq_nonneg (|Z - B| - |b|), sq_abs (Z - B),
    mul_nonneg (abs_nonneg (Z - B)) (abs_nonneg b)]

/-- **The coordinates along the normal are injective in a regular strip.** -/
theorem eq_of_bendMap_eq {w : ℝ} (hw : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, |u| ≤ w → bendRegular h t u)
    {t₀ t₁ u₀ u₁ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (ht₁ : t₁ ∈ Icc (0 : ℝ) 1) (hu₀ : |u₀| ≤ w)
    (hu₁ : |u₁| ≤ w) (e : bendMap h t₀ u₀ = bendMap h t₁ u₁) : t₀ = t₁ ∧ u₀ = u₁ := by
  by_contra hne
  let a := t₁ - t₀
  let b := u₁ - u₀
  let f : ℝ → ℝ := fun s => a * ((bendMap h (t₀ + s * a) (u₀ + s * b)).1 +
      (bendMap h (t₀ + s * a) (u₀ + s * b)).2) +
    b * ((bendMap h (t₀ + s * a) (u₀ + s * b)).2 - (bendMap h (t₀ + s * a) (u₀ + s * b)).1)
  have hd : ∀ s, HasDerivAt f
      ((deriv bendAlong (t₀ + s * a) + deriv (bendUp h) (t₀ + s * a)) * (a ^ 2 + b ^ 2) +
        (u₀ + s * b) * a * (a * (deriv (deriv bendAlong) (t₀ + s * a) -
            deriv (deriv (bendUp h)) (t₀ + s * a)) +
          b * (deriv (deriv bendAlong) (t₀ + s * a) +
            deriv (deriv (bendUp h)) (t₀ + s * a)))) s := by
    intro s
    have hl : HasDerivAt (fun s => t₀ + s * a) a s := by
      simpa using ((hasDerivAt_id s).mul_const a).const_add t₀
    have hv : HasDerivAt (fun s => u₀ + s * b) b s := by
      simpa using ((hasDerivAt_id s).mul_const b).const_add u₀
    have hB := (contDiff_bendAlong.differentiable (by simp) (t₀ + s * a)).hasDerivAt.comp s hl
    have hZ := ((contDiff_bendUp h).differentiable (by simp) (t₀ + s * a)).hasDerivAt.comp s hl
    have hB' := (hasDerivAt_deriv contDiff_bendAlong (t₀ + s * a)).comp s hl
    have hZ' := (hasDerivAt_deriv (contDiff_bendUp h) (t₀ + s * a)).comp s hl
    have h1 := hB.sub (hv.mul hZ')
    have h2 := hZ.add (hv.mul hB')
    have hf : HasDerivAt f _ s :=
      ((h1.add h2).const_mul a).add ((h2.sub h1).const_mul b)
    exact hf.congr_deriv (by simp only [Function.comp_apply]; ring)
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv f s := by
    intro s hs
    rw [(hd s).deriv]
    have hts : t₀ + s * a ∈ Icc (0 : ℝ) 1 := by
      simp only [a, mem_Icc] at *
      constructor <;> nlinarith
    have hus : |u₀ + s * b| ≤ w := by
      simp only [b, abs_le] at *
      constructor <;> nlinarith [hs.1, hs.2]
    have hr := hw _ hts _ hus
    simp only [bendRegular] at hr
    rw [mul_add, ← abs_mul, ← abs_mul] at hr
    set B' := deriv (deriv bendAlong) (t₀ + s * a)
    set Z' := deriv (deriv (bendUp h)) (t₀ + s * a)
    set P := deriv bendAlong (t₀ + s * a) + deriv (bendUp h) (t₀ + s * a)
    set v := u₀ + s * b
    have hab : 0 < a ^ 2 + b ^ 2 := by
      by_contra hc
      have : a = 0 ∧ b = 0 := by
        constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]
      exact hne ⟨(sub_eq_zero.1 this.1).symm, (sub_eq_zero.1 this.2).symm⟩
    have h1 : -(|v * (Z' - B')| * a ^ 2) ≤ v * (B' - Z') * a ^ 2 := by
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (by
        rw [show v * (B' - Z') = -(v * (Z' - B')) by ring]
        exact neg_le_neg (le_abs_self _)) (sq_nonneg a)
    have h2 : -(|v * (B' + Z')| * (a ^ 2 + b ^ 2)) ≤ v * (B' + Z') * (a * b) := by
      have hab2 : |a * b| ≤ a ^ 2 + b ^ 2 := abs_le.2
        ⟨by nlinarith [sq_nonneg (a + b)], by nlinarith [sq_nonneg (a - b)]⟩
      exact (neg_le_neg (mul_le_mul_of_nonneg_left hab2 (abs_nonneg _))).trans (by
        rw [← abs_mul]; exact neg_abs_le _)
    nlinarith [mul_pos (sub_pos.2 hr) hab, mul_nonneg (abs_nonneg (v * (Z' - B'))) (sq_nonneg b)]
  have hlt : f 0 < f 1 :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s hs => hpos s (interior_subset hs)) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) zero_lt_one
  simp [f, a, b, e] at hlt

end DGGPR.StateSpace.Handlebody

end
