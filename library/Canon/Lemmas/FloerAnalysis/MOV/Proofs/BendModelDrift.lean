/-
A drift on the zero level of the model of a bend, rising away from its two ovals.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.Level
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A drift on the level of a bend away from its two ovals

The zero level of `BirthModel.height 1 (-1) 0` carries two ovals, in the planes `w = 0` and
`v = 0`. The function `h(u) + v² w² / (v² + w²)`, with `h` zero exactly on `[-√3, √3]`, vanishes
on this level exactly at the ovals and has no critical point elsewhere on it: off the planes
`v = 0` and `w = 0` its gradient and that of the height have opposite signs in the two
coordinates, and on them it changes with `u` alone. So one compactly supported field is tangent
to the level, vanishes on the ovals, raises this function elsewhere in a ball, and is the radial
field of the graph outside a smaller one.

## Main definitions

* `FloerAnalysis.BendLevel.ovals`: the two ovals;
* `FloerAnalysis.BendLevel.rim p`: the function; `FloerAnalysis.BendLevel.drift`: the field.

## Main results

* `FloerAnalysis.BendLevel.hasDerivAt_height`, `fderiv_rim_drift_pos`: tangency and rise.
-/

noncomputable section

open Real Set Canon Canon.BirthModel
open scoped ContDiff Topology

namespace FloerAnalysis.BendLevel

/-- The squared distance to the axis of the model. -/
def planeSq (p : Space) : ℝ := p 1 ^ 2 + p 2 ^ 2

/-- The squared norm is the square of the first coordinate plus the squared distance to the axis. -/
theorem norm_sq_eq (p : Space) : ‖p‖ ^ 2 = p 0 ^ 2 + planeSq p := by
  simp [planeSq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, add_assoc]

/-- The squared distance to the axis is smooth. -/
theorem contDiff_planeSq : ContDiff ℝ ∞ planeSq := by
  unfold planeSq; fun_prop

/-- The squared distance to the axis is nonnegative. -/
theorem planeSq_nonneg (p : Space) : 0 ≤ planeSq p := by
  unfold planeSq; positivity

/-- The two ovals on the zero level of the bend, meeting in the origin. -/
def ovals : Set Space :=
  {p | height 1 (-1) 0 p = 0 ∧
    (p 2 = 0 ∧ 0 ≤ p 0 ∧ p 0 ≤ √3 ∨ p 1 = 0 ∧ -√3 ≤ p 0 ∧ p 0 ≤ 0)}

/-- A function of the first coordinate, zero exactly on `[-√3, √3]`. -/
def barrier (u : ℝ) : ℝ := u ^ 2 * expNegInvGlue (u ^ 2 - 3)

/-- The barrier is smooth. -/
theorem contDiff_barrier : ContDiff ℝ ∞ barrier :=
  (contDiff_id.pow 2).mul (expNegInvGlue.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const))

/-- The barrier is not negative. -/
theorem barrier_nonneg (u : ℝ) : 0 ≤ barrier u :=
  mul_nonneg (sq_nonneg u) (expNegInvGlue.nonneg _)

/-- The barrier is zero exactly on the middle interval. -/
theorem barrier_eq_zero {u : ℝ} : barrier u = 0 ↔ u ^ 2 ≤ 3 := by
  rw [barrier, mul_eq_zero]
  constructor
  · rintro (h | h)
    · rw [pow_eq_zero_iff two_ne_zero] at h
      simp [h]
    · have := expNegInvGlue.zero_iff_nonpos.1 h
      linarith
  · exact fun h => Or.inr (expNegInvGlue.zero_of_nonpos (by linarith))

/-- The slope of the barrier points away from zero, strictly outside `[-√3, √3]`. -/
theorem mul_deriv_barrier (u : ℝ) :
    0 ≤ u * deriv barrier u ∧ (3 < u ^ 2 → 0 < u * deriv barrier u) := by
  set e := deriv expNegInvGlue (u ^ 2 - 3)
  have he : 0 ≤ e := expNegInvGlue.monotone.deriv_nonneg
  have hd : HasDerivAt barrier
      (2 * u * expNegInvGlue (u ^ 2 - 3) + u ^ 2 * (e * (2 * u))) u := by
    have hg := ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) (u ^ 2 - 3)).hasDerivAt
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    exact hsq.mul (HasDerivAt.comp (h := fun x : ℝ => x ^ 2 - 3) u hg (hsq.sub_const 3))
  rw [hd.deriv, show u * (2 * u * expNegInvGlue (u ^ 2 - 3) + u ^ 2 * (e * (2 * u))) =
    2 * u ^ 2 * (expNegInvGlue (u ^ 2 - 3) + u ^ 2 * e) by ring]
  have h0 := expNegInvGlue.nonneg (u ^ 2 - 3)
  refine ⟨by positivity, fun h => ?_⟩
  have := expNegInvGlue.pos_of_pos (show 0 < u ^ 2 - 3 by linarith)
  exact mul_pos (by linarith) (by positivity)

/-- On the middle interval the barrier has slope zero. -/
theorem deriv_barrier_eq_zero {u : ℝ} (h : u ^ 2 ≤ 3) : deriv barrier u = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x =>
    (barrier_eq_zero.2 h).le.trans (barrier_nonneg x))

/-- The function that vanishes on the ovals. -/
def rim (p : Space) : ℝ := barrier (p 0) + p 1 ^ 2 * p 2 ^ 2 / planeSq p

/-- The function is not negative. -/
theorem rim_nonneg (p : Space) : 0 ≤ rim p := by
  have := barrier_nonneg (p 0)
  have := planeSq_nonneg p
  unfold rim; positivity

/-- The function is continuous, also on the axis. -/
theorem continuous_rim : Continuous rim := by
  refine (contDiff_barrier.continuous.comp (by fun_prop)).add (continuous_iff_continuousAt.2
    fun p => ?_)
  by_cases h : planeSq p = 0
  · have hb : ∀ q : Space, ‖q 1 ^ 2 * q 2 ^ 2 / planeSq q‖ ≤ q 1 ^ 2 := fun q => by
      rw [norm_of_nonneg (div_nonneg (by positivity) (planeSq_nonneg q))]
      refine div_le_of_le_mul₀ (planeSq_nonneg q) (sq_nonneg _) ?_
      unfold planeSq; nlinarith [sq_nonneg (q 1 ^ 2)]
    have h1 : p 1 = 0 := by
      unfold planeSq at h; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    rw [ContinuousAt, h, div_zero]
    refine squeeze_zero_norm hb ?_
    simpa [h1] using ((by fun_prop : Continuous fun q : Space => q 1 ^ 2)).tendsto p
  · exact ((by fun_prop : Continuous fun q : Space => q 1 ^ 2 * q 2 ^ 2).continuousAt).div
      contDiff_planeSq.continuous.continuousAt h

/-- On the level the function vanishes at the ovals only, and is smooth elsewhere. -/
theorem rim_eq_zero_iff {p : Space} (hp : height 1 (-1) 0 p = 0) : rim p = 0 ↔ p ∈ ovals := by
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  constructor
  · intro h
    have hb := (add_eq_zero_iff_of_nonneg (barrier_nonneg (p 0))
      (div_nonneg (by positivity) (planeSq_nonneg p))).1 h
    have hu := barrier_eq_zero.1 hb.1
    have hu' : |p 0| ≤ √3 := by
      rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt hu
    have hvw : p 1 = 0 ∨ p 2 = 0 := by
      rcases div_eq_zero_iff.1 hb.2 with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact .inl (pow_eq_zero_iff two_ne_zero |>.1 h)
        · exact .inr (pow_eq_zero_iff two_ne_zero |>.1 h)
      · left; unfold planeSq at h; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
    have hc : coeff 0 p ∈ Icc (-1 : ℝ) 1 := by
      have := cutoff_mem_Icc p
      constructor <;> simp only [coeff] <;> linarith [this.1, this.2]
    have hu2 : |p 0| ≤ 2 := by nlinarith [sq_abs (p 0), abs_nonneg (p 0)]
    have hsmall : ‖p‖ ^ 2 ≤ 1024 := by
      rw [norm_sq_eq, planeSq]
      have hT : |p 0 ^ 3 / 3 + coeff 0 p * p 0| ≤ 8 := by
        have h1 : |coeff 0 p * p 0| ≤ 2 := by
          rw [abs_mul]
          exact (mul_le_mul (abs_le.2 hc) hu2 (abs_nonneg _) zero_le_one).trans (by norm_num)
        have h2 : |p 0 ^ 3 / 3| ≤ 3 := by
          rw [abs_div, abs_pow, abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
          nlinarith [pow_le_pow_left₀ (abs_nonneg (p 0)) hu2 3]
        exact (abs_add_le _ _).trans (by linarith)
      have := abs_le.1 hT
      rw [height] at hp
      rcases hvw with h | h <;> rw [h] at hp ⊢ <;> nlinarith
    have hcm : coeff 0 p = -1 := by rw [coeff, cutoff_eq_one hsmall]; norm_num
    rw [height, hcm] at hp
    refine ⟨by rw [height, hcm]; exact hp, ?_⟩
    obtain ⟨hl, hr⟩ := abs_le.1 hu'
    rcases le_total 0 (p 0) with h0 | h0
    · rcases hvw with h1 | h2
      · left
        refine ⟨?_, h0, hr⟩
        rw [h1] at hp
        nlinarith [mul_le_mul_of_nonneg_left hu h0]
      · exact .inl ⟨h2, h0, hr⟩
    · rcases hvw with h1 | h2
      · exact .inr ⟨h1, hl, h0⟩
      · right
        refine ⟨?_, hl, h0⟩
        rw [h2] at hp
        nlinarith [mul_le_mul_of_nonpos_left hu h0]
  · rintro ⟨-, h⟩
    have hu : p 0 ^ 2 ≤ 3 := by
      rcases h with ⟨-, h0, h1⟩ | ⟨-, h0, h1⟩ <;> nlinarith [sqrt_nonneg 3]
    rw [rim, barrier_eq_zero.2 hu]
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

/-- Off the ovals the level misses the axis. -/
theorem planeSq_pos {p : Space} (hp : height 1 (-1) 0 p = 0) (ho : p ∉ ovals) :
    0 < planeSq p := by
  refine (planeSq_nonneg p).lt_of_ne fun h => ho ?_
  have h1 : p 1 = 0 ∧ p 2 = 0 := by
    unfold planeSq at h
    constructor <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
  refine (rim_eq_zero_iff hp).1 ?_
  have hc : -1 ≤ coeff 0 p := by
    have := cutoff_mem_Icc p
    simp only [coeff]; linarith [this.2]
  rw [height, h1.1, h1.2] at hp
  have hu : p 0 ^ 2 ≤ 3 := by
    by_contra! hlt
    have : p 0 ^ 2 / 3 + coeff 0 p = 0 :=
      (mul_eq_zero.1 (show p 0 * (p 0 ^ 2 / 3 + coeff 0 p) = 0 by linarith)).resolve_left
        (fun e => by simp [e] at hlt; linarith)
    linarith
  rw [rim, barrier_eq_zero.2 hu]
  simp [h1.1]

/-- The gradient of the height. -/
def heightGrad (p : Space) (i : Fin 3) : ℝ :=
  fderiv ℝ (height 1 (-1) 0) p (EuclideanSpace.single i (1 : ℝ))

/-- The partial derivatives of the height are smooth. -/
theorem contDiff_heightGrad (i : Fin 3) : ContDiff ℝ ∞ fun p => heightGrad p i :=
  ((contDiff_height 1 (-1) 0).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

/-- The derivative of the height in its partial derivatives. -/
theorem fderiv_height_apply (p v : Space) :
    fderiv ℝ (height 1 (-1) 0) p v =
      v 0 * heightGrad p 0 + v 1 * heightGrad p 1 + v 2 * heightGrad p 2 := by
  have hv : v = ∑ i : Fin 3, v i • (EuclideanSpace.single i (1 : ℝ) : Space) := by
    ext j; fin_cases j <;> simp [Fin.sum_univ_three]
  conv_lhs => rw [hv, map_sum]
  simp [Fin.sum_univ_three, heightGrad]

/-- The two transverse slopes of the height have the signs of `v` and of `-w`. -/
theorem exists_heightGrad_eq (p : Space) : ∃ k, |k| < 1 ∧
    heightGrad p 1 = (2 + k) * p 1 ∧ heightGrad p 2 = (k - 2) * p 2 := by
  have he := (hasFDerivAt_height 1 (-1) 0 p).fderiv
  by_cases hflat : ‖p‖ ^ 2 < 1024 ∨ 2048 < ‖p‖ ^ 2
  · exact ⟨0, by simp, by simp [heightGrad, he, fderiv_cutoff_eq_zero hflat],
      by simp [heightGrad, he, fderiv_cutoff_eq_zero hflat]⟩
  push Not at hflat
  have hN : HasFDerivAt (fun q : Space => 2 - ‖q‖ ^ 2 / 1024)
      (-((2 : ℝ) / 1024) • innerSL ℝ p) p := by
    refine ((((hasStrictFDerivAt_norm_sq p).hasFDerivAt).mul_const
      (1024 : ℝ)⁻¹).const_sub 2).congr_fderiv ?_
    ext q; simp; ring
  have hd := ((smoothTransition.contDiffAt.differentiableAt (n := 1) (by simp)).hasDerivAt
    (x := 2 - ‖p‖ ^ 2 / 1024)).comp_hasFDerivAt p hN
  have hcut : fderiv ℝ cutoff p = _ := hd.fderiv
  set D := deriv smoothTransition (2 - ‖p‖ ^ 2 / 1024)
  have hD0 : 0 ≤ D := smoothTransition.monotone.deriv_nonneg
  have hD : D ≤ 2 := deriv_smoothTransition_le_two _
  have hu : |p 0| ≤ 46 := abs_le_of_sq_le_sq
    (by nlinarith [norm_sq_eq p, planeSq_nonneg p]) (by norm_num)
  refine ⟨p 0 * D / 256, ?_, ?_, ?_⟩
  · rw [abs_div, abs_mul, abs_of_nonneg hD0]
    norm_num
    nlinarith [abs_nonneg (p 0)]
  · simp [heightGrad, he, hcut, PiLp.inner_apply]
    ring
  · simp [heightGrad, he, hcut, PiLp.inner_apply]
    ring

/-- The gradient of `rim`, multiplied by the square of `planeSq`. -/
def rimGrad (p : Space) : Space :=
  !₂[deriv barrier (p 0) * planeSq p ^ 2, 2 * p 1 * p 2 ^ 4, 2 * p 2 * p 1 ^ 4]

/-- The derivative of `rim` off the axis. -/
theorem hasFDerivAt_rim {p : Space} (hp : planeSq p ≠ 0) :
    HasFDerivAt rim
      ((planeSq p ^ 2)⁻¹ • ∑ i : Fin 3, rimGrad p i • (EuclideanSpace.proj i : Space →L[ℝ] ℝ))
      p := by
  have h := fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt (x := p)
  have hb := ((contDiff_barrier.differentiable (by simp) (p 0)).hasDerivAt).comp_hasFDerivAt p (h 0)
  have hsq : HasFDerivAt planeSq _ p := ((h 1).pow 2).add ((h 2).pow 2)
  have hi := (hasDerivAt_inv hp).comp_hasFDerivAt p hsq
  refine (hb.add ((((h 1).pow 2).mul ((h 2).pow 2)).mul hi)).congr_fderiv ?_
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => by
      simp [rim, div_eq_mul_inv])
  ext v
  simp [rimGrad, Fin.sum_univ_three]
  unfold planeSq at hp ⊢
  field_simp
  ring

/-- The gradient of `rim` made tangent to the levels of the height. -/
def innerDrift (p : Space) : Space :=
  (heightGrad p 0 ^ 2 + heightGrad p 1 ^ 2 + heightGrad p 2 ^ 2) • rimGrad p -
    (rimGrad p 0 * heightGrad p 0 + rimGrad p 1 * heightGrad p 1 + rimGrad p 2 * heightGrad p 2) •
      !₂[heightGrad p 0, heightGrad p 1, heightGrad p 2]

/-- The radial field of the graph. -/
def outerDrift (p : Space) : Space :=
  !₂[2 * p 0 * (p 0 ^ 2 / 3 + 1) / (p 0 ^ 2 + 1), p 1, p 2]

/-- The scaled gradient of `rim` is smooth on all of space. -/
theorem contDiff_rimGrad : ContDiff ℝ ∞ rimGrad := by
  refine contDiff_piLp' 2 fun i => ?_
  have := contDiff_planeSq
  have : ContDiff ℝ ∞ (deriv barrier) := (contDiff_infty_iff_deriv.1 contDiff_barrier).2
  fin_cases i <;> simp [rimGrad] <;> fun_prop

/-- The inner field is smooth. -/
theorem contDiff_innerDrift : ContDiff ℝ ∞ innerDrift := by
  have h := contDiff_heightGrad
  have hr := fun i : Fin 3 => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp contDiff_rimGrad
  have hv : ContDiff ℝ ∞ fun p =>
      (!₂[heightGrad p 0, heightGrad p 1, heightGrad p 2] : Space) := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i <;> simp <;> exact h _
  exact ((((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)).smul contDiff_rimGrad |>.sub
    (((((hr 0).mul (h 0)).add ((hr 1).mul (h 1))).add ((hr 2).mul (h 2))).smul hv)

/-- The outer field is smooth. -/
theorem contDiff_outerDrift : ContDiff ℝ ∞ outerDrift := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · simp only [outerDrift]
    exact ContDiff.div (by fun_prop) (by fun_prop) fun p => by positivity
  all_goals simp [outerDrift]; fun_prop

/-- The inner field is tangent to every level of the height. -/
theorem fderiv_height_innerDrift (p : Space) :
    fderiv ℝ (height 1 (-1) 0) p (innerDrift p) = 0 := by
  rw [fderiv_height_apply]
  simp [innerDrift]
  ring

/-- The inner field does not lower `rim`, and raises it off the ovals. -/
theorem fderiv_rim_innerDrift {p : Space} (hp : height 1 (-1) 0 p = 0) (ho : p ∉ ovals) :
    0 < fderiv ℝ rim p (innerDrift p) := by
  have hq := planeSq_pos hp ho
  rw [(hasFDerivAt_rim hq.ne').fderiv]
  simp only [innerDrift, smul_apply, add_apply, smul_eq_mul,
    Fin.sum_univ_three, PiLp.proj_apply, PiLp.sub_apply, PiLp.smul_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  obtain ⟨k, hk, h1, h2⟩ := exists_heightGrad_eq p
  obtain ⟨hk1, hk2⟩ := abs_lt.1 hk
  set g := heightGrad p
  set G := rimGrad p with hG
  have key : 0 < (g 0 * G 1 - g 1 * G 0) ^ 2 + (g 0 * G 2 - g 2 * G 0) ^ 2 +
      (g 1 * G 2 - g 2 * G 1) ^ 2 := by
    by_contra! hle
    have s01 := sq_nonneg (g 0 * G 1 - g 1 * G 0)
    have s02 := sq_nonneg (g 0 * G 2 - g 2 * G 0)
    have s12 := sq_nonneg (g 1 * G 2 - g 2 * G 1)
    have e01 : g 0 * G 1 - g 1 * G 0 = 0 := sq_eq_zero_iff.1 (by linarith)
    have e02 : g 0 * G 2 - g 2 * G 0 = 0 := sq_eq_zero_iff.1 (by linarith)
    have e12 : g 1 * G 2 - g 2 * G 1 = 0 := sq_eq_zero_iff.1 (by linarith)
    have hG1 : G 1 = 2 * p 1 * p 2 ^ 4 := by simp [hG, rimGrad]
    have hG2 : G 2 = 2 * p 2 * p 1 ^ 4 := by simp [hG, rimGrad]
    have hG0 : G 0 = deriv barrier (p 0) * planeSq p ^ 2 := by simp [hG, rimGrad]
    rw [h1, h2, hG1, hG2] at e12
    have hvw : p 1 = 0 ∨ p 2 = 0 := by
      by_contra! h
      have hpos : 0 < (2 + k) * p 1 ^ 4 + (2 - k) * p 2 ^ 4 := by
        have : 0 < p 1 ^ 4 := by have := h.1; positivity
        have : 0 ≤ p 2 ^ 4 := by positivity
        nlinarith
      have : 2 * p 1 * p 2 * ((2 + k) * p 1 ^ 4 + (2 - k) * p 2 ^ 4) = 0 := by linarith
      simp [h.1, h.2, hpos.ne'] at this
    have hb : deriv barrier (p 0) ≠ 0 := fun hb => ho <| (rim_eq_zero_iff hp).1 <| by
      have hu : p 0 ^ 2 ≤ 3 := by
        by_contra! h
        have := (mul_deriv_barrier (p 0)).2 h
        simp [hb] at this
      rcases hvw with h | h <;> simp [rim, barrier_eq_zero.2 hu, h]
    have hne : G 0 ≠ 0 := by rw [hG0]; exact mul_ne_zero hb (pow_ne_zero _ hq.ne')
    have hsq : planeSq p = p 1 ^ 2 + p 2 ^ 2 := rfl
    rcases hvw with h | h
    · have hw : p 2 ≠ 0 := fun e => hq.ne' (by simp [hsq, h, e])
      rw [hG2, h2, h] at e02
      have : (k - 2) * p 2 * G 0 = 0 := by linarith
      simp [hne, hw] at this
      linarith
    · have hv : p 1 ≠ 0 := fun e => hq.ne' (by simp [hsq, h, e])
      rw [hG1, h1, h] at e01
      have : (2 + k) * p 1 * G 0 = 0 := by linarith
      simp [hne, hv] at this
      linarith
  refine mul_pos (inv_pos.2 (pow_pos hq 2)) ?_
  nlinarith

/-- The outer field scales the flat model. -/
theorem fderiv_flat_outerDrift (p : Space) :
    fderiv ℝ (flat 1 (-1)) p (outerDrift p) = 2 * flat 1 (-1) p := by
  have h := fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt (x := p)
  have hd : HasFDerivAt (flat 1 (-1)) _ p :=
    (((((h 0).pow 3).mul_const (3 : ℝ)⁻¹).add (h 0)).add
      ((((h 1).pow 2).const_mul (1 : ℝ)).add (((h 2).pow 2).const_mul (-1)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [flat, div_eq_mul_inv])
  rw [hd.fderiv]
  simp [outerDrift, flat]
  field_simp

/-- The outer field raises `rim` off its zeros. -/
theorem fderiv_rim_outerDrift {p : Space} (hp : height 1 (-1) 0 p = 0) (ho : p ∉ ovals) :
    0 < fderiv ℝ rim p (outerDrift p) := by
  have hq := planeSq_pos hp ho
  rw [(hasFDerivAt_rim hq.ne').fderiv]
  simp only [outerDrift, rimGrad, smul_apply, add_apply,
    smul_eq_mul, Fin.sum_univ_three, PiLp.proj_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine mul_pos (inv_pos.2 (pow_pos hq 2)) ?_
  set b := deriv barrier (p 0)
  have hb := mul_deriv_barrier (p 0)
  have e : b * planeSq p ^ 2 * (2 * p 0 * (p 0 ^ 2 / 3 + 1) / (p 0 ^ 2 + 1)) +
      2 * p 1 * p 2 ^ 4 * p 1 + 2 * p 2 * p 1 ^ 4 * p 2 =
      (p 0 * b) * (2 * planeSq p ^ 2 * (p 0 ^ 2 / 3 + 1) / (p 0 ^ 2 + 1)) +
        2 * p 1 ^ 2 * p 2 ^ 2 * planeSq p := by unfold planeSq; ring
  rw [e]
  have hc : 0 < 2 * planeSq p ^ 2 * (p 0 ^ 2 / 3 + 1) / (p 0 ^ 2 + 1) := by positivity
  by_cases hu : 3 < p 0 ^ 2
  · have := mul_pos (hb.2 hu) hc
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (p 1)) (sq_nonneg (p 2))) hq.le]
  · have hvw : p 1 ≠ 0 ∧ p 2 ≠ 0 := by
      by_contra h
      refine ho ((rim_eq_zero_iff hp).1 ?_)
      rcases not_and_or.1 h with h | h <;> push Not at h <;>
        simp [rim, barrier_eq_zero.2 (not_lt.1 hu), h]
    have h1 := mul_nonneg hb.1 hc.le
    obtain ⟨hv, hw⟩ := hvw
    have : 0 < 2 * p 1 ^ 2 * p 2 ^ 2 * planeSq p := by positivity
    linarith

/-- The weight of the outer field. -/
def outerWeight (p : Space) : ℝ := smoothTransition ((‖p‖ ^ 2 - 2304) / 1296)

/-- The weight which gives the field compact support. -/
def supportWeight (p : Space) : ℝ := smoothTransition (2 - ‖p‖ ^ 2 / 5000)

/-- The field. -/
def drift (p : Space) : Space :=
  supportWeight p • ((1 - outerWeight p) • innerDrift p + outerWeight p • outerDrift p)

/-- The field is smooth. -/
theorem contDiff_drift : ContDiff ℝ ∞ drift := by
  have hw : ContDiff ℝ ∞ outerWeight :=
    smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)
  have hs : ContDiff ℝ ∞ supportWeight :=
    smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))
  exact hs.smul (((contDiff_const.sub hw).smul contDiff_innerDrift).add
    (hw.smul contDiff_outerDrift))

/-- Far away the field vanishes. -/
theorem drift_eq_zero_of_le {p : Space} (hp : 10000 ≤ ‖p‖ ^ 2) : drift p = 0 := by
  rw [drift, show supportWeight p = 0 from smoothTransition.zero_of_nonpos (by linarith),
    zero_smul]

/-- The field has compact support. -/
theorem hasCompactSupport_drift : HasCompactSupport drift := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Space) 100) fun p hp =>
    drift_eq_zero_of_le ?_
  rw [mem_closedBall_zero_iff, not_le] at hp
  nlinarith [norm_nonneg p]

/-- Where the field is the radial field of the graph. -/
theorem drift_eq_outerDrift {p : Space} (h₁ : 3600 ≤ ‖p‖ ^ 2) (h₂ : ‖p‖ ^ 2 ≤ 5000) :
    drift p = outerDrift p := by
  rw [drift, show outerWeight p = 1 from smoothTransition.one_of_one_le (by linarith),
    show supportWeight p = 1 from smoothTransition.one_of_one_le (by linarith)]
  simp

/-- The height changes along the field by a multiple of itself, of size at most two. -/
theorem exists_fderiv_height_drift (p : Space) : ∃ a : ℝ, |a| ≤ 2 ∧
    fderiv ℝ (height 1 (-1) 0) p (drift p) = a * height 1 (-1) 0 p := by
  refine ⟨2 * (supportWeight p * outerWeight p), ?_, ?_⟩
  · rw [abs_le]
    have := mul_nonneg (smoothTransition.nonneg (2 - ‖p‖ ^ 2 / 5000))
      (smoothTransition.nonneg ((‖p‖ ^ 2 - 2304) / 1296))
    have := mul_le_one₀ (smoothTransition.le_one (2 - ‖p‖ ^ 2 / 5000))
      (smoothTransition.nonneg ((‖p‖ ^ 2 - 2304) / 1296))
      (smoothTransition.le_one ((‖p‖ ^ 2 - 2304) / 1296))
    constructor <;> simp only [supportWeight, outerWeight] <;> linarith
  by_cases hN : ‖p‖ ^ 2 ≤ 2304
  · have : outerWeight p = 0 := smoothTransition.zero_of_nonpos (by linarith)
    simp [drift, this, fderiv_height_innerDrift]
  · have hev : height 1 (-1) 0 =ᶠ[𝓝 p] flat 1 (-1) :=
      ((continuous_norm.pow 2).continuousAt.eventually
        (eventually_gt_nhds (show 2048 < ‖p‖ ^ 2 by linarith))).mono fun q hq =>
          height_zero_eq_flat 1 (-1) hq.le
    simp only [drift, map_smul, map_add, fderiv_height_innerDrift, smul_eq_mul]
    rw [hev.fderiv_eq, fderiv_flat_outerDrift, hev.self_of_nhds]
    ring

/-- In the ball of squared radius `5000` the field raises `rim` on the level off the ovals. -/
theorem fderiv_rim_drift_pos {p : Space} (hp : height 1 (-1) 0 p = 0) (ho : p ∉ ovals)
    (hN : ‖p‖ ^ 2 ≤ 5000) : 0 < fderiv ℝ rim p (drift p) := by
  rw [drift, show supportWeight p = 1 from smoothTransition.one_of_one_le (by linarith), one_smul,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have h1 := fderiv_rim_innerDrift hp ho
  have h2 := fderiv_rim_outerDrift hp ho
  have ha := smoothTransition.nonneg ((‖p‖ ^ 2 - 2304) / 1296)
  have hb := smoothTransition.le_one ((‖p‖ ^ 2 - 2304) / 1296)
  simp only [outerWeight]
  rcases ha.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith [mul_pos h h2, mul_nonneg (sub_nonneg.2 hb) h1.le]

/-- The field vanishes on the ovals. -/
theorem drift_eq_zero_of_mem {p : Space} (hp : p ∈ ovals) : drift p = 0 := by
  obtain ⟨hz, h⟩ := hp
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have hu : p 0 ^ 2 ≤ 3 := by
    rcases h with ⟨-, h0, h1⟩ | ⟨-, h0, h1⟩ <;> nlinarith [sqrt_nonneg 3]
  have hG : rimGrad p = 0 := by
    ext i
    rcases h with ⟨h2, -⟩ | ⟨h1, -⟩ <;> fin_cases i <;>
      simp [rimGrad, deriv_barrier_eq_zero hu, *]
  have hc : coeff 0 p ∈ Icc (-1 : ℝ) 1 := by
    have := cutoff_mem_Icc p
    constructor <;> simp only [coeff] <;> linarith [this.1, this.2]
  have hu2 : |p 0| ≤ 2 := by nlinarith [sq_abs (p 0), abs_nonneg (p 0)]
  have hN : ‖p‖ ^ 2 ≤ 2304 := by
    have hT : |coeff 0 p * p 0| ≤ 2 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_le.2 hc) hu2 (abs_nonneg _) zero_le_one).trans (by norm_num)
    have h2 : |p 0 ^ 3 / 3| ≤ 3 := by
      rw [abs_div, abs_pow, abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
      nlinarith [pow_le_pow_left₀ (abs_nonneg (p 0)) hu2 3]
    rw [height] at hz
    rw [norm_sq_eq, planeSq]
    have := abs_le.1 hT
    have := abs_le.1 h2
    rcases h with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] at hz ⊢ <;> nlinarith
  have : outerWeight p = 0 := smoothTransition.zero_of_nonpos (by linarith)
  simp [drift, this, innerDrift, hG]

end FloerAnalysis.BendLevel

end
