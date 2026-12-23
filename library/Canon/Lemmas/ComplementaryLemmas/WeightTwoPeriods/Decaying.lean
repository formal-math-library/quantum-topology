import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Holomorphic functions on the upper half plane that decay at the cusp at infinity

A function on `ℂ` is called *decaying* here if it is holomorphic on the upper half plane and, on
each half plane `im z ≥ a` with `a > 0`, is bounded by a multiple of `exp (-c im z)` for some
`c > 0`.  Such functions are closed under differentiation, a decaying function is determined by its
derivative, and a holomorphic function with a positive period that vanishes at `i∞` has a decaying
primitive.

## Main results

* `ComplementaryLemmas.Haberland.IsDecaying.deriv`
* `ComplementaryLemmas.Haberland.IsDecaying.eq_of_hasDerivAt`
* `ComplementaryLemmas.Haberland.exists_isDecaying_hasDerivAt`
-/

open Complex Filter Function Set Metric
open UpperHalfPlane hiding I
open scoped Topology Manifold Real

namespace ComplementaryLemmas.Haberland

/-- A function on `ℂ` that is holomorphic on the upper half plane and, on each half plane
`im z ≥ a` with `a > 0`, is bounded by a multiple of `exp (-c im z)` for some `c > 0`. -/
structure IsDecaying (F : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ F {z | 0 < z.im}
  exists_bound : ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ z : ℂ, a ≤ z.im → ‖F z‖ ≤ C * Real.exp (-c * z.im)

/-- The upper half plane is open in `ℂ`. -/
theorem isOpen_im_pos : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const continuous_im

/-- The upper half plane is connected. -/
theorem isPreconnected_im_pos : IsPreconnected {z : ℂ | 0 < z.im} :=
  (convex_halfSpace_im_gt 0).isPreconnected

namespace IsDecaying

variable {F G : ℂ → ℂ}

/-- A decaying function is differentiable at the points of the upper half plane. -/
theorem differentiableAt (hF : IsDecaying F) {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℂ F z :=
  hF.differentiableOn.differentiableAt (isOpen_im_pos.mem_nhds hz)

/-- The derivative of a decaying function is decaying. -/
theorem deriv (hF : IsDecaying F) : IsDecaying (deriv F) where
  differentiableOn := hF.differentiableOn.deriv isOpen_im_pos
  exists_bound a ha := by
    obtain ⟨c, hc, C, hC, h⟩ := hF.exists_bound (a / 2) (by positivity)
    refine ⟨c, hc, C * Real.exp (c * (a / 2)) / (a / 2), by positivity, fun z hz ↦ ?_⟩
    have him : ∀ w ∈ closedBall z (a / 2), z.im - a / 2 ≤ w.im := by
      intro w hw
      have h1 : |(w - z).im| ≤ a / 2 := (abs_im_le_norm _).trans (by simpa [dist_eq] using hw)
      have h2 := (abs_le.1 h1).1
      rw [sub_im] at h2
      linarith
    have hd : DiffContOnCl ℂ F (ball z (a / 2)) := by
      refine DifferentiableOn.diffContOnCl (hF.differentiableOn.mono ?_)
      rw [closure_ball z (by positivity)]
      intro w hw
      have := him w hw
      change 0 < w.im
      linarith
    refine (norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hd
      (C := C * Real.exp (c * (a / 2)) * Real.exp (-c * z.im)) fun w hw ↦ ?_).trans_eq (by ring)
    have hw' := him w (sphere_subset_closedBall hw)
    refine (h w (by linarith)).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    nlinarith

/-- A multiple of a decaying function is decaying. -/
theorem const_mul (hF : IsDecaying F) (b : ℂ) : IsDecaying fun z ↦ b * F z where
  differentiableOn := hF.differentiableOn.const_mul b
  exists_bound a ha := by
    obtain ⟨c, hc, C, hC, h⟩ := hF.exists_bound a ha
    refine ⟨c, hc, ‖b‖ * C, by positivity, fun z hz ↦ ?_⟩
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg b)

/-- A horizontal translate of a decaying function is decaying. -/
theorem comp_add_real (hF : IsDecaying F) (b : ℝ) : IsDecaying fun z ↦ F (z + b) where
  differentiableOn := hF.differentiableOn.comp (differentiable_id.add_const _).differentiableOn
    fun z hz ↦ by simpa using! hz
  exists_bound a ha := by
    obtain ⟨c, hc, C, hC, h⟩ := hF.exists_bound a ha
    exact ⟨c, hc, C, hC, fun z hz ↦ by simpa using h (z + b) (by simpa using hz)⟩

/-- A decaying function tends to zero along each vertical half line. -/
theorem tendsto_vertical (hF : IsDecaying F) (z : ℂ) :
    Tendsto (fun t : ℝ ↦ F (z + t * I)) atTop (𝓝 0) := by
  obtain ⟨c, hc, C, hC, h⟩ := hF.exists_bound 1 one_pos
  have h1 : Tendsto (fun t : ℝ ↦ C * Real.exp (-c * (z.im + t))) atTop (𝓝 0) := by
    rw [← mul_zero C]
    refine (Real.tendsto_exp_atBot.comp ?_).const_mul C
    exact (tendsto_atTop_add_const_left _ _ tendsto_id).const_mul_atTop_of_neg (neg_lt_zero.2 hc)
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [eventually_ge_atTop (1 - z.im)] with t ht
  simpa using h (z + t * I) (by simp; linarith)

end IsDecaying

/-- Two functions on the upper half plane with the same derivative differ by a constant. -/
theorem sub_eq_sub_of_hasDerivAt {F G f : ℂ → ℂ} (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (hG : ∀ z : ℂ, 0 < z.im → HasDerivAt G (f z) z) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    F z - G z = F w - G w := by
  refine isOpen_im_pos.is_const_of_deriv_eq_zero isPreconnected_im_pos (f := fun z ↦ F z - G z)
    (fun u hu ↦ ((hF u hu).sub (hG u hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ ?_) hz hw
  exact ((hF u hu).sub (hG u hu)).deriv.trans (sub_self _)

/-- A decaying function is determined by its derivative. -/
theorem IsDecaying.eq_of_hasDerivAt {F G f : ℂ → ℂ} (hF : IsDecaying F) (hG : IsDecaying G)
    (hF' : ∀ z : ℂ, 0 < z.im → HasDerivAt F (f z) z)
    (hG' : ∀ z : ℂ, 0 < z.im → HasDerivAt G (f z) z) {z : ℂ} (hz : 0 < z.im) : F z = G z := by
  have h1 : Tendsto (fun t : ℝ ↦ F (z + t * I) - G (z + t * I)) atTop (𝓝 (0 - 0)) :=
    (hF.tendsto_vertical z).sub (hG.tendsto_vertical z)
  have h2 : Tendsto (fun t : ℝ ↦ F (z + t * I) - G (z + t * I)) atTop (𝓝 (F z - G z)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact sub_eq_sub_of_hasDerivAt hF' hG' hz (by simp; linarith)
  rw [sub_zero] at h1
  exact sub_eq_zero.1 (tendsto_nhds_unique h2 h1)

/-- A holomorphic function on the upper half plane with a positive period that vanishes at `i∞` has
a decaying primitive. -/
theorem exists_isDecaying_hasDerivAt {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ}
    (hper : Periodic (f ∘ ofComplex) h) (hhol : MDiff f) (hzero : IsZeroAtImInfty f) :
    ∃ F : ℂ → ℂ, IsDecaying F ∧ ∀ z : ℂ, 0 < z.im → HasDerivAt F (f (ofComplex z)) z := by
  have hball : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 one_pos
  have hC := differentiableOn_cuspFunction_ball hh hper hhol hzero.isBoundedAtImInfty
  have hC0 : cuspFunction h f 0 = 0 := hzero.cuspFunction_apply_zero hh
  obtain ⟨E, hE0, hE⟩ := ((differentiableOn_dslope hball).2 hC).isExactOn_ball.with_val_at 0 0
  have hq (z : ℂ) : HasDerivAt (Periodic.qParam h)
      (2 * π * I / h * Periodic.qParam h z) z := by
    have h1 : HasDerivAt (fun z : ℂ ↦ 2 * π * I * z / h) (2 * π * I / h) z := by
      simpa using ((hasDerivAt_id z).const_mul (2 * π * I)).div_const (h : ℂ)
    exact h1.cexp.congr_deriv (mul_comm _ _)
  have hqb {z : ℂ} (hz : 0 < z.im) : Periodic.qParam h z ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 (Periodic.norm_qParam_lt_one hh hz)
  have hderiv (z : ℂ) (hz : 0 < z.im) :
      HasDerivAt (fun z ↦ h / (2 * π * I) * E (Periodic.qParam h z)) (f (ofComplex z)) z := by
    refine (((hE _ (hqb hz)).comp z (hq z)).const_mul (h / (2 * π * I))).congr_deriv ?_
    have h1 : f (ofComplex z) = cuspFunction h f (Periodic.qParam h z) := by
      rw [← eq_cuspFunction (ofComplex z) hh.ne' hper, ofComplex_apply_of_im_pos hz]
    have h2 := sub_smul_dslope (cuspFunction h f) 0 (Periodic.qParam h z)
    rw [hC0, sub_zero, sub_zero, smul_eq_mul] at h2
    rw [h1, ← h2]
    have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
  refine ⟨_, ⟨fun z hz ↦ (hderiv z hz).differentiableAt.differentiableWithinAt, fun a ha ↦ ?_⟩,
    hderiv⟩
  have hEd : DifferentiableOn ℂ E (ball 0 1) := fun q hq ↦
    (hE q hq).differentiableAt.differentiableWithinAt
  have hr : Real.exp (-2 * π * a / h) < 1 := by
    rw [Real.exp_lt_one_iff, neg_mul, neg_mul, neg_div, neg_lt_zero]
    positivity
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℂ) (Real.exp (-2 * π * a / h))).exists_bound_of_continuousOn
      (((differentiableOn_dslope hball).2 hEd).continuousOn.mono (closedBall_subset_ball hr))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self (Real.exp_nonneg _)))
  refine ⟨2 * π / h, by positivity, ‖(h / (2 * π * I) : ℂ)‖ * M, by positivity, fun z hz ↦ ?_⟩
  have h2 := sub_smul_dslope E 0 (Periodic.qParam h z)
  rw [hE0, sub_zero, sub_zero, smul_eq_mul] at h2
  have h3 : ‖Periodic.qParam h z‖ = Real.exp (-(2 * π / h) * z.im) := by
    rw [Periodic.norm_qParam]; ring_nf
  have h4 : Periodic.qParam h z ∈ closedBall (0 : ℂ) (Real.exp (-2 * π * a / h)) := by
    rw [mem_closedBall_zero_iff, Periodic.norm_qParam]
    refine Real.exp_le_exp.2 ?_
    rw [div_le_div_iff_of_pos_right hh]
    nlinarith [Real.pi_pos]
  have h5 : ‖E (Periodic.qParam h z)‖ ≤ M * Real.exp (-(2 * π / h) * z.im) := by
    rw [← h2, norm_mul, h3, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ h4) (Real.exp_nonneg _)
  exact (norm_mul _ _).trans_le
    ((mul_le_mul_of_nonneg_left h5 (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)

end ComplementaryLemmas.Haberland
