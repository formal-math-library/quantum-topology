/-
Frames on the circle, extended over the disc after a twist.
-/
import Canon.Lemmas.Analysis.CircleReparametrisation
import Canon.Lemmas.Analysis.LineSection
import Mathlib.Analysis.Complex.Circle

/-!
# Extending a loop of linear automorphisms of the plane

A smooth loop `M` of linear automorphisms of the plane becomes, after composition with a loop of
rotations `w ↦ exp (i n t) w` for one integer `n`, the restriction to the unit circle of a smooth
field of linear automorphisms on the whole plane: with `M t w = c t (re w + d t im w)`, the
winding of `c` is removed by the rotations, and `c`, `d` are then shrunk to constants.

## Main results

* `Complex.exists_periodic_log`: a nowhere vanishing smooth loop is an exponential up to winding.
* `Complex.exists_twisted_extension`: the extension.
-/

open Function Filter Topology
open scoped ContDiff

namespace Complex

/-- A nowhere vanishing smooth loop in the plane is the exponential of a smooth periodic function
times a loop `t ↦ exp (i m t)`. -/
theorem exists_periodic_log {c : ℝ → ℂ} (hc : ContDiff ℝ ∞ c) (hp : Periodic c (2 * Real.pi))
    (h0 : ∀ t, c t ≠ 0) :
    ∃ (m : ℤ) (ℓ : ℝ → ℂ), ContDiff ℝ ∞ ℓ ∧ Periodic ℓ (2 * Real.pi) ∧
      ∀ t, c t = exp (ℓ t + (m * t : ℝ) * I) := by
  obtain ⟨L₀, hL₀, hexp₀, -⟩ :=
    exists_contDiff_log_of_normedSpace hc h0 (y₀ := 0) (exp_log (h0 0))
  let L : ℝ → ℂ := fun t => L₀ t - L₀ 0
  have hL : ContDiff ℝ ∞ L := hL₀.sub contDiff_const
  have hLc : ∀ t, c t = c 0 * exp (L t) := fun t => by
    simp only [L, exp_sub, hexp₀, mul_div_cancel₀ _ (h0 0)]
  let D : ℝ → ℂ := fun t => L (t + 2 * Real.pi) - L t
  have hD : Differentiable ℝ D :=
    ((hL.differentiable (by simp)).comp (differentiable_id.add_const _)).sub
      (hL.differentiable (by simp))
  have hexp : ∀ t, exp (D t) = 1 := fun t => by
    have h := hp t
    rw [hLc, hLc t] at h
    rw [exp_sub, mul_left_cancel₀ (h0 0) h, div_self (exp_ne_zero _)]
  have hconst : ∀ t, D t = D 0 := fun t =>
    is_const_of_deriv_eq_zero hD (fun s => by
      have h1 := ((hD s).hasDerivAt.cexp).unique
        ((hasDerivAt_const s (1 : ℂ)).congr_of_eventuallyEq
          (Eventually.of_forall hexp))
      simpa [exp_ne_zero] using h1) t 0
  obtain ⟨m, hm⟩ := exp_eq_one_iff.1 (hexp 0)
  refine ⟨m, fun t => log (c 0) + L t - (m * t : ℝ) * I,
    (contDiff_const.add hL).sub
      ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const),
    fun t => ?_, fun t => ?_⟩
  · have h := (hconst t).trans hm
    simp only [D] at h
    push_cast
    linear_combination h
  · rw [sub_add_cancel, exp_add, exp_log (h0 0), ← hLc]

/-- The model of a plane automorphism: `w ↦ a (re (e w) + d im (e w))`. -/
noncomputable def planeModel (a d e : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ a).comp
    ((reCLM.smulRight 1 + imCLM.smulRight d).comp (ContinuousLinearMap.mul ℝ ℂ e))

/-- The value of the model. -/
theorem planeModel_apply (a d e w : ℂ) :
    planeModel a d e w = a * ((e * w).re + (e * w).im * d) := by
  simp [planeModel, real_smul, mul_add]

/-- The model depends smoothly on its parameters. -/
theorem contDiff_planeModel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a d e : E → ℂ} (ha : ContDiff ℝ ∞ a) (hd : ContDiff ℝ ∞ d) (he : ContDiff ℝ ∞ e) :
    ContDiff ℝ ∞ fun p => planeModel (a p) (d p) (e p) :=
  ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp ha).clm_comp
    ((contDiff_const.add (contDiff_const.smulRight hd)).clm_comp
      ((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp he))

/-- The model is injective when `a` and `e` are not zero and `d` is not real. -/
theorem injective_planeModel {a d e : ℂ} (ha : a ≠ 0) (hd : d.im ≠ 0) (he : e ≠ 0) :
    Injective (planeModel a d e) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  rw [planeModel_apply, mul_eq_zero, or_iff_right ha] at hw
  obtain ⟨v, hv⟩ : ∃ v, v = e * w := ⟨_, rfl⟩
  rw [← hv] at hw
  have h1 := congrArg im hw
  simp only [add_im, ofReal_im, zero_add, mul_im, ofReal_re, zero_im, zero_mul, add_zero,
    mul_eq_zero, or_iff_left hd] at h1
  rw [h1, ofReal_zero, zero_mul, add_zero, ofReal_eq_zero] at hw
  have h2 : e * w = 0 := hv ▸ Complex.ext hw h1
  exact (mul_eq_zero.1 h2).resolve_left he

/-- **Extension after a twist.** A smooth loop of injective linear maps of the plane, composed
with the rotations `w ↦ exp (i n t) w` for a suitable integer `n`, is the boundary value of a
smooth field of injective linear maps on the plane. -/
theorem exists_twisted_extension {M : ℝ → ℂ →L[ℝ] ℂ} (hM : ContDiff ℝ ∞ M)
    (hp : Periodic M (2 * Real.pi)) (hi : ∀ t, Injective (M t)) :
    ∃ (n : ℤ) (N : ℂ → ℂ →L[ℝ] ℂ), ContDiff ℝ ∞ N ∧ (∀ z, Injective (N z)) ∧
      ∀ (t : ℝ) (w : ℂ), N (exp (t * I)) w = M t ((Circle.exp (n * t) : ℂ) * w) := by
  let c : ℝ → ℂ := fun t => M t 1
  have hc : ContDiff ℝ ∞ c := hM.clm_apply contDiff_const
  have hc0 : ∀ t, c t ≠ 0 := fun t h => one_ne_zero (hi t (h.trans (map_zero _).symm))
  let d : ℝ → ℂ := fun t => M t I / c t
  have hd : ContDiff ℝ ∞ d := by
    simp only [d, div_eq_mul_inv]
    exact (hM.clm_apply contDiff_const).mul (hc.inv hc0)
  have hMd : ∀ t w, M t w = c t * (w.re + w.im * d t) := fun t w => by
    have h : w = w.re • (1 : ℂ) + w.im • I := by simp [real_smul, re_add_im]
    conv_lhs => rw [h, map_add, map_smul, map_smul, real_smul, real_smul]
    simp only [d, c]
    field_simp [show M t 1 ≠ 0 from hc0 t]
  have hdim : ∀ t, (d t).im ≠ 0 := fun t h => by
    have h1 : M t (-((d t).re : ℂ) + I) = M t 0 := by
      rw [hMd, map_zero]
      simp [Complex.ext_iff, h]
    simpa using congrArg im (hi t h1)
  obtain ⟨s, hs, hsd⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∀ t, 0 < (s : ℝ) * (d t).im := by
    have hq : Continuous fun t => (d t).im := continuous_im.comp hd.continuous
    by_cases h : ∀ t, 0 < (d t).im
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · push Not at h
      obtain ⟨t₀, ht₀⟩ := h
      refine ⟨-1, Or.inr rfl, fun t => ?_⟩
      by_contra hle
      have : 0 ≤ (d t).im := by simpa using hle
      obtain ⟨u, hu⟩ := intermediate_value_univ t₀ t hq ⟨ht₀, this⟩
      exact hdim u hu
  obtain ⟨m, ℓ, hℓ, hℓp, hℓc⟩ := exists_periodic_log hc (fun t => by simp [c, hp t]) hc0
  let em : ℤ → ℝ → ℂ := fun k t => exp ((k * t : ℝ) * I)
  have hem : ∀ k, ContDiff ℝ ∞ (em k) := fun k =>
    ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp
  have hemp : ∀ k, Periodic (em k) (2 * Real.pi) := fun k t => by
    simp only [em]
    rw [show ((k * (t + 2 * Real.pi) : ℝ) : ℂ) * I = (k * t : ℝ) * I + k * (2 * Real.pi * I) by
      push_cast; ring, exp_add, exp_int_mul_two_pi_mul_I, mul_one]
  have hdp : Periodic d (2 * Real.pi) := fun t => by simp [d, c, hp t]
  let g : ℝ → ℂ × ℂ × ℂ × ℂ := fun t => (ℓ t, em m t, d t, em (-s * m) t)
  have hg : ContDiff ℝ ∞ g := hℓ.prodMk ((hem _).prodMk (hd.prodMk (hem _)))
  have hgp : Periodic g (2 * Real.pi) := fun t => by simp [g, hℓp t, hemp _ t, hdp t]
  let H : ℝ × ℂ × ℂ × ℂ × ℂ → ℂ →L[ℝ] ℂ := fun p =>
    planeModel (exp (p.1 * p.2.1) * p.2.2.1) (p.1 * p.2.2.2.1 + (1 - p.1) * (s * I)) p.2.2.2.2
  have hH : ContDiff ℝ ∞ H := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ × ℂ × ℂ × ℂ => (p.1 : ℂ) :=
      ofRealCLM.contDiff.comp contDiff_fst
    exact contDiff_planeModel
      ((h1.mul (contDiff_fst.comp contDiff_snd)).cexp.mul (by fun_prop))
      ((h1.mul (by fun_prop)).add ((contDiff_const.sub h1).mul contDiff_const)) (by fun_prop)
  let χ : ℂ → ℝ := fun z => Real.smoothTransition (2 * ‖z‖ - 1)
  let N : ℂ → ℂ →L[ℝ] ℂ := fun z => H (χ z, g (arg z))
  have hzero : ∀ z, χ z = 0 → N z = H (0, 0, 1, 0, 1) := fun z hz => by
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [N, H, g, em, hz, planeModel_apply, ofReal_zero, zero_mul, exp_zero, one_mul,
      zero_add, sub_zero]
    set a : ℝ := arg z
    rcases hs with rfl | rfl
    · have e : ∀ v : ℂ, (v.re : ℂ) + v.im * ((1 : ℤ) * I : ℂ) = v := fun v => by
        simp [re_add_im]
      rw [e, e, ← mul_assoc, ← exp_add]
      simp
    · have e : ∀ v : ℂ, (v.re : ℂ) + v.im * (((-1 : ℤ) : ℂ) * I) = starRingEnd ℂ v :=
        fun v => Complex.ext (by simp) (by simp)
      rw [e, e, map_mul, ← mul_assoc, ← exp_conj, ← exp_add]
      simp
  have hN : ContDiff ℝ ∞ N := contDiff_iff_contDiffAt.2 fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · refine contDiffAt_const.congr_of_eventuallyEq (?_ : ∀ᶠ u in 𝓝 0, N u = H (0, 0, 1, 0, 1))
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
      refine hzero u (Real.smoothTransition.zero_of_nonpos ?_)
      rw [mem_ball_zero_iff] at hu
      linarith
    · exact hH.contDiffAt.comp z ((Real.smoothTransition.contDiff.contDiffAt.comp z
        ((contDiffAt_const.mul (contDiffAt_norm ℝ hz)).sub contDiffAt_const)).prodMk
        (Complex.contDiffAt_periodic_arg hg hgp hz))
  refine ⟨-s * m, N, hN, fun z => ?_, fun t w => ?_⟩
  · refine injective_planeModel (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) ?_ (exp_ne_zero _)
    intro h
    have h1 : χ z * (d (arg z)).im + (1 - χ z) * s = 0 := by simpa [g] using h
    have h2 := hsd (arg z)
    have h3 : (s : ℝ) * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have h4 : χ z * ((s : ℝ) * (d (arg z)).im) + (1 - χ z) = 0 := by
      linear_combination (s : ℝ) * h1 - (1 - χ z) * h3
    have h5 : 0 ≤ χ z := Real.smoothTransition.nonneg _
    have h6 : χ z ≤ 1 := Real.smoothTransition.le_one _
    rcases h5.eq_or_lt with h7 | h7
    · rw [← h7] at h4; norm_num at h4
    · nlinarith [mul_pos h7 h2]
  · have hz : χ (exp (t * I)) = 1 :=
      Real.smoothTransition.one_of_one_le (by rw [norm_exp_ofReal_mul_I]; norm_num)
    have hga : g (arg (exp (t * I))) = g t := by
      rw [arg_exp_mul_I, toIocMod, zsmul_eq_mul, hgp.sub_int_mul_eq]
    simp only [N, hz, hga]
    simp only [H, planeModel_apply, hMd, hℓc, g, em, ofReal_one, one_mul, sub_self, zero_mul,
      add_zero, Circle.coe_exp, ← exp_add]

end Complex
