/-
The isoperimetric inequality for functions on a circle with several values.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Circles
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The isoperimetric inequality for weak curves

Over almost every circle the values of a weak curve form closed curves without order. Their enclosed
area is at most a constant times the square of their length: there is a smooth function of the real
part that is constant near all values and differs from the real part by at most a constant times the
length.

## Main results

* `EmbeddedContact.abs_integral_re_mul_im_le_of`: the inequality for one circle.
* `EmbeddedContact.exists_isoperimetric`: the inequality for almost every circle.
-/

open Complex MeasureTheory Metric Real Set
open scoped ContDiff

namespace EmbeddedContact

/-- Smooth functions that vanish near given points. -/
theorem exists_contDiff_eq_zero : ∃ B : ℝ, 0 ≤ B ∧ ∀ (N : ℕ) (a : Fin N → ℝ) (δ : ℝ), 0 < δ →
    ∃ M : ℝ → ℝ, ContDiff ℝ ∞ M ∧ (∀ t, 0 ≤ M t) ∧ (∀ t, M t ≤ 1) ∧
      (∀ j t, |t - a j| ≤ δ → M t = 0) ∧ (∀ t, (∀ j, 2 * δ ≤ |t - a j|) → M t = 1) ∧
        ∀ t, |deriv M t| ≤ B * N / δ := by
  set f : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set g : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  obtain ⟨B, hB⟩ := (f.contDiff.continuous_deriv
    (n := 1) (by simp)).bounded_above_of_compact_support f.hasCompactSupport.deriv
  obtain ⟨D, hD⟩ := (g.contDiff.continuous_deriv
    (n := 1) (by simp)).bounded_above_of_compact_support g.hasCompactSupport.deriv
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  refine ⟨B * D, by positivity, fun N a δ hδ => ?_⟩
  set S : ℝ → ℝ := fun t => ∑ j, g ((t - a j) / δ) with hS
  have hSd (t : ℝ) : HasDerivAt S (∑ j, deriv g ((t - a j) / δ) * (1 / δ)) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact HasDerivAt.comp (h₂ := g) (h := fun t => (t - a j) / δ) t
      (g.contDiff.differentiable (n := 1) (by simp)).differentiableAt.hasDerivAt
      (((hasDerivAt_id t).sub_const (a j)).div_const δ)
  refine ⟨fun t => f (S t), ?_, fun t => f.nonneg, fun t => f.le_one, fun j t ht => ?_,
    fun t ht => ?_, fun t => ?_⟩
  · exact f.contDiff.comp (ContDiff.sum fun j _ => g.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const δ))
  · refine f.zero_of_le_dist ?_
    have h1 : g ((t - a j) / δ) = 1 := g.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_div, abs_of_pos hδ, div_le_one hδ]
      exact ht)
    have h2 : 1 ≤ S t := by
      rw [← h1]
      exact Finset.single_le_sum (f := fun j => g ((t - a j) / δ)) (fun _ _ => g.nonneg)
        (Finset.mem_univ j)
    rw [Real.dist_eq, sub_zero]
    exact h2.trans (le_abs_self _)
  · have h1 : S t = 0 := Finset.sum_eq_zero fun j _ => g.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hδ, le_div_iff₀ hδ]
      exact ht j)
    exact f.one_of_mem_closedBall (by simp [h1, f.rIn_pos.le])
  · have h1 : HasDerivAt (fun t => f (S t))
        (deriv f (S t) * ∑ j, deriv g ((t - a j) / δ) * (1 / δ)) t :=
      ((f.contDiff.differentiable (n := 1) (by simp)).differentiableAt.hasDerivAt).comp t (hSd t)
    rw [h1.deriv, abs_mul]
    have h2 : |∑ j, deriv g ((t - a j) / δ) * (1 / δ)| ≤ ∑ _j : Fin N, D * (1 / δ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_of_pos (one_div_pos.2 hδ)]
      gcongr
      exact hD _
    calc |deriv f (S t)| * _ ≤ B * ∑ _j : Fin N, D * (1 / δ) := by
          gcongr
          exact hB _
      _ = B * D * N / δ := by
          simp
          ring

/-- Smooth functions that are constant near given points, and near the identity. -/
theorem exists_contDiff_deriv_eq_zero {N : ℕ} (a : Fin N → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ j t, |t - a j| ≤ δ → deriv φ t = 0) ∧
      ∀ t, |φ t - t| ≤ 4 * N * δ := by
  obtain ⟨B, -, hB⟩ := exists_contDiff_eq_zero
  obtain ⟨M, hM, hM0, hM1, hMa, hMb, -⟩ := hB N a δ hδ
  have h1 (t : ℝ) : HasDerivAt (fun t => ∫ u in (0 : ℝ)..t, M u) (M t) t :=
    hM.continuous.integral_hasStrictDerivAt 0 t |>.hasDerivAt
  have h2 : deriv (fun t => ∫ u in (0 : ℝ)..t, M u) = M := funext fun t => (h1 t).deriv
  refine ⟨fun t => ∫ u in (0 : ℝ)..t, M u, ?_, fun j t ht => ?_, fun t => ?_⟩
  · rw [contDiff_infty_iff_deriv, h2]
    exact ⟨fun t => (h1 t).differentiableAt, hM⟩
  · rw [h2, hMa j t ht]
  · have h3 : (∫ u in (0 : ℝ)..t, M u) - t = ∫ u in (0 : ℝ)..t, (M u - 1) := by
      rw [intervalIntegral.integral_sub (hM.continuous.intervalIntegrable _ _) (by simp)]
      simp
    rw [h3]
    have h4 (u : ℝ) :
        ‖M u - 1‖ ≤ ∑ j, (closedBall (a j) (2 * δ)).indicator (fun _ => (1 : ℝ)) u := by
      by_cases hu : ∀ j, 2 * δ ≤ |u - a j|
      · rw [hMb u hu, sub_self, norm_zero]
        exact Finset.sum_nonneg fun j _ => indicator_nonneg (fun _ _ => zero_le_one) _
      · push Not at hu
        obtain ⟨j, hj⟩ := hu
        have h5 : ‖M u - 1‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_le]
          constructor <;> linarith [hM0 u, hM1 u]
        calc ‖M u - 1‖ ≤ (closedBall (a j) (2 * δ)).indicator (fun _ => (1 : ℝ)) u := by
              rwa [indicator_of_mem (by rw [mem_closedBall, Real.dist_eq]; exact hj.le)]
          _ ≤ _ := Finset.single_le_sum (f := fun j => (closedBall (a j) (2 * δ)).indicator
            (fun _ => (1 : ℝ)) u) (fun j _ => indicator_nonneg (fun _ _ => zero_le_one) _)
            (Finset.mem_univ j)
    have h5 (j : Fin N) : Integrable ((closedBall (a j) (2 * δ)).indicator (fun _ => (1 : ℝ))) :=
      (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const
        measure_closedBall_lt_top.ne)
    have h6 : Integrable fun u => ∑ j, (closedBall (a j) (2 * δ)).indicator (fun _ => (1 : ℝ)) u :=
      integrable_finsetSum _ fun j _ => h5 j
    rw [← Real.norm_eq_abs]
    calc ‖∫ u in (0 : ℝ)..t, (M u - 1)‖ ≤ ∫ u in uIoc 0 t, ‖M u - 1‖ :=
          intervalIntegral.norm_integral_le_integral_norm_uIoc
      _ ≤ ∫ u in uIoc 0 t, ∑ j, (closedBall (a j) (2 * δ)).indicator (fun _ => (1 : ℝ)) u :=
          integral_mono_of_nonneg (.of_forall fun u => norm_nonneg _) h6.integrableOn
            (.of_forall h4)
      _ ≤ ∫ u, ∑ j, (closedBall (a j) (2 * δ)).indicator (fun _ => (1 : ℝ)) u :=
          setIntegral_le_integral h6 (.of_forall fun u => (norm_nonneg _).trans (h4 u))
      _ = 4 * N * δ := by
          rw [integral_finsetSum _ fun j _ => h5 j]
          simp only [integral_indicator measurableSet_closedBall]
          simp [hδ.le]
          ring

/-- The isoperimetric inequality for closed curves without order: `Y t i` are `N` points with
the derivatives `T t i`, and all of them are near the points `a j` at one time. -/
theorem abs_integral_re_mul_im_le_of {N : ℕ} {Y T : ℝ → Fin N → ℂ} {n M φ : ℝ → ℝ} {a : Fin N → ℝ}
    {δ B D c t₀ : ℝ} (hn : IntervalIntegrable n volume (-π) π) (hT : ∀ t, ∑ i, ‖T t i‖ ≤ n t)
    (hM : ∀ t, 0 ≤ M t) (hMa : ∀ j t, |t - a j| ≤ δ → M t = 0)
    (hM1 : ∀ t, M t < 1 → ∃ j, |t - a j| ≤ 2 * δ) (hM' : ∀ t, |deriv M t| ≤ B)
    (hB : B * ∫ t in (-π)..π, n t < 1) (hφa : ∀ j t, |t - a j| ≤ 2 * δ → deriv φ t = 0)
    (hφ : ∀ t, |φ t - t| ≤ D)
    (h0 : IntervalIntegrable (fun t => ∑ i, deriv M (Y t i).re * (T t i).re) volume (-π) π)
    (h1 : ∀ᵐ t ∂(volume.restrict (Ioc (-π) π)), ∑ i, M (Y t i).re =
      c + ∫ u in (-π)..t, ∑ i, deriv M (Y u i).re * (T u i).re)
    (ht₀ : t₀ ∈ Ioc (-π) π) (h2 : ∑ i, M (Y t₀ i).re =
      c + ∫ u in (-π)..t₀, ∑ i, deriv M (Y u i).re * (T u i).re)
    (h3 : ∀ j, |(Y t₀ j).re - a j| ≤ δ)
    (h4 : ∫ t in (-π)..π, ∑ i, (deriv φ (Y t i).re * (T t i).re * (Y t i).im +
      φ (Y t i).re * (T t i).im) = 0)
    (h5 : IntervalIntegrable (fun t => ∑ i, (deriv φ (Y t i).re * (T t i).re * (Y t i).im +
      φ (Y t i).re * (T t i).im)) volume (-π) π)
    (h6 : IntervalIntegrable (fun t => ∑ i, (Y t i).re * (T t i).im) volume (-π) π) :
    |∫ t in (-π)..π, ∑ i, (Y t i).re * (T t i).im| ≤ D * ∫ t in (-π)..π, n t := by
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hφ 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hM' 0)
  have hn0 (t : ℝ) : 0 ≤ n t := (Finset.sum_nonneg fun i _ => norm_nonneg _).trans (hT t)
  -- all points stay near the points `a j`
  have h7 : ∀ᵐ t ∂(volume.restrict (Ioc (-π) π)), ∀ i, deriv φ (Y t i).re = 0 := by
    filter_upwards [h1, ae_restrict_mem measurableSet_Ioc] with t ht htπ i
    have e1 : ∑ i, M (Y t₀ i).re = 0 := Finset.sum_eq_zero fun i _ => hMa i _ (h3 i)
    have e2 : ∑ i, M (Y t i).re = ∫ u in t₀..t, ∑ i, deriv M (Y u i).re * (T u i).re := by
      have e3 {t : ℝ} (ht : t ∈ Ioc (-π) π) : IntervalIntegrable
          (fun t => ∑ i, deriv M (Y t i).re * (T t i).re) volume (-π) t :=
        h0.mono_set (by
          rw [uIcc_of_le hπ, uIcc_of_le ht.1.le]
          exact Icc_subset_Icc_right ht.2)
      rw [← intervalIntegral.integral_interval_sub_left (e3 htπ) (e3 ht₀)]
      linarith
    have e4 :
        ‖∫ u in t₀..t, ∑ i, deriv M (Y u i).re * (T u i).re‖ ≤ B * ∫ t in (-π)..π, n t := by
      have e5 : uIoc t₀ t ⊆ Ioc (-π) π := fun u hu =>
        ⟨(lt_min ht₀.1 htπ.1).trans hu.1, hu.2.trans (max_le ht₀.2 htπ.2)⟩
      rw [intervalIntegral.integral_of_le hπ, ← integral_const_mul]
      refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
      calc ∫ u in uIoc t₀ t, ‖∑ i, deriv M (Y u i).re * (T u i).re‖ ≤
            ∫ u in uIoc t₀ t, B * n u := by
            refine integral_mono_of_nonneg (.of_forall fun u => norm_nonneg _)
              ((hn.1.mono_set e5).const_mul B) (.of_forall fun u => ?_)
            refine (norm_sum_le _ _).trans ?_
            calc ∑ i, ‖deriv M (Y u i).re * (T u i).re‖ ≤ ∑ i, B * ‖T u i‖ :=
                  Finset.sum_le_sum fun i _ => by
                    rw [norm_mul]
                    gcongr
                    · exact hM' _
                    · exact abs_re_le_norm _
              _ ≤ B * n u := by
                  rw [← Finset.mul_sum]
                  gcongr
                  exact hT u
        _ ≤ ∫ u in Ioc (-π) π, B * n u :=
            setIntegral_mono_set (hn.1.const_mul B) (.of_forall fun u => mul_nonneg hB0 (hn0 u))
              e5.eventuallyLE
    have e5 : M (Y t i).re < 1 := by
      calc M (Y t i).re ≤ ∑ i, M (Y t i).re :=
            Finset.single_le_sum (f := fun i => M (Y t i).re) (fun i _ => hM _) (Finset.mem_univ i)
        _ < 1 := by
            rw [e2]
            exact (Real.le_norm_self _).trans_lt (e4.trans_lt hB)
    obtain ⟨j, hj⟩ := hM1 _ e5
    exact hφa j _ hj
  have h8 : ∫ t in (-π)..π, ∑ i, (Y t i).re * (T t i).im =
      ∫ t in (-π)..π, ∑ i, ((Y t i).re - φ (Y t i).re) * (T t i).im := by
    rw [← sub_zero (∫ t in (-π)..π, ∑ i, (Y t i).re * (T t i).im), ← h4,
      ← intervalIntegral.integral_sub h6 h5]
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le hπ]
    filter_upwards [h7] with t ht
    simp only [ht, zero_mul, zero_add, sub_mul, Finset.sum_sub_distrib]
  rw [h8, ← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le hπ (.of_forall fun t _ => ?_) (hn.const_mul D)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖((Y t i).re - φ (Y t i).re) * (T t i).im‖ ≤ ∑ i, D * ‖T t i‖ :=
        Finset.sum_le_sum fun i _ => by
          rw [norm_mul, norm_sub_rev]
          gcongr
          · exact hφ _
          · exact abs_im_le_norm _
    _ ≤ D * n t := by
        rw [← Finset.mul_sum]
        gcongr
        exact hT t

theorem sq_integral_le {f : ℝ → ℝ} (hf : IntervalIntegrable f volume (-π) π)
    (hf2 : IntervalIntegrable (fun t => f t ^ 2) volume (-π) π) :
    (∫ t in (-π)..π, f t) ^ 2 ≤ 2 * π * ∫ t in (-π)..π, f t ^ 2 := by
  set m : ℝ := (∫ t in (-π)..π, f t) / (2 * π) with hm
  have h1 : 0 ≤ ∫ t in (-π)..π, (f t - m) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun t _ => sq_nonneg _
  have h2 : ∫ t in (-π)..π, (f t - m) ^ 2 =
      (∫ t in (-π)..π, f t ^ 2) - 2 * m * (∫ t in (-π)..π, f t) + 2 * π * m ^ 2 := by
    have h3 : ∀ t, (f t - m) ^ 2 = f t ^ 2 - 2 * m * f t + m ^ 2 := fun t => by ring
    simp only [h3]
    rw [intervalIntegral.integral_add (hf2.sub (hf.const_mul _)) (by simp),
      intervalIntegral.integral_sub hf2 (hf.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h4 : ∫ t in (-π)..π, f t = 2 * π * m := by
    rw [hm]
    field_simp
  rw [h2, h4] at h1
  rw [h4]
  nlinarith [Real.pi_pos]

/-- The derivative of a function of the real part. -/
theorem fderiv_comp_re {M : ℝ → ℝ} (hM : ContDiff ℝ ∞ M) (z w : ℂ) :
    fderiv ℝ (fun z : ℂ => M z.re) z w = deriv M z.re * w.re := by
  have h1 : HasFDerivAt (fun z : ℂ => M z.re) (deriv M z.re • reCLM) z :=
    HasDerivAt.comp_hasFDerivAt z (hM.differentiable (by simp)).differentiableAt.hasDerivAt
      reCLM.hasFDerivAt
  rw [h1.fderiv]
  simp

/-- The derivative of a function of the real part times the imaginary part. -/
theorem fderiv_comp_re_mul_im {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (z w : ℂ) :
    fderiv ℝ (fun z : ℂ => φ z.re * z.im) z w = deriv φ z.re * w.re * z.im + φ z.re * w.im := by
  have h1 : HasFDerivAt (fun z : ℂ => φ z.re) (deriv φ z.re • reCLM) z :=
    HasDerivAt.comp_hasFDerivAt z (hφ.differentiable (by simp)).differentiableAt.hasDerivAt
      reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℂ => φ z.re * z.im) _ z := h1.mul imCLM.hasFDerivAt
  rw [h2.fderiv]
  simp
  ring

/-- **The isoperimetric inequality** for weak curves on almost every circle. -/
theorem exists_isoperimetric (N : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {R : ℝ} {y : ℂ → Fin N → ℂ} {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ},
      IsWeakCurve J R y y' → ∀ {x₀ : ℂ} {r : ℝ}, ball x₀ r ⊆ ball 0 2 → ∀ᵐ s, s ∈ Ioo 0 r →
        |∫ t in (-π)..π, ∑ i, (y (circleMap x₀ s t) i).re *
            (y' (circleMap x₀ s t) i (circleMap 0 s t * I)).im| ≤
          C * s ^ 2 * ∫ t in (-π)..π, ∑ i, ‖y' (circleMap x₀ s t) i‖ ^ 2 := by
  obtain ⟨B, hB0, hB⟩ := exists_contDiff_eq_zero
  set a : ℕ → Fin N → ℝ := TopologicalSpace.denseSeq (Fin N → ℝ) with ha
  have h2 (m : ℤ) : (0 : ℝ) < 2 ^ m := by positivity
  choose M hM hM0 hM1 hMa hMb hM' using fun (k : ℕ) (m : ℤ) => hB N (a k) (2 ^ m) (h2 m)
  choose φ hφ hφa hφb using fun (k : ℕ) (m : ℤ) =>
    exists_contDiff_deriv_eq_zero (a k) (mul_pos two_pos (h2 m))
  refine ⟨16 * N * (B * N + 1) * (2 * π * N), by positivity, fun {J R y y'} h {x₀ r} hr => ?_⟩
  have hF (k : ℕ) (m : ℤ) : ContDiff ℝ ∞ fun z : ℂ => M k m z.re := (hM k m).comp reCLM.contDiff
  have hH (k : ℕ) (m : ℤ) : ContDiff ℝ ∞ fun z : ℂ => φ k m z.re * z.im :=
    ((hφ k m).comp reCLM.contDiff).mul imCLM.contDiff
  have e1 := fun k m => h.ae_exists_ae_eq hr (hF k m)
  have e2 := fun k m => h.ae_exists_ae_eq hr (hH k m)
  have e3 := fun k m => ae_intervalIntegrable_circleMap
    ((h.integrableOn_sum_apply_mul ((hF k m).continuous_fderiv (by simp)) x₀).mono_set hr)
  have e4 := fun k m => ae_intervalIntegrable_circleMap
    ((h.integrableOn_sum_apply_mul ((hH k m).continuous_fderiv (by simp)) x₀).mono_set hr)
  have e5 := ae_intervalIntegrable_circleMap
    ((h.integrableOn_sum_apply_mul (G := fun z => z.re • imCLM) (by fun_prop) x₀).mono_set hr)
  have e6 := ae_intervalIntegrable_circleMap (h.integrableOn.mono_set hr)
  have e7 := ae_intervalIntegrable_circleMap ((h.integrableOn_sum (g := fun _ A => ‖A‖) (C := 1)
    (by fun_prop) fun z A _ => by
      rw [abs_norm, one_mul]
      nlinarith [sq_nonneg (‖A‖ - 1), norm_nonneg A]).mono_set hr)
  simp only [fderiv_comp_re, fderiv_comp_re_mul_im, hM, hφ] at e1 e2 e3 e4
  filter_upwards [ae_all_iff.2 fun k => ae_all_iff.2 (e1 k),
    ae_all_iff.2 fun k => ae_all_iff.2 (e2 k), ae_all_iff.2 fun k => ae_all_iff.2 (e3 k),
    ae_all_iff.2 fun k => ae_all_iff.2 (e4 k), e5, e6, e7] with s i1 i2 i3 i4 i5 i6 i7 hs
  replace i1 := fun k m => i1 k m hs
  replace i2 := fun k m => i2 k m hs
  replace i3 := fun k m => i3 k m hs
  replace i4 := fun k m => i4 k m hs
  specialize i5 hs
  specialize i6 hs
  specialize i7 hs
  simp only [circleMap_sub_center, smul_apply, imCLM_apply, smul_eq_mul] at i3 i4 i5
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  set n : ℝ → ℝ := fun t => s * ∑ i, ‖y' (circleMap x₀ s t) i‖ with hn
  have hnI : IntervalIntegrable n volume (-π) π := i7.const_mul s
  have hT (t : ℝ) : ∑ i, ‖y' (circleMap x₀ s t) i (circleMap 0 s t * I)‖ ≤ n t := by
    simp only [hn, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ((y' _ i).le_opNorm _).trans ?_
    rw [norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_pos hs.1, mul_comm]
  have hn0 (t : ℝ) : 0 ≤ n t := (Finset.sum_nonneg fun i _ => norm_nonneg _).trans (hT t)
  set L : ℝ := ∫ t in (-π)..π, n t with hL
  have hL0 : 0 ≤ L := intervalIntegral.integral_nonneg hπ fun t _ => hn0 t
  have key : |∫ t in (-π)..π, ∑ i, (y (circleMap x₀ s t) i).re *
      (y' (circleMap x₀ s t) i (circleMap 0 s t * I)).im| ≤ 16 * N * (B * N + 1) * L ^ 2 := by
    rcases hL0.eq_or_lt with h0 | h0
    · rw [← h0, zero_pow two_ne_zero, mul_zero, h0, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hπ (.of_forall fun t _ => ?_) hnI
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans (hT t)
      rw [norm_mul]
      refine (mul_le_mul ((abs_re_le_norm _).trans (h.norm_le_one _ i)) (abs_im_le_norm _)
        (abs_nonneg _) zero_le_one).trans (one_mul _).le
    · obtain ⟨m, hm1, hm2⟩ := exists_mem_Ico_zpow (show 0 < (B * N + 1) * L by positivity)
        (one_lt_two (α := ℝ))
      choose c hc using fun k => (i1 k (m + 1)).2
      have : (ae (volume.restrict (Ioc (-π) π))).NeBot := by
        rw [ae_restrict_neBot]
        simp [Real.pi_pos]
      obtain ⟨t₀, ht₀, ht₀π⟩ := ((ae_all_iff.2 hc).and (ae_restrict_mem measurableSet_Ioc)).exists
      obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq (Fin N → ℝ)).exists_dist_lt
        (fun j => (y (circleMap x₀ s t₀) j).re) (h2 (m + 1))
      have e8 : (2 : ℝ) ^ (m + 1) ≤ 2 * ((B * N + 1) * L) := by
        rw [zpow_add_one₀ two_ne_zero, mul_comm]
        gcongr
      refine (abs_integral_re_mul_im_le_of (Y := fun t => y (circleMap x₀ s t))
        (T := fun t i => y' (circleMap x₀ s t) i (circleMap 0 s t * I)) hnI hT (hM0 k (m + 1))
        (hMa k (m + 1)) (fun t ht => ?_) (hM' k (m + 1)) ?_ (hφa k (m + 1)) (hφb k (m + 1))
        (i3 k (m + 1)) (hc k) ht₀π (ht₀ k) (fun j => ?_) (i2 k (m + 1)).1 (i4 k (m + 1))
        i5).trans ?_
      · by_contra h3
        push Not at h3
        exact ht.ne (hMb k (m + 1) t fun j => (h3 j).le)
      · rw [← hL, div_mul_eq_mul_div, div_lt_one (h2 _)]
        nlinarith
      · rw [← Real.dist_eq]
        exact (dist_le_pi_dist (fun j => (y (circleMap x₀ s t₀) j).re) (a k) j).trans hk.le
      · calc 4 * N * (2 * 2 ^ (m + 1)) * L ≤ 4 * N * (2 * (2 * ((B * N + 1) * L))) * L := by gcongr
          _ = 16 * N * (B * N + 1) * L ^ 2 := by ring
  have h3 : L ^ 2 ≤ 2 * π * ∫ t in (-π)..π, s ^ 2 * (N * ∑ i, ‖y' (circleMap x₀ s t) i‖ ^ 2) := by
    have e8 (t : ℝ) : n t ^ 2 ≤ s ^ 2 * (N * ∑ i, ‖y' (circleMap x₀ s t) i‖ ^ 2) := by
      simp only [hn, mul_pow]
      gcongr
      simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
        (f := fun i => ‖y' (circleMap x₀ s t) i‖)
    have e9 := (i6.const_mul (N : ℝ)).const_mul (s ^ 2)
    have e10 : IntervalIntegrable (fun t => n t ^ 2) volume (-π) π :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hπ).2 (Integrable.mono' e9.1
        (hnI.1.aestronglyMeasurable.pow 2) (.of_forall fun t => by
          rw [Real.norm_eq_abs, abs_sq]
          exact e8 t))
    refine (sq_integral_le hnI e10).trans ?_
    gcongr
    exact intervalIntegral.integral_mono_on hπ e10 e9 fun t _ => e8 t
  calc _ ≤ 16 * N * (B * N + 1) * L ^ 2 := key
    _ ≤ 16 * N * (B * N + 1) *
        (2 * π * ∫ t in (-π)..π, s ^ 2 * (N * ∑ i, ‖y' (circleMap x₀ s t) i‖ ^ 2)) := by gcongr
    _ = _ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        ring

end EmbeddedContact
