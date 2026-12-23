/-
Elliptic estimates on a compact Riemann surface with boundary.
-/
import Canon.Lemmas.BareCurves.Linear.EdgeEstimate
import Canon.Lemmas.BareCurves.Linear.Operator
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.CompactFamily

/-!
# Elliptic estimates on a compact surface

The norm of a function with derivative in `L⁴` that is real on the boundary is bounded by its
supremum and by the norm of `dw + i dw ∘ i`.  Such functions are Hölder continuous of exponent one
half, so the inclusion in the continuous functions is compact.

## Main results

* `BareCurves.exists_norm_le`: the elliptic estimate.
* `BareCurves.isCompactOperator_inclusion`: the inclusion in the continuous functions is compact.
-/

open Filter MeasureTheory Metric Set SkeinCount Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace BareCurves

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {n : ℕ}

/-- **The derivative** in a chart is bounded by the function and by `dw + i dw ∘ i`. -/
theorem exists_norm_gradient_le (n : ℕ) (x : S) : ∃ C : ℝ≥0, ∀ w : realFunctions S n,
    ‖pull x (gradient x w)‖ ≤
      C * (‖toMap w‖ + ‖pull x (component x (dbarForm w))‖) := by
  have hχ := (contDiffOn_indicator (bump x).contMDiff (bump x).hasCompactSupport
    (bump x).tsupport_subset_extChartAt_source fun p hp => image_eq_zero_of_notMem_tsupport hp)
  obtain ⟨C, hC⟩ := exists_eLpNorm_smul_fderivWithin_le n (isCompact_piece x)
    ((piece_subset x).trans (region_subset x)) (hχ.of_le (by simp)) fun q hq => by
      by_cases h : q ∈ region x
      · rw [indicator_of_mem h]
        exact image_eq_zero_of_notMem_tsupport (f := bump x) fun h' => hq ⟨_, h', coord_param h⟩
      · exact indicator_of_notMem h _
  refine ⟨C, fun w => ?_⟩
  have h1 := hC (w.1 ∘ param x) ‖toMap w‖₊ (fun q hq => ((contDiffOn_comp_param w.2.1 x q
    (piece_subset x hq)).mono_of_mem_nhdsWithin (region_mem_nhdsWithin
      (piece_subset x hq))).of_le (by simp)) (fun t k ht => w.2.2 _
        ((param_mem_boundary_iff (piece_subset x ht)).2 rfl) k)
    fun q _ => (toMap w).norm_coe_le_norm _
  have e1 : ‖pull x (gradient x w)‖ₑ = eLpNorm (fun q => (region x).indicator (bump x ∘ param x) q •
      fderivWithin ℝ (w.1 ∘ param x) halfPlane q) 4 (volume.restrict (piece x)) := by
    rw [enorm_pull]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem (isCompact_piece x).measurableSet] with q hq
    rw [indicator_of_mem (piece_subset x hq)]
    exact congrArg (fun r => bump x (param x q) • fderivWithin ℝ (w.1 ∘ param x) halfPlane r)
      (coord_param (piece_subset x hq))
  have e2 : ‖pull x (component x (dbarForm w))‖ₑ =
      eLpNorm (fun q => (region x).indicator (bump x ∘ param x) q •
        (fderivWithin ℝ (w.1 ∘ param x) halfPlane q (1, 0) +
          Complex.I • fderivWithin ℝ (w.1 ∘ param x) halfPlane q (0, 1))) 4
            (volume.restrict (piece x)) := by
    rw [enorm_pull]
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_restrict_mem (isCompact_piece x).measurableSet] with q hq
    rw [indicator_of_mem (piece_subset x hq)]
    exact congrArg (bump x (param x q) • ·) (dbar_inward (piece_subset x hq)
      (w.2.1.mdifferentiable (by simp) _))
  rw [← e1, ← e2, enorm_eq_nnnorm, enorm_eq_nnnorm] at h1
  exact_mod_cast (show ‖pull x (gradient x w)‖₊ ≤ C * (‖toMap w‖₊ +
    ‖pull x (component x (dbarForm w))‖₊) by exact_mod_cast h1)

variable (S n) in
/-- **The elliptic estimate.** -/
theorem exists_norm_le : ∃ C : ℝ, ∀ u : MapSpace S n,
    ‖u‖ ≤ C * (‖inclusion S n u‖ + ‖operator 0 u‖) := by
  choose C hC using fun x : Centre S => exists_norm_gradient_le n x.1
  refine ⟨∑ x, (C x : ℝ) + 1, fun u => (denseRange_ofMap S n).induction_on u
    (isClosed_le continuous_norm (continuous_const.mul ((inclusion S n).continuous.norm.add
      (operator 0).continuous.norm))) fun w => ?_⟩
  have h0 : 0 ≤ ‖toMap w‖ + ‖operator 0 (ofMap S n w)‖ := by positivity
  have h1 : (0 : ℝ) ≤ ∑ x, (C x : ℝ) := by positivity
  refine norm_map_le ?_ fun x => ?_
  · refine (le_add_of_nonneg_right (norm_nonneg _)).trans (le_mul_of_one_le_left h0 ?_)
    linarith
  · refine (hC x w).trans (mul_le_mul ?_ (add_le_add le_rfl ?_) (by positivity) (by positivity))
    · exact (Finset.single_le_sum (f := fun x => (C x : ℝ)) (fun x _ => (C x).2)
        (Finset.mem_univ x)).trans (by linarith)
    · rw [operator_zero_ofMap]
      exact norm_chartForm_le x (ofForm S n (dbarForm w))

/-- **The oscillation** of functions with derivative in `L⁴`. -/
theorem exists_eventually_norm_sub_le (n : ℕ) (p₀ : S) : ∃ (x : S) (C : ℝ≥0),
    p₀ ∈ (extChartAt (𝓡∂ 2) x).source ∧ ∀ᶠ p in 𝓝 p₀, ∀ u : MapSpace S n,
      ‖inclusion S n u p - inclusion S n u p₀‖ ≤ C * ‖u‖ * √‖coord x p - coord x p₀‖ := by
  obtain ⟨x, r, hr, hp₀, hpr, h1⟩ := exists_ball_subset p₀
  obtain ⟨C, hC⟩ := exists_norm_sub_le (Fin n → ℂ) (coord_mem_halfPlane x.1 p₀) hr
  refine ⟨x.1, C, hp₀, ?_⟩
  have h2 : ∀ᶠ p in 𝓝 p₀, coord x.1 p ∈ ball (coord x.1 p₀) r :=
    ((continuousOn_coord x.1).continuousAt (extChartAt_source_mem_nhds' hp₀)).eventually
      (ball_mem_nhds _ hr)
  filter_upwards [h2, extChartAt_source_mem_nhds' (I := 𝓡∂ 2) hp₀] with p hp hps u
  refine (denseRange_ofMap S n).induction_on u (isClosed_le (by fun_prop) (by fun_prop)) fun w => ?_
  have h0 : ‖pull x.1 (gradient x.1 w)‖₊ ≤ ‖ofMap S n w‖₊ := norm_chartGradient_le x (ofMap S n w)
  have h3 : eLpNorm (fderivWithin ℝ (w.1 ∘ param x.1) halfPlane) 4
      (volume.restrict (halfPlane ∩ ball (coord x.1 p₀) r)) ≤ ‖ofMap S n w‖₊ := by
    calc _ = eLpNorm (gradient x.1 w ∘ param x.1) 4
          (volume.restrict (halfPlane ∩ ball (coord x.1 p₀) r)) := by
          refine eLpNorm_congr_ae ?_
          filter_upwards [ae_restrict_mem (isClosed_halfPlane.measurableSet.inter
            isOpen_ball.measurableSet)] with q hq
          have h4 : gradient x.1 w (param x.1 q) = bump x.1 (param x.1 q) •
            fderivWithin ℝ (w.1 ∘ param x.1) halfPlane (coord x.1 (param x.1 q)) := rfl
          rw [Function.comp_apply, h4, h1 q hq, one_smul, coord_param (piece_subset x.1 (hpr hq))]
      _ ≤ ‖pull x.1 (gradient x.1 w)‖ₑ := by
          rw [enorm_pull]
          exact eLpNorm_mono_measure _ (Measure.restrict_mono hpr le_rfl)
      _ ≤ _ := by exact_mod_cast h0
  have h5 := hC (w.1 ∘ param x.1) ‖ofMap S n w‖₊ (fun q hq => (((contDiffOn_comp_param w.2.1 x.1 q
    (piece_subset x.1 (hpr hq))).mono_of_mem_nhdsWithin (region_mem_nhdsWithin
      (piece_subset x.1 (hpr hq)))).of_le (by simp))) h3 (coord x.1 p₀)
        ⟨coord_mem_halfPlane x.1 p₀, mem_ball_self hr⟩ (coord x.1 p) ⟨coord_mem_halfPlane x.1 p, hp⟩
  simp only [Function.comp_apply, param_coord hp₀, param_coord hps] at h5
  exact h5

variable (S n) in
/-- **The inclusion in the continuous functions is compact.** -/
theorem isCompactOperator_inclusion : IsCompactOperator (inclusion S n) := by
  let φ : C(S, MapSpace S n →L[ℝ] Fin n → ℂ) :=
    ⟨fun p => (ContinuousMap.evalCLM ℝ p).comp (inclusion S n), by
      refine continuous_iff_continuousAt.2 fun p₀ => ?_
      obtain ⟨x, C, hx, h⟩ := exists_eventually_norm_sub_le n p₀
      refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
      have h1 : Tendsto (fun p => C * √‖coord x p - coord x p₀‖) (𝓝 p₀) (𝓝 0) := by
        have h2 : ContinuousAt (coord x) p₀ :=
          (continuousOn_coord x).continuousAt (extChartAt_source_mem_nhds' hx)
        have h3 : ContinuousAt (fun p => C * √‖coord x p - coord x p₀‖) p₀ := by fun_prop
        simpa using h3.tendsto
      refine squeeze_zero' (Eventually.of_forall fun p => norm_nonneg _) ?_ h1
      filter_upwards [h] with p hp
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      rw [mul_right_comm]
      exact hp u⟩
  exact FurtherTheory.Faithful.isCompactOperator_flipOperator φ

end BareCurves

end
