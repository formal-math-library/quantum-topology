/-
Dampings of constant sign that grow at most at their rate along the moving frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Cylinder.HomotopyDamping

/-!
# Dampings of constant sign

The trace of the velocity of the frames of interpolating data is bounded and zero outside the times
in `[0, 1]`.  So the exponential of a large multiple of a function of slope one there, with either
sign, is a damping which is constant early and late, as small as one likes and which grows at most
at the rate of itself times this trace.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_rateDamping`: the damping of a given sign.
-/

open Set Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

/-- A smooth function of slope one on `[0, 1]`, between zero and one in slope and constant before
`-1/2` and after `3/2`. -/
theorem exists_rampFunction : ∃ θ φ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, HasDerivAt θ (φ t) t) ∧
    (∀ t, 0 ≤ φ t) ∧ (∀ t ∈ Icc (0 : ℝ) 1, φ t = 1) ∧ (∀ t ≤ -(1 / 2 : ℝ), θ t = 0) ∧
      ∃ Θ, (∀ t, 0 ≤ θ t ∧ θ t ≤ Θ) ∧ ∀ t, 3 / 2 ≤ t → θ t = Θ := by
  set φ : ℝ → ℝ := fun t =>
    Real.smoothTransition (2 * t + 1) * Real.smoothTransition (3 - 2 * t)
  have hφ : ContDiff ℝ ∞ φ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have h0 : ∀ t, 0 ≤ φ t := fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  have hd : ∀ t, HasDerivAt (fun u => ∫ s in (-(1 / 2 : ℝ))..u, φ s) (φ t) t := fun t =>
    hφ.continuous.integral_hasStrictDerivAt (-(1 / 2)) t |>.hasDerivAt
  have hmono : Monotone fun u => ∫ s in (-(1 / 2 : ℝ))..u, φ s :=
    monotone_of_hasDerivAt_nonneg hd h0
  have hout : ∀ t ≤ -(1 / 2 : ℝ), φ t = 0 := fun t ht => by
    simp [φ, Real.smoothTransition.zero_of_nonpos (show 2 * t + 1 ≤ 0 by linarith)]
  have hout' : ∀ t, 3 / 2 ≤ t → φ t = 0 := fun t ht => by
    simp [φ, Real.smoothTransition.zero_of_nonpos (show 3 - 2 * t ≤ 0 by linarith)]
  have hleft : ∀ t ≤ -(1 / 2 : ℝ), (∫ s in (-(1 / 2 : ℝ))..t, φ s) = 0 := fun t ht => by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => hout s (by
      rw [uIcc_of_ge ht] at hs; exact hs.2), intervalIntegral.integral_zero]
  have hright : ∀ t, 3 / 2 ≤ t →
      (∫ s in (-(1 / 2 : ℝ))..t, φ s) = ∫ s in (-(1 / 2 : ℝ))..(3 / 2), φ s := fun t ht => by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hφ.continuous.intervalIntegrable _ (3 / 2)) (hφ.continuous.intervalIntegrable _ t),
      add_eq_left]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => hout' s (by
      rw [uIcc_of_le ht] at hs; exact hs.1), intervalIntegral.integral_zero]
  refine ⟨_, φ, ?_, hd, h0, fun t ht => ?_, hleft, _, fun t => ⟨?_, ?_⟩, hright⟩
  · rw [contDiff_infty_iff_deriv, show deriv (fun u => ∫ s in (-(1 / 2 : ℝ))..u, φ s) = φ from
      funext fun t => (hd t).deriv]
    exact ⟨fun t => (hd t).differentiableAt, hφ⟩
  · simp [φ, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * t + 1 by linarith [ht.1]),
      Real.smoothTransition.one_of_one_le (show 1 ≤ 3 - 2 * t by linarith [ht.2])]
  · rcases le_total t (-(1 / 2)) with h | h
    · exact (hleft t h).ge
    · exact (hleft _ le_rfl).ge.trans (hmono h)
  · rcases le_total (3 / 2) t with h | h
    · exact (hright t h).le
    · exact hmono h

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- The trace of the velocity of the frames is bounded on the cylinder. -/
theorem exists_abs_trace_pathVelocity_le :
    ∃ K, 0 ≤ K ∧ ∀ t x, |(pathVelocity e H.frame t x).trace| ≤ K := by
  have hJ := contMDiff_det_transition H.smooth_frame
  have hc : Continuous fun p : ℝ × M => (pathVelocity e H.frame p.1 p.2).trace := by
    refine ((contMDiff_timeDeriv hJ).continuous.div₀ hJ.continuous fun p =>
      (det_transition_pos e (H.frame p.1) p.2).ne').congr fun p => ?_
    simp only
    rw [(hasDerivAt_det_transition H.smooth_frame p.1 p.2).deriv,
      mul_div_cancel_right₀ _ (det_transition_pos e (H.frame p.1) p.2).ne']
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := M))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C|, abs_nonneg C, fun t x => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hC (t, x) ⟨ht, trivial⟩).trans (le_abs_self C)
  · rw [trace_pathVelocity_eq_zero H ht, abs_zero]
    exact abs_nonneg C

/-- **A damping of either sign.**  For `σ = ±1` and `δ > 0` there is a damping of the sign `σ`,
constant before `-2` and after `2` with values of size at most `δ`, which grows at most at the rate
of itself times the trace of the velocity of the frames. -/
theorem exists_rateDamping {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (d : ℝ → ℝ) (dm dp : ℝ), (∀ j, IsBddSmooth j d) ∧ (∀ t, t ≤ -2 → d t = dm) ∧
      (∀ t, 2 ≤ t → d t = dp) ∧
      (∀ t x, deriv d t ≤ d t * (pathVelocity e H.frame t x).trace) ∧
      0 < σ * dm ∧ |dm| ≤ δ ∧ 0 < σ * dp ∧ |dp| ≤ δ := by
  obtain ⟨θ, φ, hθ, hθd, hφ0, hφ1, hθl, Θ, hθb, hθr⟩ := exists_rampFunction
  obtain ⟨K, hK, hKb⟩ := exists_abs_trace_pathVelocity_le H
  set E : ℝ → ℝ := fun t => Real.exp (-(σ * K) * θ t - K * Θ)
  set d : ℝ → ℝ := fun t => σ * δ * E t
  have hd : ∀ t, HasDerivAt d (-(σ * K) * φ t * d t) t := fun t => by
    refine (((((hθd t).const_mul (-(σ * K))).sub_const (K * Θ)).exp).const_mul
      (σ * δ)).congr_deriv ?_
    simp only [d, E]
    ring
  have hsm : ∀ j, IsBddSmooth j d := fun j => by
    have h := isBddSmooth_of_eventually_const (h := fun t => d (t + 1 / 2))
      (p := σ * δ * Real.exp (-(σ * K) * 0 - K * Θ)) (q := σ * δ * Real.exp (-(σ * K) * Θ - K * Θ))
      ((contDiff_const.mul (((contDiff_const.mul hθ).sub contDiff_const).exp)).comp
        (contDiff_id.add contDiff_const))
      (fun t ht => by simp only [d, E, hθl (t + 1 / 2) (by linarith)])
      (fun t ht => by simp only [d, E, hθr (t + 1 / 2) (by linarith)]) j
    simpa using h.comp_sub_const (1 / 2)
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hpos : ∀ t, 0 < σ * d t := fun t => by
    have : σ * d t = δ * E t := by simp only [d]; linear_combination δ * E t * hσ2
    rw [this]
    exact mul_pos hδ (Real.exp_pos _)
  have habs : ∀ t, |d t| ≤ δ := fun t => by
    have hs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    simp only [d, abs_mul, hs, one_mul, abs_of_pos hδ, E, Real.abs_exp]
    refine mul_le_of_le_one_right hδ.le (Real.exp_le_one_iff.2 ?_)
    rcases hσ with rfl | rfl <;> nlinarith [hθb t, mul_le_mul_of_nonneg_left (hθb t).2 hK]
  refine ⟨d, d (-2), d 2, hsm, fun t ht => ?_, fun t ht => ?_, fun t x => ?_, hpos _, habs _,
    hpos _, habs _⟩
  · simp only [d, E, hθl t (by linarith), hθl (-2) (by norm_num)]
  · simp only [d, E, hθr t (by linarith), hθr 2 (by norm_num)]
  rw [(hd t).deriv]
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · have hV := abs_le.1 (hKb t x)
    have h := hpos t
    rw [hφ1 t ht, mul_one]
    rcases hσ with rfl | rfl
    · nlinarith [mul_le_mul_of_nonneg_right hV.1 (show 0 ≤ d t by linarith)]
    · nlinarith [mul_le_mul_of_nonneg_right hV.2 (show 0 ≤ -d t by linarith)]
  · rw [trace_pathVelocity_eq_zero H ht, mul_zero,
      show -(σ * K) * φ t * d t = -(K * φ t * (σ * d t)) by ring, neg_nonpos]
    exact mul_nonneg (mul_nonneg hK (hφ0 t)) (hpos t).le

end FarTopology.InstantonClosed.Cylinder

end
