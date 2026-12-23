/-
The Dirichlet problem on a disk of the plane and monotone limits of harmonic functions.
-/
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Harmonic functions on a disk with given boundary values

The Poisson integral of a continuous function on a circle is harmonic in the disk and tends to
the function at the circle.  The limit of an increasing sequence of harmonic functions on a disk,
bounded above, is harmonic.  These are the inputs of Perron's method.
-/

open Complex InnerProductSpace Metric Real Topology Filter Set MeasureTheory


namespace FloerAnalysis

variable {c : ℂ} {R : ℝ} {g : ℂ → ℝ}

/-- The Poisson kernel is non-negative for a pole inside the circle. -/
theorem poissonKernel_nonneg_on_sphere {w z : ℂ} (hw : w ∈ ball c R) (hz : z ∈ sphere c R) :
    0 ≤ poissonKernel c w z := by
  rw [mem_ball, dist_eq_norm] at hw
  rw [mem_sphere, dist_eq_norm] at hz
  rw [poissonKernel_def, hz]
  apply div_nonneg _ (sq_nonneg _)
  nlinarith [norm_nonneg (w - c)]

/-- The Poisson kernel with pole inside the circle is continuous along the circle. -/
theorem continuousOn_poissonKernel_sphere {w : ℂ} (hw : w ∈ ball c R) :
    ContinuousOn (poissonKernel c w) (sphere c |R|) := by
  rw [poissonKernel_eq_re_herglotzRieszKernel]
  exact continuous_re.comp_continuousOn (continuousOn_herglotzRieszKernel_sphere hw)

/-- The Poisson integral of an integrable function on a circle around the origin is harmonic in
the disk. -/
theorem harmonicOnNhd_circleAverage_poissonKernel (hg : CircleIntegrable g 0 R) :
    HarmonicOnNhd (fun w => circleAverage (poissonKernel 0 w • g) 0 R) (ball 0 R) := by
  intro w hw
  have hgC : CircleIntegrable (fun ζ => (g ζ : ℂ)) 0 R := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hg ⊢
    exact Complex.ofRealCLM.integrable_comp hg
  have hA := analyticOnNhd_circleAverage_herglotzRieszKernel_smul hgC w hw
  refine (harmonicAt_congr_nhds ?_).1 hA.harmonicAt_re
  filter_upwards [isOpen_ball.mem_nhds hw] with v hv
  rw [re_circleAverage_herglotzRieszKernel_smul hg hv, poissonKernel_eq_re_herglotzRieszKernel]

/-- The Poisson integral of a continuous function tends to it at the points of the circle around
the origin. -/
theorem tendsto_circleAverage_poissonKernel (hR : 0 < R) (hg : ContinuousOn g (sphere 0 R))
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ sphere (0 : ℂ) R) :
    Tendsto (fun w => circleAverage (poissonKernel 0 w • g) 0 R) (𝓝[ball 0 R] ζ₀) (𝓝 (g ζ₀)) := by
  have hab : |R| = R := abs_of_pos hR
  have hn : ‖ζ₀‖ = R := by simpa using hζ₀
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hg
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ζ₀ hζ₀)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousOn_iff.1 hg ζ₀ hζ₀ (ε / 2) (by linarith)
  set K : ℝ := 2 * M / δ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  -- the quadratic majorant, which is affine on the circle
  set A : ℂ → ℝ := fun z => ε / 2 + K * (2 * R ^ 2 - 2 * (starRingEnd ℂ ζ₀ * z).re) with hA
  have hAsphere : ∀ z ∈ sphere (0 : ℂ) R, |g z - g ζ₀| ≤ A z := by
    intro z hz
    have hzn : ‖z‖ = R := by simpa using hz
    have h2 : 2 * R ^ 2 - 2 * (starRingEnd ℂ ζ₀ * z).re = ‖z - ζ₀‖ ^ 2 := by
      have h1 : z.re * z.re + z.im * z.im = R ^ 2 := by
        rw [← hzn, Complex.sq_norm, Complex.normSq_apply]
      have h3 : ζ₀.re * ζ₀.re + ζ₀.im * ζ₀.im = R ^ 2 := by
        rw [← hn, Complex.sq_norm, Complex.normSq_apply]
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [mul_re, conj_re, conj_im, sub_re, sub_im]
      linear_combination -h1 - h3
    simp only [hA, h2]
    by_cases hd : dist z ζ₀ < δ
    · have := hδ' z hz hd
      rw [Real.dist_eq] at this
      nlinarith [sq_nonneg ‖z - ζ₀‖]
    · rw [not_lt, dist_eq_norm] at hd
      have h3 : 2 * M ≤ K * ‖z - ζ₀‖ ^ 2 := by
        rw [hK, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      have h4 := hM z hz
      have h5 := hM ζ₀ hζ₀
      rw [Real.norm_eq_abs] at h4 h5
      have h6 := abs_sub (g z) (g ζ₀)
      linarith
  have hAharm : HarmonicOnNhd A (closedBall 0 R) := by
    intro x _
    have h := (show AnalyticAt ℂ (fun z : ℂ => (((ε / 2 + K * (2 * R ^ 2) : ℝ) : ℂ) -
      (2 * K : ℝ) * (starRingEnd ℂ ζ₀ * z))) x by fun_prop).harmonicAt_re
    refine (harmonicAt_congr_nhds (Eventually.of_forall fun z => ?_)).1 h
    simp only [hA, sub_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero]
    ring
  have hA0 : A ζ₀ = ε / 2 := by
    have : (starRingEnd ℂ ζ₀ * ζ₀).re = R ^ 2 := by
      rw [← hn, Complex.sq_norm, Complex.normSq_apply, mul_re, conj_re, conj_im]
      ring
    simp only [hA, this]; ring
  have hAlt : ∀ᶠ w in 𝓝[ball 0 R] ζ₀, A w < ε := by
    have hc : Continuous A := by fun_prop
    exact ((hc.tendsto ζ₀).mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds (by rw [hA0]; linarith))
  filter_upwards [hAlt, self_mem_nhdsWithin] with w hwA hw
  have hP := continuousOn_poissonKernel_sphere hw
  have hg' : ContinuousOn g (sphere 0 |R|) := by rwa [hab]
  have hone : circleAverage (poissonKernel (0 : ℂ) w • fun _ => g ζ₀) 0 R = g ζ₀ :=
    (harmonicOnNhd_const (g ζ₀)).circleAverage_poissonKernel_smul hw
  have hAw : circleAverage (poissonKernel 0 w • A) 0 R = A w :=
    hAharm.circleAverage_poissonKernel_smul hw
  have hi : CircleIntegrable (poissonKernel 0 w • g) 0 R := (hP.smul hg').circleIntegrable'
  have hi₁ : CircleIntegrable (poissonKernel (0 : ℂ) w • fun _ => g ζ₀) 0 R :=
    (hP.smul continuousOn_const).circleIntegrable'
  have hi₂ : CircleIntegrable (poissonKernel 0 w • A) 0 R := by
    refine (hP.smul ?_).circleIntegrable'
    rw [hab]
    exact hAharm.continuousOn.mono sphere_subset_closedBall
  rw [Real.dist_eq]
  conv_lhs => rw [← hone, ← circleAverage_sub hi hi₁]
  refine lt_of_le_of_lt (le_trans abs_circleAverage_le_circleAverage_abs ?_) (hAw.trans_lt hwA)
  refine circleAverage_mono (hi.sub hi₁).abs hi₂ fun z hz => ?_
  rw [hab] at hz
  simp only [Pi.abs_apply, Pi.sub_apply, smul_eq_mul, Pi.mul_apply, ← mul_sub, abs_mul,
    abs_of_nonneg (poissonKernel_nonneg_on_sphere hw hz)]
  exact mul_le_mul_of_nonneg_left (hAsphere z hz) (poissonKernel_nonneg_on_sphere hw hz)

/-- Harmonicity is preserved by translations of the plane. -/
theorem harmonicAt_comp_sub_const {h : ℂ → ℝ} {x : ℂ} (a : ℂ) (hh : HarmonicAt h (x - a)) :
    HarmonicAt (fun z => h (z - a)) x := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hh.eventually
  obtain ⟨F, hF, hFe⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (show HarmonicOnNhd h (ball (x - a) ε) from fun y hy => hsub hy)
  have hA : AnalyticAt ℂ (fun z => F (z - a)) x :=
    (hF _ (mem_ball_self hε)).fun_comp (f := fun z => z - a) (by fun_prop)
  refine (harmonicAt_congr_nhds ?_).1 hA.harmonicAt_re
  filter_upwards [ball_mem_nhds x hε] with z hz
  exact hFe (by simpa [dist_eq_norm] using hz)

/-- **The Dirichlet problem on a disk**: a continuous function on the circle extends to a
continuous function on the closed disk that is harmonic in the open disk. -/
theorem exists_harmonicOnNhd_eqOn_sphere (hR : 0 < R) (hg : ContinuousOn g (sphere c R)) :
    ∃ h : ℂ → ℝ, ContinuousOn h (closedBall c R) ∧ HarmonicOnNhd h (ball c R) ∧
      EqOn h g (sphere c R) := by
  set g₀ : ℂ → ℝ := fun z => g (z + c)
  have hg₀ : ContinuousOn g₀ (sphere 0 R) :=
    hg.comp (by fun_prop) fun z hz => by simpa [dist_eq_norm] using hz
  have hint : CircleIntegrable g₀ 0 R := hg₀.circleIntegrable hR.le
  classical
  set P : ℂ → ℝ := fun w => if ‖w‖ < R then circleAverage (poissonKernel 0 w • g₀) 0 R else g₀ w
  have hPball : ∀ w ∈ ball (0 : ℂ) R, HarmonicAt P w := by
    intro w hw
    refine (harmonicAt_congr_nhds ?_).1 (harmonicOnNhd_circleAverage_poissonKernel hint w hw)
    filter_upwards [isOpen_ball.mem_nhds hw] with v hv
    simp only [mem_ball, dist_zero_right] at hv
    simp [P, hv]
  have hPcont : ContinuousOn P (closedBall 0 R) := by
    intro w hw
    rcases lt_or_eq_of_le (mem_closedBall.1 hw) with hlt | heq
    · exact (hPball w hlt).1.continuousAt.continuousWithinAt
    · have hws : w ∈ sphere (0 : ℂ) R := heq
      rw [← ball_union_sphere, continuousWithinAt_union]
      refine ⟨?_, ?_⟩
      · rw [ContinuousWithinAt, show P w = g₀ w by simp only [dist_zero_right] at heq; simp [P, heq]]
        refine (tendsto_circleAverage_poissonKernel hR hg₀ hws).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v hv
        simp only [mem_ball, dist_zero_right] at hv
        simp [P, hv]
      · refine (hg₀ w hws).congr (fun v hv => ?_) ?_
        · simp only [mem_sphere, dist_zero_right] at hv; simp [P, hv]
        · simp only [dist_zero_right] at heq; simp [P, heq]
  refine ⟨fun z => P (z - c), hPcont.comp (by fun_prop) (fun z hz => by
    simpa [dist_eq_norm] using hz), fun z hz => harmonicAt_comp_sub_const c (hPball _ (by
    simpa [dist_eq_norm] using hz)), fun z hz => ?_⟩
  have hz' : ‖z - c‖ = R := by simpa [dist_eq_norm] using hz
  simp [P, hz', g₀]

/-- The limit of an increasing sequence of harmonic functions on a disk that is bounded above is
harmonic. -/
theorem harmonicOnNhd_of_monotone_tendsto {h : ℕ → ℂ → ℝ} {H : ℂ → ℝ} {M : ℝ}
    (hh : ∀ n, HarmonicOnNhd (h n) (ball c R))
    (hmono : ∀ x ∈ ball c R, Monotone fun n => h n x) (hM : ∀ x ∈ ball c R, H x ≤ M)
    (hlim : ∀ x ∈ ball c R, Tendsto (fun n => h n x) atTop (𝓝 (H x))) :
    HarmonicOnNhd H (ball c R) := by
  intro x hx
  -- a smaller closed disk around `x`
  obtain ⟨ρ, hρ, hsub⟩ : ∃ ρ > 0, closedBall x ρ ⊆ ball c R := by
    obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
    exact ⟨ε / 2, by linarith, (closedBall_subset_ball (by linarith)).trans he⟩
  set T : ℕ → ℂ → ℝ := fun n z => h n (z + x)
  set G : ℂ → ℝ := fun z => H (z + x)
  have hin : ∀ z ∈ closedBall (0 : ℂ) ρ, z + x ∈ ball c R := fun z hz => hsub (by
    simpa [dist_eq_norm] using hz)
  have hT : ∀ n, HarmonicOnNhd (T n) (closedBall 0 ρ) := by
    intro n z hz
    simpa [T] using harmonicAt_comp_sub_const (h := h n) (x := z) (-x) (by
      simpa using hh n _ (hin z hz))
  have hTc : ∀ n, Continuous fun θ => T n (circleMap 0 ρ θ) := fun n =>
    (hT n).continuousOn.comp_continuous (continuous_circleMap 0 ρ) fun θ =>
      circleMap_mem_closedBall 0 hρ.le θ
  obtain ⟨m, hm⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
    ((hT 0).continuousOn.mono sphere_subset_closedBall)
  set B : ℝ := max m |M|
  have hbound : ∀ n, ∀ z ∈ sphere (0 : ℂ) ρ, |T n z| ≤ B ∧ |G z| ≤ B := by
    intro n z hz
    have hz' := hin z (sphere_subset_closedBall hz)
    have h0 : T 0 z ≤ T n z := hmono _ hz' (Nat.zero_le n)
    have h1 : T n z ≤ G z := (hmono _ hz').ge_of_tendsto (hlim _ hz') n
    have h2 : G z ≤ M := hM _ hz'
    have h3 := hm z hz
    rw [Real.norm_eq_abs, abs_le] at h3
    have h4 : m ≤ B := le_max_left _ _
    have h5 : M ≤ B := (le_abs_self M).trans (le_max_right _ _)
    rw [abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hGmeas : AEStronglyMeasurable (fun θ => G (circleMap 0 ρ θ))
      (volume.restrict (Set.uIoc (0 : ℝ) (2 * π))) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n θ => T n (circleMap 0 ρ θ)) (fun n => (hTc n).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun θ =>
      hlim _ (hin _ (circleMap_mem_closedBall 0 hρ.le θ))
  have hGint : CircleIntegrable G 0 ρ := by
    refine intervalIntegrable_iff.2 (IntegrableOn.of_bound ?_ hGmeas B ?_)
    · exact measure_Ioc_lt_top
    · exact Eventually.of_forall fun θ => by
        simpa using (hbound 0 _ (circleMap_mem_sphere 0 hρ.le θ)).2
  have hH : ∀ w ∈ ball (0 : ℂ) ρ, G w = circleAverage (poissonKernel 0 w • G) 0 ρ := by
    intro w hw
    have hP := continuousOn_poissonKernel_sphere hw
    rw [abs_of_pos hρ] at hP
    have hPc : Continuous fun θ => poissonKernel 0 w (circleMap 0 ρ θ) :=
      hP.comp_continuous (continuous_circleMap 0 ρ) (circleMap_mem_sphere 0 hρ.le)
    obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn hP
    have h1 : Tendsto (fun n => circleAverage (poissonKernel 0 w • T n) 0 ρ) atTop
        (𝓝 (circleAverage (poissonKernel 0 w • G) 0 ρ)) := by
      simp only [circleAverage_def, smul_eq_mul, Pi.mul_apply]
      refine Tendsto.const_mul _ ?_
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => C * B) ?_ ?_ intervalIntegrable_const ?_
      · exact Eventually.of_forall fun n => (hPc.mul (hTc n)).aestronglyMeasurable
      · refine Eventually.of_forall fun n => Eventually.of_forall fun θ _ => ?_
        have hz := circleMap_mem_sphere (0 : ℂ) hρ.le θ
        rw [norm_mul]
        exact mul_le_mul (hC _ hz) (hbound n _ hz).1 (norm_nonneg _)
          ((norm_nonneg _).trans (hC _ hz))
      · exact Eventually.of_forall fun θ _ => (tendsto_const_nhds.mul
          (hlim _ (hin _ (circleMap_mem_closedBall 0 hρ.le θ))))
    refine tendsto_nhds_unique (hlim _ (hin w (ball_subset_closedBall hw))) (h1.congr fun n => ?_)
    exact (hT n).circleAverage_poissonKernel_smul hw
  have h2 : HarmonicAt G (x - x) := by
    rw [sub_self]
    refine (harmonicAt_congr_nhds ?_).1
      (harmonicOnNhd_circleAverage_poissonKernel hGint 0 (mem_ball_self hρ))
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with w hw using (hH w hw).symm
  simpa [G] using harmonicAt_comp_sub_const x h2

end FloerAnalysis
