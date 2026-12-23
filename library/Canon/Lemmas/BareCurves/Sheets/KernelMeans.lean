/-
Means with functions of Green's functions are smooth.
-/
import Canon.Lemmas.Analysis.BoundedMeans
import Canon.Lemmas.BareCurves.Sheets.Harmonic
import Canon.Lemmas.BareCurves.Sheets.PoleStable

/-!
# Means over the poles

The function `closeness` is a smooth function of Green's functions, which are harmonic where it is
not constant.  So its means over the poles are smooth, for all measures.

## Main results

* `BareCurves.Sheets.contMDiff_integral_closeness`: means are smooth.
-/

open BorderedRiemannSurface EuclideanHalfSpace Filter MeasureTheory Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves.Sheets

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S] {A : S → ℝ}

/-- On a disc on which it varies little the function `closeness` is constant, or a function of a
harmonic one. -/
theorem exists_closeness_eq (hA : IsWindow A) {q : S} (hq : A q < -1) {γ : ℂ → S}
    {ρ : ℝ} (hγ : IsDiscOn γ ρ)
    (h : ∀ z ∈ closedBall (0 : ℂ) ρ, |ratio A q (γ z) - ratio A q (γ 0)| ≤ 1 / 32) :
    ∃ g : ℂ → ℝ, ContinuousOn g (closedBall 0 ρ) ∧
      (∀ z ∈ ball (0 : ℂ) ρ, IsSubmeanAt g z ∧ IsSubmeanAt (fun x => -g x) z) ∧
      ∀ z ∈ closedBall (0 : ℂ) ρ, (1 ≤ g z ∧ g z ≤ 16 / 3) ∧
        closeness A q (γ z) = cutoff (g z)⁻¹ := by
  rcases le_or_gt (ratio A q (γ 0)) (7 / 32) with h1 | h1
  · refine ⟨fun _ => 4, continuousOn_const, fun _ _ => ⟨isSubmeanAt_const _, isSubmeanAt_const _⟩,
      fun z hz => ⟨by norm_num, ?_⟩⟩
    rw [closeness, cutoff_eq_one (by linarith [(abs_le.1 (h z hz)).2]), cutoff_eq_one (by norm_num)]
  rcases le_or_gt (17 / 32) (ratio A q (γ 0)) with h2 | h2
  · refine ⟨fun _ => 1, continuousOn_const, fun _ _ => ⟨isSubmeanAt_const _, isSubmeanAt_const _⟩,
      fun z hz => ⟨by norm_num, ?_⟩⟩
    rw [closeness, cutoff_eq_zero (by linarith [(abs_le.1 (h z hz)).1]),
      cutoff_eq_zero (by norm_num)]
  have hV := isGreen_green hA hq
  have ht := hV.one_le_threshold hA hq
  set V := green A q
  set t := threshold A V
  have hR (p : S) : ratio A q p = (t + 1) * (V p)⁻¹ := rfl
  have key {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) ρ) : IsGreenAt A V (γ z) ∧
      t + 1 ≤ V (γ z) ∧ V (γ z) ≤ 16 / 3 * (t + 1) := by
    have h3 := abs_le.1 (h z hz)
    have h4 : 6 / 32 < ratio A q (γ z) := by linarith
    have h5 : ratio A q (γ z) < 18 / 32 := by linarith
    have h6 : γ z ≠ q := fun h => by
      rw [hR, h, hV.self, inv_zero, mul_zero] at h4
      linarith
    have h7 := hV.off _ h6
    have h8 := h7.one_le
    rw [hR, ← div_eq_mul_inv] at h4 h5
    rw [lt_div_iff₀ (by linarith)] at h4
    rw [div_lt_iff₀ (by linarith)] at h5
    exact ⟨h7, by linarith, by linarith⟩
  have ht' : 0 ≤ (t + 1)⁻¹ := inv_nonneg.2 (by linarith)
  refine ⟨fun z => (t + 1)⁻¹ * V (γ z), fun z hz => (continuousAt_const.mul
    ((key hz).1.continuousAt.comp (hγ.continuousAt hz))).continuousWithinAt, fun z hz => ?_,
    fun z hz => ?_⟩
  · have hz' := ball_subset_closedBall hz
    obtain ⟨h3, h4, -⟩ := key hz'
    have h5 : A (γ z) < 0 := not_le.1 fun h => by linarith [hV.le_threshold hA hq h]
    have h6 := (h3.isSubAt (by linarith)).const_mul ht'
    have h7 := (h3.isSubAt_neg (by nlinarith)).const_mul ht'
    refine ⟨hγ.isSubmeanAt hz' h6.2, ?_⟩
    simpa only [Function.comp_def, mul_neg] using hγ.isSubmeanAt hz' h7.2
  · obtain ⟨-, h3, h4⟩ := key hz
    have h5 : 0 < t + 1 := by linarith
    refine ⟨⟨(le_inv_mul_iff₀ h5).2 (by linarith), (inv_mul_le_iff₀ h5).2 (by linarith)⟩, ?_⟩
    rw [closeness, hR, mul_inv, inv_inv]

/-- The cut-off function is smooth. -/
theorem contDiff_cutoff : ContDiff ℝ ∞ cutoff :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- **Means over the poles are smooth.** -/
theorem contMDiff_integral_closeness [MeasurableSpace S] [BorelSpace S] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (hA : IsWindow A) {μ : Measure S} {g : S → G}
    (hg : Integrable g μ) (hgA : ∀ q, g q ≠ 0 → A q ≤ -2) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, G) ∞ fun p => ∫ q, closeness A q p • g q ∂μ := by
  classical
  set Q := {q | A q ≤ -2}
  have hQ : IsClosed Q := isClosed_le hA.continuous continuous_const
  have hQ' {q : S} (hq : q ∈ Q) : A q < -1 := lt_of_le_of_lt hq (by norm_num)
  have hcont : ContinuousOn (fun x : S × S => ratio A x.2 x.1) (univ ×ˢ Q) :=
    (continuousOn_ratio hA).mono (prod_mono_right fun q hq => hQ' hq)
  let k : S → S → ℝ := fun p => Q.piecewise (fun q => closeness A q p) fun _ => 0
  have hk (p : S) {q : S} (hq : q ∈ Q) : k p q = closeness A q p := piecewise_eq_of_mem _ _ _ hq
  have hk' (p : S) {q : S} (hq : q ∉ Q) : k p q = 0 := piecewise_eq_of_notMem _ _ _ hq
  have h1 (p q : S) : closeness A q p • g q = k p q • g q := by
    by_cases hq : q ∈ Q
    · rw [hk p hq]
    · rw [not_not.1 fun h => hq (hgA q h), smul_zero, smul_zero]
  have hkm (p : S) : Measurable (k p) := ContinuousOn.measurable_piecewise
    (uniformContinuous_cutoff.continuous.comp_continuousOn (hcont.comp (f := fun q => (p, q))
      (by fun_prop) fun q hq => ⟨trivial, hq⟩)) continuousOn_const hQ.measurableSet
  simp only [h1]
  intro p₀
  by_cases hp₀ : p₀ ∈ (𝓡∂ 2).interior S
  · set e := chartAt (EuclideanHalfSpace 2) p₀
    have he : e ∈ atlas (EuclideanHalfSpace 2) S := chart_mem_atlas _ p₀
    have hs : p₀ ∈ e.source := mem_chart_source _ p₀
    have hγ := isDisc_insideParam he hs hp₀
    set γ : ℂ → S := fun y => insideParam e (toComplex (e p₀) + y)
    have hγ0 : γ 0 = p₀ := by
      simp only [γ, add_zero]
      exact insideParam_toComplex hs
    -- a small disc
    obtain ⟨v, hv, hv'⟩ := hQ.isCompact.mem_uniformity_of_prod (f := fun p q => ratio A q p) hcont
      (mem_univ p₀) (Metric.dist_mem_uniformity (by norm_num : (0 : ℝ) < 1 / 32))
    rw [nhdsWithin_univ, ← hγ0] at hv
    obtain ⟨ρ, hρ, hγρ, hρv⟩ := hγ.exists_isDiscOn hv
    have key (q : S) : ∃ g : ℂ → ℝ, ContinuousOn g (closedBall 0 (4 * ρ)) ∧
        (∀ z ∈ ball (0 : ℂ) (4 * ρ), IsSubmeanAt g z ∧ IsSubmeanAt (fun x => -g x) z) ∧
        ∀ z ∈ closedBall (0 : ℂ) (4 * ρ), (1 ≤ g z ∧ g z ≤ 16 / 3) ∧
          k (γ z) q = cutoff (g z)⁻¹ := by
      by_cases hq : q ∈ Q
      · simp only [hk _ hq]
        exact exists_closeness_eq hA (hQ' hq) hγρ fun z hz => hγ0 ▸ (hv' _ (hρv z hz) q hq).le
      · refine ⟨fun _ => 1, continuousOn_const, fun _ _ => ⟨isSubmeanAt_const _,
          isSubmeanAt_const _⟩, fun z hz => ⟨by norm_num, ?_⟩⟩
        rw [hk' _ hq, cutoff_eq_zero (by norm_num)]
    choose h hc' hs' hb using key
    have hcut : ContDiffOn ℝ ∞ (fun x => cutoff x⁻¹) (Ioi 0) :=
      contDiff_cutoff.comp_contDiffOn (contDiffOn_id.inv fun x hx => (ne_of_gt hx))
    have hU : ContDiffOn ℝ ∞ (fun z => ∫ q, k (γ z) q • g q ∂μ) (ball 0 (4 * ρ / 2)) := by
      have hsub : ball (0 : ℂ) (4 * ρ / 2) ⊆ ball 0 (4 * ρ) := ball_subset_ball (by linarith)
      refine contDiffOn_integral_smul isOpen_ball (fun q => ?_) (fun z _ => hkm _) (fun n => ?_) hg
      · obtain ⟨_, h2⟩ := exists_forall_norm_iteratedFDeriv_le hcut (B := 16 / 3)
          (by positivity : 0 < 4 * ρ) 0
        refine ((hcut.comp (h2 _ (hc' q) (hs' q) fun z hz => (hb q z hz).1).1 fun z hz =>
          zero_lt_one.trans_le (hb q z (ball_subset_closedBall hz)).1.1).congr fun z hz =>
            (hb q z (ball_subset_closedBall hz)).2).mono hsub
      · obtain ⟨C, hC⟩ := exists_forall_norm_iteratedFDeriv_le hcut (B := 16 / 3)
          (by positivity : 0 < 4 * ρ) n
        refine ⟨C, fun q z hz => ?_⟩
        have h2 : (fun z => k (γ z) q) =ᶠ[𝓝 z] fun z => cutoff (h q z)⁻¹ := by
          filter_upwards [isOpen_ball.mem_nhds (hsub hz)] with y hy
            using (hb q y (ball_subset_closedBall hy)).2
        rw [(h2.iteratedFDeriv ℝ n).self_of_nhds]
        exact (hC _ (hc' q) (hs' q) fun z hz => (hb q z hz).1).2 z hz
    have h2 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun p => toComplex (e p) - toComplex (e p₀)) p₀ :=
      (SkeinCount.planeEquiv.contDiff.contMDiff.contMDiffAt.comp p₀ contMDiffAt_extChartAt).sub
        contMDiffAt_const
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, G) ∞ (fun z => ∫ q, k (γ z) q • g q ∂μ)
        (toComplex (e p₀) - toComplex (e p₀)) := by
      rw [sub_self]
      exact (hU.contDiffAt (ball_mem_nhds _ (by positivity))).contMDiffAt
    refine (h3.comp p₀ h2).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hs] with p hp
    simp only [Function.comp_apply, γ, add_sub_cancel, insideParam_toComplex hp]
  -- near the boundary the function is `0`
  · have h2 : 0 < A p₀ := zero_lt_four.trans_le
      (hA.boundary p₀ (by rwa [← ModelWithCorners.compl_interior]))
    refine (contMDiffAt_const (c := (0 : G))).congr_of_eventuallyEq
      ((hA.continuous.continuousAt.eventually (lt_mem_nhds h2)).mono fun p hp => ?_)
    refine integral_eq_zero_of_ae (Eventually.of_forall fun q => ?_)
    simp only [Pi.zero_apply]
    by_cases hq : q ∈ Q
    · rw [hk p hq, closeness_eq_zero hA (hQ' hq) ((isGreen_green hA (hQ' hq)).le_threshold hA
        (hQ' hq) hp.le) fun h => (hQ' hq).not_ge (by linarith [h ▸ hp]), zero_smul]
    · rw [hk' p hq, zero_smul]

end BareCurves.Sheets
