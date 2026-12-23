/-
Solutions of Cauchy-Riemann equations in the charts of a surface.
-/
import Canon.Lemmas.BareCurves.Linear.Bounds
import Canon.Lemmas.BareCurves.Linear.ChartForms
import Canon.Lemmas.BareCurves.Linear.EdgeSolution

/-!
# Solutions in charts

An antilinear form that vanishes near the boundary and outside a small part of a chart is
`dw + i dw ∘ i` for a function `w` that is real on the boundary, up to a term that comes from the
cut-off function of the chart.

## Main results

* `BareCurves.exists_chart_solution`: this function, bounded by the norm of the form in `L⁴`.
-/

open Filter MeasureTheory Metric Set SkeinCount Topology
open scoped ContDiff ENNReal Manifold NNReal

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S]

/-- **A solution in a chart.** -/
theorem exists_chart_solution (n : ℕ) (x : S) : ∃ C : ℝ≥0, ∀ η : antilinearForms S n,
    (∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), η.1 p = 0) → (∀ p, η.1 p ≠ 0 → bump x p = 1) →
      ∃ (u : ℝ × ℝ → Fin n → ℂ) (w : realFunctions S n), (∀ p, w.1 p = bump x p • u (coord x p)) ∧
        (∀ q, ‖u q‖ ≤ C * ‖pull x (component x η)‖) ∧
          ∀ p, dbar w.1 p = η.1 p + gradTerm n (bump x) p (u (coord x p)) := by
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ piece x ⊆ ball 0 R := by
    obtain ⟨R, hR⟩ := (isCompact_piece x).isBounded.subset_ball 0
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  obtain ⟨C, hC⟩ := exists_edge_solution n hR0
  refine ⟨C, fun η hη hηx => ?_⟩
  set g := component x η with hg
  have hgp : ∀ p, g p = bump x p • η.1 p (inward x p) := fun p => rfl
  have hgs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ g := contMDiff_smul_apply_inward x η
  have hgb : tsupport g ⊆ tsupport (bump x) := closure_mono fun p hp h0 => hp (by
    have : bump x p = 0 := h0
    rw [hgp, this, zero_smul])
  have hgc := (bump x).tsupport_subset_extChartAt_source
  obtain ⟨hf1, hf2, hf3⟩ := contDiff_indicator hgs
    ((bump x).hasCompactSupport.of_isClosed_subset (isClosed_tsupport g) hgb) (hgb.trans hgc)
    (fun p hp => image_eq_zero_of_notMem_tsupport hp) (disjoint_left.2 fun p hp hpb => by
      refine notMem_tsupport_iff_eventuallyEq.2 ?_ hp
      filter_upwards [eventually_nhdsSet_iff_forall.1 hη p hpb] with r hr
      rw [hgp, hr]
      simp)
  set f := (region x).indicator (g ∘ param x) with hf
  have hKx : coord x '' tsupport g ⊆ piece x := image_mono hgb
  obtain ⟨u, hu, hub, huf, huC⟩ := hC f hf1 (hf2.trans (subset_inter
    (hKx.trans (hR.trans ball_subset_closedBall)) hf3))
  have hus : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ fun p => bump x p • u (coord x p) :=
    (bump x).contMDiff_smul fun p hp => (contMDiffAt_comp_coord hu.contDiffAt.contDiffWithinAt
      (by rwa [extChartAt_source])).contMDiffWithinAt
  refine ⟨u, ⟨fun p => bump x p • u (coord x p), hus, fun p hp k => ?_⟩, fun p => rfl, fun q => ?_,
    fun p => ?_⟩
  · by_cases hp' : p ∈ (extChartAt (𝓡∂ 2) x).source
    · have h1 : (coord x p).1 = 0 := (param_mem_boundary_iff (coord_mem hp')).1
        (by rwa [param_coord hp'])
      have h2 := hub (coord x p).2 k
      rw [← h1] at h2
      simp [h2, h1]
    · simp [bump_eq_zero hp']
  · have h1 : eLpNorm f 4 volume = ‖pull x g‖ₑ := by
      rw [enorm_pull, ← eLpNorm_restrict_eq_of_support_subset
        ((subset_tsupport f).trans (hf2.trans hKx))]
      refine eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_mem (isCompact_piece x).measurableSet] with r hr
      exact indicator_of_mem (piece_subset x hr) _
    have h2 := huC q
    rw [h1, enorm_eq_nnnorm, enorm_eq_nnnorm] at h2
    exact_mod_cast h2
  · by_cases hp : p ∈ tsupport (bump x)
    · have hps := hgc hp
      have hq : coord x p ∈ region x := coord_mem hps
      have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ (u ∘ coord x) p :=
        contMDiffAt_comp_coord hu.contDiffAt.contDiffWithinAt hps
      have h2 := dbar_smul ((bump x).contMDiff.mdifferentiable (by simp) p)
        (h1.mdifferentiableAt (by simp))
      have h3 : dbar (u ∘ coord x) p = η.1 p := by
        refine eq_of_apply_inward hps (dbar_turn _ p) (η.2.2 p) ?_
        have h4 := dbar_inward (w := u ∘ coord x) hq (by
          rw [param_coord hps]
          exact h1.mdifferentiableAt (by simp))
        rw [param_coord hps] at h4
        have h5 : (u ∘ coord x) ∘ param x =ᶠ[𝓝[halfPlane] (coord x p)] u := by
          filter_upwards [region_mem_nhdsWithin hq] with r hr
          exact congrArg u (coord_param hr)
        have h6 : fderivWithin ℝ ((u ∘ coord x) ∘ param x) halfPlane (coord x p) =
            fderiv ℝ u (coord x p) := by
          rw [h5.fderivWithin_eq (congrArg u (coord_param hq))]
          exact (hu.differentiable (by simp) _).fderivWithin
            (uniqueDiffOn_halfPlane _ (region_subset x hq))
        rw [h4, h6, huf _ ⟨region_subset x hq, hR ⟨p, hp, rfl⟩⟩, hf, indicator_of_mem hq,
          Function.comp_apply, param_coord hps, hgp]
        by_cases h0 : η.1 p = 0
        · simp [h0]
        · rw [hηx p h0, one_smul]
      have h7 : bump x p • η.1 p = η.1 p := by
        by_cases h0 : η.1 p = 0
        · rw [h0]
          exact smul_zero (A := EuclideanSpace ℝ (Fin 2) →L[ℝ] Fin n → ℂ) (bump x p)
        · rw [hηx p h0]
          exact one_smul ℝ (η.1 p)
      refine h2.trans ?_
      rw [h3, h7]
      rfl
    · have h1 := notMem_tsupport_iff_eventuallyEq.1 hp
      have h2 : η.1 p = 0 := by
        by_contra h0
        have h3 : bump x p = 0 := h1.self_of_nhds
        rw [hηx p h0] at h3
        exact one_ne_zero h3
      have h4 : (fun r => bump x r • u (coord x r)) =ᶠ[𝓝 p] fun _ => 0 := by
        filter_upwards [h1] with r hr
        have : bump x r = 0 := hr
        rw [this, zero_smul]
      refine (dbar_eq_zero_of_eventuallyEq h4).trans ?_
      rw [h2, gradTerm_eq_zero (c := 0) h1 n]
      simp

end BareCurves

end
