/-
Integrals of densities on a Riemann surface with boundary in complex coordinates.
-/
import Canon.Lemmas.BareCurves.Linear.ChartForms
import Canon.Lemmas.Manifold.Integral.ChartChange

/-!
# Integrals in complex coordinates

A real function of tangent vectors that is multiplied by `a ^ 2 + b ^ 2` when the vector is
multiplied by `a + i b` is a density on the surface: its integral in a chart does not depend on the
chart.

## Main definition

* `BareCurves.chartArea`: the integral in the chart at a point.

## Main results

* `BareCurves.integrableOn_chartPoint`: functions with support in a chart are integrable.
* `BareCurves.chartArea_congr`: change of charts.
-/

open MeasureTheory SkeinCount Set
open scoped Manifold ContDiff

noncomputable section

namespace BareCurves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

/-- The integral of a function of tangent vectors in the chart at `q`. -/
def chartArea (q : S) (G : S → EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ z in planeEquiv.symm ⁻¹' (extChartAt (𝓡∂ 2) q).target,
    G (chartPoint q z) (unitVector q (chartPoint q z))

/-- Continuous functions with support in a chart are integrable in the chart. -/
theorem integrableOn_chartPoint [CompactSpace S] {V : Type*} [NormedAddCommGroup V]
    {q : S} {F : S → V} (hF : Continuous F) (hs : tsupport F ⊆ (extChartAt (𝓡∂ 2) q).source) :
    IntegrableOn (fun z => F (chartPoint q z))
      (planeEquiv.symm ⁻¹' (extChartAt (𝓡∂ 2) q).target) := by
  have hK : IsCompact (chartCoord q '' tsupport F) :=
    (isClosed_tsupport F).isCompact.image_of_continuousOn fun p hp =>
      (contMDiffAt_chartCoord (hs hp)).continuousAt.continuousWithinAt
  have hKT : chartCoord q '' tsupport F ⊆ planeEquiv.symm ⁻¹' (extChartAt (𝓡∂ 2) q).target := by
    rintro _ ⟨p, hp, rfl⟩
    rw [mem_preimage, chartCoord, planeEquiv.symm_apply_apply]
    exact (extChartAt (𝓡∂ 2) q).map_source (hs hp)
  refine (ContinuousOn.integrableOn_compact hK (hF.comp_continuousOn ?_)).of_forall_sdiff_eq_zero
    ((Manifold.measurableSet_extChartAt_target (𝓡∂ 2) q).preimage
      planeEquiv.symm.continuous.measurable) fun z hz => ?_
  · exact (continuousOn_extChartAt_symm q).comp planeEquiv.symm.continuous.continuousOn hKT
  · refine by_contra fun h => hz.2 ⟨chartPoint q z, subset_tsupport F h, ?_⟩
    rw [chartCoord, chartPoint, (extChartAt (𝓡∂ 2) q).right_inv hz.1, planeEquiv.apply_symm_apply]

/-- The determinant of a complex linear map. -/
private theorem exists_abs_det_eq {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hL : ∀ v, L (turn v) = turn (L v)) : ∃ a b : ℝ, |L.det| = a ^ 2 + b ^ 2 ∧
      L (planeEquiv.symm 1) = a • planeEquiv.symm 1 + b • turn (planeEquiv.symm 1) := by
  have h1 (z : ℂ) : planeEquiv.symm (Complex.I * z) = turn (planeEquiv.symm z) :=
    planeEquiv.injective (by simp [planeEquiv_turn])
  set c : ℂ := planeEquiv (L (planeEquiv.symm 1)) with hc
  have h2 : planeEquiv.toLinearEquiv ∘ₗ L.toLinearMap ∘ₗ planeEquiv.toLinearEquiv.symm =
      Algebra.lmul ℝ ℂ c := by
    refine Complex.basisOneI.ext fun k => ?_
    fin_cases k
    · simp [hc]
    · have h2 := h1 1
      rw [mul_one] at h2
      simp [h2, hL, planeEquiv_turn, ← hc, mul_comm]
  refine ⟨c.re, c.im, ?_, ?_⟩
  · have h3 : L.det = Complex.normSq c := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_conj L.toLinearMap planeEquiv.toLinearEquiv, h2,
        ← Algebra.norm_apply, Algebra.norm_complex_apply]
    rw [h3, abs_of_nonneg (Complex.normSq_nonneg c), Complex.normSq_apply, sq, sq]
  · refine planeEquiv.injective ?_
    rw [map_add, map_smul, map_smul, planeEquiv_turn, planeEquiv.apply_symm_apply]
    exact Complex.ext (by simp [hc]) (by simp [hc])

/-- **Change of charts.** -/
theorem chartArea_congr {G : S → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hG : ∀ p v (a b : ℝ), G p (a • v + b • turn v) = (a ^ 2 + b ^ 2) * G p v) {q q' : S}
    (hs : ∀ p, p ∉ (extChartAt (𝓡∂ 2) q).source ∩ (extChartAt (𝓡∂ 2) q').source →
      ∀ v, G p v = 0) :
    chartArea q G = chartArea q' G := by
  have key (q : S) : chartArea q G = Manifold.chartIntegral (𝓡∂ 2)
      (volume.map (planeEquiv.symm : ℂ → EuclideanSpace ℝ (Fin 2)))
        (fun _ => (1 : ℝ)) q fun p => G p (planeEquiv.symm 1) := by
    have he : MeasurableEmbedding (planeEquiv.symm : ℂ → EuclideanSpace ℝ (Fin 2)) :=
      planeEquiv.symm.toHomeomorph.measurableEmbedding
    rw [Manifold.chartIntegral, he.setIntegral_map]
    refine setIntegral_congr_fun ?_ fun z hz => ?_
    · exact (Manifold.measurableSet_extChartAt_target (𝓡∂ 2) q).preimage
        planeEquiv.symm.continuous.measurable
    · have hp : chartPoint q z ∈ (extChartAt (𝓡∂ 2) q).source := (extChartAt (𝓡∂ 2) q).map_target hz
      obtain ⟨a, b, h1, h2⟩ := exists_abs_det_eq fun v =>
        tangentCoordChange_turn hp (mem_extChartAt_source (I := 𝓡∂ 2) (chartPoint q z)) v
      change _ = (G (chartPoint q z) (planeEquiv.symm 1) *
        |(tangentCoordChange (𝓡∂ 2) q (chartPoint q z) (chartPoint q z)).det|) • (1 : ℝ)
      rw [h1, unitVector, h2, hG, smul_eq_mul, mul_one, mul_comm]
  rw [key, key]
  exact Manifold.chartIntegral_congr_chart _ _ _ _ _ _ fun p hp => by_contra fun h => hp (hs p h _)

end BareCurves
