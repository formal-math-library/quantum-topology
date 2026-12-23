/-
Orientation preserving maps of the plane into a surface.
-/
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Lemmas.Topology.LocalDegree

/-!
# Maps of the plane that preserve orientation

A differentiable map of the plane whose differential preserves orientation preserves it in the
topological sense.

## Main results

* `BordismPresentation.OneHoledTorus.preservesOrientationAt_of_preservesAt`: the comparison.
-/

open scoped Manifold ContDiff Topology
open Filter

namespace BordismPresentation.OneHoledTorus

/-- A map of the plane whose differential carries the usual orientation to that of the surface
preserves orientation. -/
theorem preservesOrientationAt_of_preservesAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    [IsManifold I ∞ S] {o : Manifold.Orientation I S} {f : ℂ → S} {z : ℂ}
    (hd : MDifferentiableAt 𝓘(ℝ, ℂ) I f z) (hc : ∀ᶠ w in 𝓝 z, ContinuousAt f w)
    (h : PlanarDomain.planeOrientation.PreservesAt o f z) :
    Surface.PreservesOrientationAt o f z := by
  obtain ⟨A, hA, hor⟩ := h
  refine ⟨A, ?_, ?_⟩
  · rw [← hor]
    simp only [PlanarDomain.planeOrientation, PlanarDomain.complexOrientation,
      Manifold.Orientation.ofModel]
    induction Complex.orientation using Module.Ray.ind with | h v hv =>
    rfl
  · have hF : HasFDerivAt (fun w => extChartAt I (f z) (f w)) (mfderiv 𝓘(ℝ, ℂ) I f z) z := by
      have := hd.hasMFDerivAt.2
      refine hasFDerivWithinAt_univ.1 ?_
      simpa [writtenInExtChartAt, Function.comp_def, chartAt_self_eq] using this
    let A' : ℂ ≃ₗ[ℝ] E := A
    let B : E →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (A'.symm : E →ₗ[ℝ] ℂ)
    refine isOrientationPreservingAt_of_hasFDerivAt_id (g := fun w => B (extChartAt I (f z) (f w)))
      ((B.hasFDerivAt.comp z hF).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)) ?_
    · show A.symm (mfderiv 𝓘(ℝ, ℂ) I f z v) = v
      exact (congrArg A.symm (hA v).symm).trans (A.symm_apply_apply v)
    · have hs : ∀ᶠ w in 𝓝 z, f w ∈ (extChartAt I (f z)).source :=
        hd.continuousAt.eventually_mem (extChartAt_source_mem_nhds (f z))
      filter_upwards [hc, hs] with w hw hw'
      exact B.continuous.continuousAt.comp ((continuousAt_extChartAt' hw').comp hw)

end BordismPresentation.OneHoledTorus
