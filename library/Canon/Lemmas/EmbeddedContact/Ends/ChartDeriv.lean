/-
The differential of a map to a three-manifold in a chart.
-/
import Canon.Lemmas.EmbeddedContact.Ends.Variation
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

/-!
# Differentials in charts

## Main result

* `EmbeddedContact.hasFDerivAt_extChartAt_comp`: the differential in a chart.
-/

open EmbeddedContact.Ends (modelDeriv)
open scoped ContDiff Manifold

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The differential of a map to a manifold, read in a chart. -/
theorem hasFDerivAt_extChartAt_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → M}
    {p : V} {x₀ : M} (hf : MDifferentiableAt 𝓘(ℝ, V) (𝓡 3) f p)
    (hx : f p ∈ (extChartAt (𝓡 3) x₀).source) :
    HasFDerivAt (fun q => extChartAt (𝓡 3) x₀ (f q))
      ((tangentCoordChange (𝓡 3) (f p) x₀ (f p)).comp (modelDeriv f p)) p := by
  rw [extChartAt_source] at hx
  have hx' := hasMFDerivAt_extChartAt (I := 𝓡 3) hx
  rw [mfderiv_chartAt_eq_tangentCoordChange hx] at hx'
  exact hasMFDerivAt_iff_hasFDerivAt.1 (hx'.comp p hf.hasMFDerivAt)

end EmbeddedContact
