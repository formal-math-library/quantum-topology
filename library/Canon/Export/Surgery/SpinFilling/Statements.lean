/-
Spin 3-manifolds bound connected spin 4-manifolds.
-/
import Canon.Export.Surgery.SpinNullBordant

/-!
# Spin fillings of 3-manifolds
-/

open scoped Manifold ContDiff

namespace Export

/-- A closed, connected, oriented smooth 3-manifold `M` with a spin structure `σ` compatible with
its orientation is the oriented boundary of a compact, connected, oriented smooth 4-manifold `W`
with a spin structure `τ`, compatible with the orientation, that restricts to `σ` on the boundary.
Thus the spin bordism group in dimension three is zero, by connected null-bordisms.

Catalogue: qt-thm-w-export-exists-spinfilling
Convention: a spin structure is based at a positively oriented frame, which is arbitrary; outward normal first; the vanishing of the bordism group is stated on connected representatives, every closed spin 3-manifold being a finite sum of connected ones. -/
theorem exists_connected_spinFilling
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle oM)
    (σ : Manifold.SpinStructureB oM p₀) :
    IsSpinNullBordant σ :=
  sorry

end Export
