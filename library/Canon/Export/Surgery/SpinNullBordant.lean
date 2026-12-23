/-
Spin null-bordism of connected spin manifolds.
-/
import Canon.Manifold.OrientedBoundary
import Canon.Manifold.SpinBoundary
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Spin null-bordism

* `Export.IsSpinNullBordant σ`: the spin manifold `(M, σ)` is the spin boundary of a compact
  connected spin manifold.
-/

open scoped Manifold ContDiff

namespace Export

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [ConnectedSpace M] {oM : Manifold.Orientation (𝓡 n) M}
  {p₀ : Manifold.OrientedFrameBundle oM}

/-- The connected oriented `n`-manifold `M` with spin structure `σ` is *spin null-bordant by a
connected bordism*: there is a compact, connected, oriented smooth manifold `W` of dimension
`n + 1` with a smooth map identifying `M` with its oriented boundary, and a spin structure on `W`,
compatible with the orientation, that restricts to `σ`.

See more: standard textbooks
Original citation: Kirby, The Topology of 4-Manifolds.
See more: Freed, Bordism: old and new, Lemma 1.30; Benedetti, Lectures on Differential Topology,
arXiv:1907.10297
Convention: outward normal first; for connected M, so the bounding manifold is taken connected too, which loses nothing, as the component at M may be kept alone. -/
def IsSpinNullBordant (σ : Manifold.SpinStructureB oM p₀) : Prop :=
  ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
    (_ : ConnectedSpace W) (_ : ChartedSpace (EuclideanHalfSpace (n + 1)) W)
    (_ : IsManifold (𝓡∂ (n + 1)) ∞ W) (oW : Manifold.Orientation (𝓡∂ (n + 1)) W) (j : M → W)
    (F : C(Manifold.OrientedFrameBundle oM, Manifold.OrientedFrameBundle oW))
    (τ : Manifold.SpinStructureB oW (F p₀)),
    ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j ∧ oM.IsBoundary j oW ∧ σ.IsBoundaryOf j F τ

end Export
