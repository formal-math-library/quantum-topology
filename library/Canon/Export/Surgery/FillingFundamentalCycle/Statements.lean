/-
A compact oriented 4-manifold bounded by a 3-manifold has a fundamental cycle.
-/
import Canon.AlgebraicTopology.SingularHomology.ChainsOver
import Canon.Manifold.FundamentalCycle
import Canon.Manifold.OrientedBoundary
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Fundamental cycles of fillings
-/

open scoped Manifold ContDiff

namespace Export

/-- If the closed oriented 3-manifold `(M, oM)` is the oriented boundary of the compact oriented
4-manifold `(W, oW)`, an oriented bordism from `M` to the empty manifold, then some singular
4-chain on `W` is a fundamental cycle for `oW`: its boundary is carried by `∂W`, and at every
interior point it restricts to the local generator given by the orientation.

Catalogue: qt-thm-w-export-bordism-exists-isfundamentalcycle-filling
Convention: an oriented bordism from M to the empty manifold is given as a compact oriented manifold with M as its oriented boundary, outward normal first, no collar being required; neither M nor W is assumed connected. -/
theorem exists_isFundamentalCycle_filling
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M)
    {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    (oW : Manifold.Orientation (𝓡∂ 4) W) (j : M → W) (hW : oM.IsBoundary j oW) :
    ∃ c : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of W)).X 4,
      Manifold.IsFundamentalCycle oW c :=
  sorry

end Export
