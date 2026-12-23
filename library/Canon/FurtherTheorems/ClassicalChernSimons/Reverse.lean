/-
Connections over a three-manifold with the opposite orientation.
-/
import Canon.ChernSimons.Classical.Field
import Canon.Lemmas.Manifold.OrientedBoundarySumMap

/-!
# The reversed three-manifold

A connection over a compact oriented three-manifold `X` is one over `-X`, the manifold with the
opposite orientation. The boundary of `-X` is `-∂X`.

## Main definitions

* `ChernSimons.ThreeManifoldField.reverse`: the connection over `-X`.
-/

noncomputable section

namespace ChernSimons.ThreeManifoldField

open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The same connection over the three-manifold with the opposite orientation. Its boundary field
is that of the three-manifold, over the surface with the opposite orientation.

See more: freed-quinn-finite-gauge-group p.7 -/
@[reducible] def reverse (W : ThreeManifoldField I G) : ThreeManifoldField I G :=
  { W with
    orientation := -W.orientation
    boundary := W.boundary.reverse
    isBoundary := W.isBoundary.neg }

end ChernSimons.ThreeManifoldField
