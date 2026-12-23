/-
Links of a marked surface as tangles in the punctured surface.
-/
import Canon.Export.Skein.PlusStated

/-!
# Links of a marked surface

Muller's links of a marked surface have their ends at the marked points. Moved slightly along the
boundary into the punctured surface they become stated tangles with all states `+` whose ends lie
on boundary edges, the pieces into which the marked points cut their boundary components.

## Main definition

* `Export.IsMarkedSurfaceLink T`: the stated tangle `T` of a punctured surface is such a link.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Export

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- The stated tangle `T` of the punctured surface `U`, which is `S` without its marked points, is a
**link of the marked surface**: it is a tangle with ends at marked points after these ends have
been moved along the boundary off the marked points.  So every end carries the state `+` and lies
on a boundary component of `S` with a marked point, hence on a boundary edge and not on an
unmarked boundary circle.  Closed components are allowed.

See more: le-triangular p.28
Convention: a link with ends at the marked points is taken in the form it has after the ends are moved slightly along the boundary, states +; U keeps the unmarked boundary circles, which Lê removes, so ends are asked to avoid them; marked points are the points of S outside U: that they are finitely many boundary points of a compact oriented surface is not asked here. -/
def IsMarkedSurfaceLink {U : TopologicalSpace.Opens S}
    (T : Skein.StatedSurfaceTangle I U) : Prop :=
  IsPlusStated T ∧
    ∀ p ∈ T.1.2 1, (connectedComponentIn (I.boundary S) (p.1 : S) ∩ (U : Set S)ᶜ).Nonempty

end Export
