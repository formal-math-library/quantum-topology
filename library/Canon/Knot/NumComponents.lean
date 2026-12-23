/-
The number of components of a link.
-/
import Canon.Knot.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Connected.Clopen

/-!
# The number of components of a link

A link is a disjoint union of finitely many circles embedded in a manifold.  Its number of
components is the number of connected components of its image, which is the number of circles.

## Main definitions

* `Knot.Link.numComponents L`: the number of connected components of the image of the link `L`.
-/

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The number `cm(L)` of components of a link `L`: the number of connected components of the
image of `L`, a subset of the ambient manifold with the subspace topology.

The number depends only on the image of the link, not on the parametrization and orientation of
its circles.

See more: ohtsuki-problems-invariants p.145
Convention: the ambient space is any charted space, the cases of the source being 3-space and the 3-sphere; the count is `Nat.card`, which is `0` for the empty link. -/
noncomputable def numComponents (L : Link I M n) : ℕ :=
  Nat.card (ConnectedComponents ↥L.carrier)

end Link

end Knot
