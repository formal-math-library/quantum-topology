/-
Polygonal (piecewise linear) knots and links: simple closed polygons in a real vector space.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Polygonal knots and links

A polygonal knot, or piecewise linear knot, is a knot made of finitely many straight edges: the
image of a circle under an injective map that is linear on each of finitely many arcs.  As a
subset of a real vector space (in the source: of `ℝ³`) it is a simple closed polygon.  A polygonal
link is a finite union of pairwise disjoint polygonal knots.

* `Knot.polygonPath v`: the closed polygonal path through the points `v 0, …, v n`.
* `Knot.IsPolygonal K`: the subset `K` is a simple closed polygon.
* `Knot.IsPolygonalLink L n`: the subset `L` is the union of `n` pairwise disjoint simple closed
  polygons.

The definitions are stated for subsets of any real vector space; no topology is needed to state
them.  Subsets carry no orientation, no parametrization and no choice of vertices.
-/

namespace Knot

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The closed polygonal path through the points `v 0, …, v n`.  The pair `(i, s)` is sent to the
point `(1 - s) • v i + s • v (i + 1)` of the `i`-th edge; the index `i + 1` is taken modulo
`n + 1`, so that the last edge leads from `v n` back to `v 0`. -/
def polygonPath {n : ℕ} (v : Fin (n + 1) → E) (p : Fin (n + 1) × ℝ) : E :=
  AffineMap.lineMap (v p.1) (v (p.1 + 1)) p.2

/-- A subset `K` of a real vector space (in the source: of `ℝ³`) is a *polygonal knot*, or
piecewise linear knot, if it is a simple closed polygon: there are points `v 0, …, v n` such that
the closed polygonal path through them passes through no point twice, and `K` is the set of points
of that path.  Each edge is run through with its parameter `s` in `0 ≤ s < 1`, so that every vertex
is counted once.

See more: hass-lagarias-pippenger-complexity p.2
See more: hass-lagarias-pippenger-complexity p.7
Convention: a polygonal knot is taken as a subset, without orientation and without a choice of vertices; the ambient space is a real vector space, the source's case being 3-space. -/
def IsPolygonal (K : Set E) : Prop :=
  ∃ (n : ℕ) (v : Fin (n + 1) → E),
    Set.InjOn (polygonPath v) (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) ∧
      polygonPath v '' (Set.univ ×ˢ Set.Ico (0 : ℝ) 1) = K

/-- A subset `L` of a real vector space is a *polygonal link with `n` components* if it is the
union of `n` polygonal knots `K 0, …, K (n - 1)` that are pairwise disjoint.  The number `n` may be
zero, in which case `L` is empty; for `n = 1` the subset `L` is a polygonal knot.

See more: hass-lagarias-pippenger-complexity p.2
See more: hass-lagarias-pippenger-complexity p.7
Convention: a polygonal link is taken as a subset, so its components are neither ordered nor oriented; the count `n` of components is part of the statement. -/
def IsPolygonalLink (L : Set E) (n : ℕ) : Prop :=
  ∃ K : Fin n → Set E, (∀ i, IsPolygonal (K i)) ∧ Pairwise (Function.onFun Disjoint K) ∧
    L = ⋃ i, K i

end Knot
