/-
One-cusped 3-manifolds.
-/
import Canon.TopManifold.Basic
import Canon.TopManifold.Orientation
import Mathlib.Analysis.Complex.Circle

/-!
# One-cusped 3-manifolds

A cusp of a 3-manifold is an end that is a product of a torus and a half-line.  A manifold all of
whose ends are cusps is the interior of a compact 3-manifold with one boundary torus for each cusp,
and it is the compact manifold that is glued from truncated tetrahedra.

## Main definitions

* `ComparisonTheorems.OneCusped.IsOneCuspedManifold M`: the space `M` is a connected compact orientable
  3-manifold whose boundary is a single torus.
-/

universe u

namespace ComparisonTheorems.OneCusped

/-- The space `M` is a **one-cusped 3-manifold**, given as the compact manifold whose interior has
the cusp: it is a connected compact orientable 3-manifold with boundary, and its boundary is a
single torus.

See more: dimofte-garoufalidis-quantum-content-gluing p.10
Convention: the manifold is topological and compact, with the torus as its boundary; no hyperbolic structure is asked for, and no orientation is chosen. -/
structure IsOneCuspedManifold (M : Type u) [TopologicalSpace M] : Prop where
  /-- `M` is a 3-manifold with boundary. -/
  isTopologicalManifold : TopManifold.IsTopologicalManifold 3 M
  /-- `M` is compact. -/
  compactSpace : CompactSpace M
  /-- `M` is connected. -/
  connectedSpace : ConnectedSpace M
  /-- `M` is orientable. -/
  orientable : Nonempty (TopManifold.Orientation 3 M)
  /-- The boundary of `M` is a torus. -/
  torus : Nonempty (TopManifold.boundary 3 M ≃ₜ Circle × Circle)

end ComparisonTheorems.OneCusped
