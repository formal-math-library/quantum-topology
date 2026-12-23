/-
Extended 3-manifolds: a compact oriented 3-manifold, a Lagrangian subspace for its boundary and
an integer.
-/
import Canon.Bordism.Extended

/-!
# Extended 3-manifolds

An extended 3-manifold is a triple `(M, L, n)`: a compact oriented 3-manifold `M`, a Lagrangian
subspace `L` of the first real homology of the boundary surface of `M`, and an integer `n`.
These are the 3-manifolds of the topological quantum field theories of Walker and of Turaev, in
which the integer resolves the framing anomaly.

## Main definitions

* `BordismB.ExtendedThreeManifold`: the triples `(M, L, n)`.  The boundary surface with the
  subspace `L` is an extended surface (`BordismB.ExtendedSurface`), the field `boundary`, which
  is the boundary `∂(M, L, n) = (∂M, L)` of the triple; the 3-manifold `M` is a bordism from the
  empty surface to the boundary surface (`BordismB`), the field `manifold`; the integer is the
  field `weight`.

## Implementation notes

As for `BordismB.ExtendedSurface`, the subspace `L` is a subspace of the first real cohomology
of the boundary surface, Lagrangian for the form `(a, b) ↦ ⟨a ∪ b, [∂M]⟩`: it consists of the
Poincaré duals of the homology classes of the source.
-/

noncomputable section

namespace BordismB

/-- An **extended 3-manifold** `(M, L, n)`: a compact oriented 3-manifold `M`, a Lagrangian
subspace `L` of the first real homology of its boundary surface `∂M`, and an integer `n`.

The boundary surface `∂M`, which may be empty, with the subspace `L` is the extended surface
`boundary`: it is the boundary `∂(M, L, n) = (∂M, L)` of the triple.  The 3-manifold `M` is
`manifold`, a bordism from the empty surface to the boundary surface, so that the boundary of
`M`, oriented with the outward normal first, is the boundary surface.  The integer `n` is
`weight`.

See more: standard textbooks
Convention: smooth manifolds stand for the piecewise-linear ones of the source, the same up to isomorphism in dimension three; `L` is given by the Poincaré dual classes, in the first real cohomology of `∂M`, as in `BordismB.ExtendedSurface`; a collar identifies the boundary of `M` with `∂M`. -/
structure ExtendedThreeManifold where
  /-- The boundary `∂(M, L, n) = (∂M, L)`: the boundary surface of `M` with the subspace `L`. -/
  boundary : ExtendedSurface
  /-- The 3-manifold `M`, a bordism from the empty surface to the boundary surface. -/
  manifold : BordismB (ClosedOrientedManifold.empty 2) boundary.surface
  /-- The integer `n`. -/
  weight : ℤ

end BordismB
