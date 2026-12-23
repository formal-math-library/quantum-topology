/-
Marked surfaces: closed oriented surfaces with marked points, tangent rays and a Lagrangian
subgroup.
-/
import Canon.Bordism.IntegralLagrangian
import Canon.LinearAlgebra.RaySpace

/-!
# Marked surfaces

The modular functors of Walker and of Andersen and Ueno are defined on marked surfaces: closed
oriented surfaces with finitely many marked points, a direction in the tangent space at each
marked point, and a Lagrangian subgroup of the first integral homology.  The marked points are
where the labels of the modular functor sit, the directions allow surfaces to be glued along
them, and the Lagrangian subgroup takes care of the framing anomaly.

The Lagrangian subgroup is given by the Poincaré dual subgroup of the first integral cohomology,
as in `Canon.Bordism.IntegralLagrangian`.

## Main definitions

* `BordismB.MarkedSurface`: a marked surface `(Σ, P, V, L)`.
-/

open AlgebraicTopology
open scoped Manifold

namespace BordismB

/-- A **marked surface** `(Σ, P, V, L)`: a closed oriented smooth surface `Σ`, a finite set `P`
of points of `Σ`, the marked points, a projective tangent vector `v_p` at each marked point `p`,
that is a point of the ray space of the tangent space of `Σ` at `p`, the non-zero tangent
vectors up to multiplication by positive real numbers, and a Lagrangian subgroup `L` of the
first integral homology of `Σ`, taken component by component when `Σ` is not connected.

The subgroup `L` is given by the Poincaré dual subgroup of the first integral cohomology, which
is Lagrangian in the sense of `BordismB.ClosedOrientedManifold.IsCupLagrangian`.  The theorem
`BordismB.MarkedSurface.existsUnique_markedSurface_iff_crossings` shows that this is the same: a
subgroup of `H₁(Σ; ℤ)` is the direct sum, over the connected components of `Σ`, of subgroups which
are maximal among those on which the signed number of crossings of closed curves vanishes, if and
only if it consists of the Poincaré duals of the classes of exactly one such subgroup of the
cohomology.

See more: andersen-ueno-rt-from-cft p.4
Convention: Poincaré duality identifies `H₁(Σ; ℤ)` with its intersection pairing and `H¹(Σ; ℤ)` with its cup pairing, Lagrangian subgroups corresponding; `L` is given on the `H¹` side, component by component; the tangent vectors form a family over the marked points; the surface may be disconnected or empty. -/
structure MarkedSurface where
  /-- The closed oriented smooth surface. -/
  surface : ClosedOrientedManifold 2
  /-- The finite set of marked points. -/
  points : Finset surface.carrier
  /-- The projective tangent vector at each marked point: a ray in the tangent space. -/
  ray : ∀ p : points, Module.RaySpace (TangentSpace (𝓡 2) (p : surface.carrier))
  /-- The Lagrangian subgroup, in the first integral cohomology. -/
  lagrangian : Submodule ℤ (singularCohomologyB ℤ surface.carrier ℤ 1)
  /-- The subgroup is Lagrangian, component by component. -/
  isIntegralLagrangian : surface.IsCupLagrangian lagrangian

end BordismB
