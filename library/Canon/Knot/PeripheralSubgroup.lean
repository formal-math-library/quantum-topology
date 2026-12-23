/-
The peripheral subgroup of a knot exterior.
-/
import Canon.Knot.Exterior
import Canon.TopManifold.Boundary
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The peripheral subgroup of a knot

The `3`-sphere is the unit sphere of `EuclideanSpace ℝ (Fin 4)`, and a knot is a subset `K` of
it.  An exterior `E` of `K` (`Knot.IsExterior K E`) is the complement of an open tubular
neighbourhood of `K`: a compact `3`-manifold whose boundary, the set `TopManifold.boundary 3 E`
of the boundary points of the space `E`, is a torus.  The fundamental group of `E` is the knot
group, and the loops that lie on the boundary torus give a subgroup of it.

## Main definitions

* `Knot.peripheralSubgroup h x₀`: the peripheral subgroup of the exterior `E` of the knot `K`
  at a base point `x₀` of the boundary torus, a subgroup of the knot group `π₁(E, x₀)`.
-/

namespace Knot

/-- The *peripheral subgroup* of a knot `K` of the `3`-sphere, for an exterior `E` of `K`
(the complement `S³ ∖ N(K)` of an open tubular neighbourhood of `K`, `Knot.IsExterior K E`) and a
base point `x₀` on the boundary `∂E` of `E`: the image of the homomorphism
`π₁(∂E, x₀) → π₁(E, x₀)` induced by the inclusion of `∂E` into `E`.  It is a subgroup of the
knot group `π₁(E, x₀)`, and its elements are the *peripheral* elements: the classes of the loops
at `x₀` that lie on `∂E`.

Here `E` has the subspace topology of the sphere, and `∂E` is the set of the boundary points of
`E` as a `3`-manifold with boundary (`TopManifold.boundary 3 E`), with the subspace topology of
`E`; it is the torus that bounds the tubular neighbourhood.  The homomorphism need not be
injective, so the subgroup is the image of `π₁(∂E, x₀)`, not that group itself.

See more: gukov-a-polynomial p.13
See more: gukov-a-polynomial p.15
Convention: the exterior E = S³ ∖ N(K) and the base point on its boundary torus are given, as the source fixes them; the subgroup lives in π₁(E, x₀), E a subspace of the sphere, and ∂E is the boundary of E as a 3-manifold. -/
noncomputable def peripheralSubgroup {K E : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (_ : IsExterior K E) (x₀ : TopManifold.boundary 3 ↥E) :
    Subgroup (FundamentalGroup ↥E (x₀ : ↥E)) :=
  (FundamentalGroup.map
    (⟨((↑) : TopManifold.boundary 3 ↥E → ↥E), continuous_subtype_val⟩ :
      C(TopManifold.boundary 3 ↥E, ↥E)) x₀).range

end Knot
