/-
The quotient of hyperbolic space by a group of isometries.
-/
import Canon.Hyperbolic.HyperbolicManifold
import Mathlib.Topology.Category.TopCat.Basic

/-!
# The quotient of hyperbolic space by a group of isometries

A group `Γ` of isometries of hyperbolic space `Hᵈ` has the space of orbits `N_Γ = Hᵈ / Γ`, in
which a point `x` and its images `γ x`, `γ ∈ Γ`, are one point, with the quotient topology. For a
discrete group that acts freely it is a hyperbolic manifold, the complete hyperbolic manifold
without boundary of `Γ`.

Hyperbolic space of dimension `n + 1` is the upper half-space `Hyperbolic.HalfSpaceModel n` with
its hyperbolic distance.

## Main definitions

* `Hyperbolic.QuotientManifold Γ`: the space of orbits `N_Γ`, a topological space.
* `Hyperbolic.QuotientManifold.mk Γ`: the projection from hyperbolic space onto `N_Γ`.
-/

noncomputable section

namespace Hyperbolic

variable {n : ℕ}

/-- The quotient `N_Γ = Hⁿ⁺¹ / Γ` of hyperbolic space of dimension `n + 1` by a group `Γ` of
isometries: the topological space whose points are the orbits of `Γ`, so that a point `x` and
the points `γ x`, `γ ∈ Γ`, are one point of `N_Γ`, with the quotient topology, in which a set of
orbits is open when the union of its orbits is open in hyperbolic space.
`QuotientManifold.mk Γ` is the projection from hyperbolic space. When `Γ` is discrete and acts
freely, `N_Γ` is a hyperbolic manifold, the complete hyperbolic manifold without boundary
of `Γ`.

See more: thurston-gt3m-notes p.194
See more: thurston-gt3m-notes p.195; thurston-gt3m-notes p.195 ; thurston-gt3m-notes p.194
Convention: the notion is the space of orbits with its quotient topology, for every group of isometries of the upper half-space `Uⁿ⁺¹` (any dimension `n + 1 ≥ 1`); that the group is discrete, and that the quotient is then a hyperbolic manifold when it acts freely, are properties, not data. -/
def QuotientManifold (Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) : TopCat :=
  @TopCat.of (MulAction.orbitRel.Quotient Γ (HalfSpaceModel n)) instTopologicalSpaceQuotient

/-- The projection from hyperbolic space onto the quotient `N_Γ`, which sends a point to its
orbit under `Γ`. -/
def QuotientManifold.mk (Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n))
    (x : HalfSpaceModel n) : QuotientManifold Γ :=
  Quotient.mk _ x

end Hyperbolic

end
