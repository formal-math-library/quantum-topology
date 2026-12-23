/-
Isometries of hyperbolic manifolds that agree with a given map on fundamental groups.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.Realized
import Canon.Hyperbolic.ManifoldCompletion
import Canon.Topology.MetricSpace.LinearDilatation

/-!
# Quasiconformal maps of hyperbolic manifolds, and isometries inducing the same isomorphism

A map of hyperbolic manifolds is quasiconformal when it is so for their path distances, that is
a homeomorphism of bounded linear dilatation.  Given a map `f` between hyperbolic manifolds,
`IsIsometryInducingSameIso S T f g` says that `g` is an isometry of the one manifold onto the
other which induces the same isomorphism of fundamental groups as `f`, up to changes of base
point along paths; Mostow calls such `g` admissible.

## Main definitions

* `Hyperbolic.ManifoldStructure.IsQuasiconformal S T f`
* `Hyperbolic.ManifoldStructure.IsIsometryInducingSameIso S T f g`
-/

open scoped ContinuousMap

namespace Hyperbolic.ManifoldStructure

variable {d : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- The map `f` from `M` to `N` is quasiconformal for the hyperbolic structures `S` and `T`: it
is a homeomorphism for the distances `S.pathEDist` and `T.pathEDist`, whose topologies are those
of the manifolds, and its linear dilatation for these distances is bounded by a real number.

See more: standard textbooks -/
def IsQuasiconformal (S : ManifoldStructure d M) (T : ManifoldStructure d N) (f : M → N) : Prop :=
  Quasiconformal.IsQuasiconformal (X := S.Metrized) (Y := T.Metrized) f

/-- The map `g` from `M` to `N` is an isometry inducing the same isomorphism as the map `f`: it is
surjective, it preserves the distances `pathEDist` of the two hyperbolic structures, and for some
base points `x` and `y` one isomorphism `π₁(M, x) ≃ π₁(N, y)` is realised both by `f` and by `g`.

See more: G. D. Mostow, Quasi-conformal mappings in n-space and the rigidity of hyperbolic space forms, Publ. Math. IHÉS 34 (1968), Corollary 12.2
Convention: realised allows, separately for each map, a change of base point along some path from the image of `x` to `y`. -/
def IsIsometryInducingSameIso (S : ManifoldStructure d M) (T : ManifoldStructure d N) (f g : C(M, N)) : Prop :=
  Function.Surjective g ∧ (∀ a b, T.pathEDist (g a) (g b) = S.pathEDist a b) ∧
    ∃ (x : M) (y : N) (φ : FundamentalGroup M x ≃* FundamentalGroup N y),
      FundamentalGroup.IsRealizedBy φ.toMonoidHom f ∧
        FundamentalGroup.IsRealizedBy φ.toMonoidHom g

end Hyperbolic.ManifoldStructure
