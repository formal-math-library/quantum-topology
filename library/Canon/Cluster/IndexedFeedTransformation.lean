/-
The formal composites of mutations and feed isomorphisms between feeds with their index sets.
-/
import Canon.Cluster.SaturatedModularGroup

/-!
# Transformations between indexed feeds

The quantum intertwiners and the saturated groupoid are built on formal composites of two kinds of
letters, a mutation along a bijection of index sets and a feed isomorphism.

## Main definitions

* `Cluster.IndexedFeed.Transformation f g`: these composites from `f` to `g`.
-/

universe u

namespace Cluster

/-- The feed cluster transformations from `f = (I, ε, d)` to `g`: the finite strings of letters,
each starting at the feed where the one before it ends. A feed isomorphism from `(I, ε, d)` to
`(I', ε', d')` is a bijection carrying `ε` to `ε'` and `d` to `d'`. A mutation in the direction
`k ∈ I` is a bijection carrying `d` to `d'`, under which `ε'` is `-ε` at the pairs containing `k`
and, at every other pair `(a, b)`, is `ε a b + |ε a k| * ε k b` if `ε a k * ε k b > 0` and
`ε a b` if not. No two strings are identified.

See more: fock-goncharov-quantum-dilogarithm p.12
See more: fock-goncharov-quantum-dilogarithm p.35
Convention: the automorphisms of p.12 are taken as feed isomorphisms, which may join different feeds; the letters are recorded with their bijections, in the order of application; multipliers are positive rationals. -/
abbrev IndexedFeed.Transformation (f g : Σ I : FintypeCat.{u}, RationalFeed I) :=
  Quiver.Path f g

end Cluster
