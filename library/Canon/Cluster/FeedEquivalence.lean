import Canon.Cluster.FeedTransformation

/-!
# Cluster equivalence of feeds

A cluster transformation between two feeds of Fock and Goncharov is a finite composite of
mutations and of automorphisms of feeds.  Two feeds are equivalent when a cluster transformation
relates them, and the class of a feed `i` under this relation is written `|i|`.

## Main definitions

* `Cluster.RationalFeed.IsClusterEquivalent f f'`: the feeds `f` and `f'` are equivalent.
-/

namespace Cluster.RationalFeed

universe u

/-- Cluster equivalence of feeds.  A cluster transformation from a feed `f` to a feed `f'` is a
finite composite of mutations and of automorphisms of feeds that carries `f` to `f'`, and two
feeds are equivalent when some cluster transformation relates them.  The equivalence class `|f|`
of a feed `f` consists of the feeds equivalent to `f`.

See more: fock-goncharov-quantum-dilogarithm p.12
Convention: a cluster transformation is a `Cluster.RationalFeed.ClusterTransformation`, a composite of mutations on one index set and of relabellings along bijections; the source's mutation along a bijection is one of each, and its automorphisms are relabellings of a feed to itself; multipliers may be rational. -/
def IsClusterEquivalent {I I' : Type u} [Finite I] [Finite I'] (f : RationalFeed I)
    (f' : RationalFeed I') : Prop :=
  Nonempty (ClusterTransformation f f')

end Cluster.RationalFeed
