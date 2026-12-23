/-
Feeds with frozen indices.
-/
import Canon.Cluster.RationalFeed

/-!
# Feeds with frozen indices

Besides the feeds `(I, ε, d)` Fock and Goncharov use feeds `(I, I₀, ε, d)` in which a subset
`I₀` of the indices is frozen: mutations are made only at the other indices, and a feed
`(I, ε, d)` is a feed without frozen index.  Their seeds `(I, J, ε, d)` with an integral cluster
function are the same data, with `J` the indices that are not frozen; the ideal triangulations
of a surface give such data.

## Main definitions

* `Cluster.FrozenFeed`: the feeds with frozen indices.
-/

namespace Cluster

/-- A feed with frozen indices `(I, I₀, ε, d)`: a feed `(I, ε, d)` on the finite set `I` and an
arbitrary subset `I₀` of `I`, the frozen indices, at which it is not mutated.  The matrix `ε`
has integer entries at all pairs, also at pairs of frozen indices, as a cluster function does.

See more: fock-goncharov-quantum-dilogarithm p.44
See more: fock-goncharov-quantum-dilogarithm p.12
See more: fock-goncharov-moduli-local-systems p.153
Convention: multipliers are positive rationals, up to one common factor the positive integers of p.12; `ε` is integral at all pairs, frozen ones too, as p.153 and p.12 have it; fractions at frozen pairs are `Cluster.CoordinateSeed`. -/
@[ext]
structure FrozenFeed (I : Type*) [Finite I] extends RationalFeed I where
  /-- The frozen indices. -/
  frozen : Set I

end Cluster
