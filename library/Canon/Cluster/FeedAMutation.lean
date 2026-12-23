import Canon.Cluster.FeedTransformation
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.Defs

/-!
# The cluster `A`-mutation of a feed

A feed `i = (I, ε, d)` of Fock and Goncharov has a feed `A`-torus, the split torus over the
integers with one coordinate `A_j` for each index `j`.  The mutation of the feed in a direction
`k` gives a birational map `μ_k` from the feed `A`-torus of `i` to the feed `A`-torus of the
mutated feed, which has the same index set.  It keeps the coordinates other than `A_k`, and the
new coordinate at `k` is given by the exchange relation: its product with `A_k` is the sum of
the monomial of the positive entries of the row `k` of the exchange matrix and the monomial of
its negative entries.

## Main definitions

* `Cluster.RationalFeed.aMutation i k`: the cluster `A`-mutation `μ_k` of the feed `i`, on the
  points of the feed `A`-torus with coordinates in a field.
-/

namespace Cluster.RationalFeed

open Classical in
/-- The cluster `A`-mutation `μ_k` of a feed `i = (I, ε, d)` in the direction `k`: the
birational map from the feed `A`-torus of `i` to the feed `A`-torus of the mutated feed
`μ_k(i)`, on points.  A point of the first torus with values in a field is the family `a` of its
coordinates `A_j`, and the coordinates of its image are the values at `a` of the pullbacks of
the coordinates `A'_j` of the second torus: `μ_k^* A'_j = A_j` for `j ≠ k`, and the exchange
relation `μ_k^* A'_k = A_k⁻¹ * (∏_{j : ε_kj > 0} A_j ^ ε_kj + ∏_{j : ε_kj < 0} A_j ^ (-ε_kj))`.
An empty product is `1`.

The map is defined for every family `a`, with `0⁻¹ = 0`: where `A_k` vanishes, outside the
torus, the new coordinate at `k` is `0`.

See more: fock-goncharov-quantum-dilogarithm p.13
See more: fock-goncharov-quantum-dilogarithm p.13
Convention: a birational map of the split tori over the integers is given by its action on the points with coordinates in any field: the coordinate at `j` of the image of `a` is the pullback of `A'_j` at `a`; the index set of the mutated feed is `I`; where `A_k` is `0`, off the torus, `0⁻¹ = 0`. -/
noncomputable def aMutation {I : Type*} [Finite I] {K : Type*} [Field K] (i : RationalFeed I)
    (k : I) (a : I → K) : I → K :=
  fun j =>
    if j = k then
      (a k)⁻¹ * ((∏ᶠ (l) (_ : 0 < i.ε k l), a l ^ i.ε k l) +
        ∏ᶠ (l) (_ : i.ε k l < 0), a l ^ (-i.ε k l))
    else a j

end Cluster.RationalFeed
