import Canon.Cluster.FeedAVariety
import Canon.Cluster.FeedXVariety

/-!
# The Langlands dual cluster varieties of a feed

The Langlands dual of a feed `i = (I, ε, d)` of Fock and Goncharov is the feed
`i∨ = (I, -εᵀ, d⁻¹)`.  The duality commutes with the mutations of feeds, so the feeds equivalent
to `i∨` are the duals of the feeds equivalent to `i`, and the cluster varieties of `i∨` are
attached to the class of `i`: they are the Langlands dual cluster varieties `A∨` and `X∨`.

## Main definitions

* `Cluster.RationalFeed.langlandsDualVarieties f`: the pair of the Langlands dual cluster
  `A`-variety and the Langlands dual cluster `X`-variety of the feed `f`.
* `Cluster.RationalFeed.langlandsDualVarieties.feed f`: the feed from which the two varieties
  are obtained, the Langlands dual feed; the rational functions on its feed tori are those of
  the Langlands dual varieties.
-/

namespace Cluster.RationalFeed

universe u

/-- The feed from which the Langlands dual cluster varieties of a feed `i = (I, ε, d)` are
obtained: the Langlands dual feed `i∨ = (I, ε∨, d∨)`, where `ε∨_ij = -ε_ji` and
`d∨_i = 1 / d_i`. -/
def langlandsDualVarieties.feed {I : Type u} [Finite I] (f : RationalFeed I) : RationalFeed I :=
  f.langlandsDual

/-- The Langlands dual cluster varieties `A∨` and `X∨` of a feed `i = (I, ε, d)`: the cluster
`A`-variety and the cluster `X`-variety of the Langlands dual feed `i∨ = (I, ε∨, d∨)`, where
`ε∨_ij = -ε_ji` and `d∨_i = 1 / d_i`.  The first component of the pair is `A∨` and the second
is `X∨`.

See more: fock-goncharov-quantum-dilogarithm p.14
See more: fock-goncharov-quantum-dilogarithm p.14 -/
noncomputable def langlandsDualVarieties {I : Type u} [Finite I] (f : RationalFeed I) :
    AlgebraicGeometry.Scheme.{u} × AlgebraicGeometry.Scheme.{u} :=
  (clusterAVariety (langlandsDualVarieties.feed f),
    clusterXVariety (langlandsDualVarieties.feed f))

end Cluster.RationalFeed
