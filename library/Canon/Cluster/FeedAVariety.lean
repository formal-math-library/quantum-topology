import Canon.Cluster.FeedTransformation
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The cluster `A`-variety of a feed

A feed `i = (I, ε, d)` of Fock and Goncharov has a feed `A`-torus, the split torus over the
integers with one coordinate `A_i` for each index.  A feed cluster transformation from `i` to a
feed `j` gives a birational map of the feed `A`-tori, and the cluster `A`-variety of `i` is the
affine closure of the scheme obtained by gluing the feed `A`-tori of all feeds equivalent to `i`
along these maps.  The feed `A`-tori are dense open subschemes of the glued scheme, glued along
birational maps, so a regular function on the glued scheme is a rational function on the feed
`A`-torus of `i` which is regular on each of the tori: a Laurent polynomial with integer
coefficients in the coordinates of each of them.  The affine closure is the spectrum of this
ring.

## Main definitions

* `Cluster.RationalFeed.clusterAVariety f`: the cluster `A`-variety of the feed `f`.
* `Cluster.RationalFeed.clusterAVariety.regularFunctions f`: its ring of regular functions, in
  the field of rational functions of the feed `A`-torus of `f`.
* `Cluster.RationalFeed.clusterAVariety.coordinates a c`: the coordinates of the image of the
  point with coordinates `a` under the birational map of feed `A`-tori of the feed cluster
  transformation `c`; for the coordinate functions of the first torus, the cluster coordinates
  of the target of `c`.
-/

namespace Cluster.RationalFeed

universe u

open Classical in
/-- The mutation `μ_k` of feed `A`-tori in the direction `k`, from the feed `A`-torus of a feed
`g = (J, ε, d)` to that of the mutated feed, on coordinates with values in a field: the image of
the point with coordinates `a` has the coordinates `a j` for `j ≠ k` and the coordinate
`(a k)⁻¹ * (∏_{j : ε k j > 0} a j ^ ε k j + ∏_{j : ε k j < 0} a j ^ (-ε k j))` at `k`. -/
noncomputable def mutateA {J : Type*} [Finite J] {K : Type*} [Field K] (g : RationalFeed J)
    (k : J) (a : J → K) : J → K :=
  Function.update a k
    ((a k)⁻¹ * (∏ᶠ j, a j ^ (g.ε k j).toNat + ∏ᶠ j, a j ^ (-g.ε k j).toNat))

open ClusterTransformation in
/-- The birational map of feed `A`-tori of a feed cluster transformation `c` from a feed `f` to
a feed `g`, on coordinates with values in a field: the coordinates of the image of the point
with coordinates `a`.  The empty sequence gives `a`; an elementary mutation in the direction `k`
acts by `Cluster.RationalFeed.mutateA`; a relabelling along a bijection `σ` carries the
coordinate at `i` to the coordinate at `σ i`. -/
noncomputable def clusterAVariety.coordinates {I : Type u} [Finite I] {f : RationalFeed I}
    {K : Type*} [Field K] (a : I → K) :
    {J : Type u} → [Finite J] → {g : RationalFeed J} → ClusterTransformation f g → J → K
  | _, _, _, nil => a
  | _, _, _, mutate (g := g) c k => mutateA g k (clusterAVariety.coordinates a c)
  | _, _, _, relabel c σ _ => clusterAVariety.coordinates a c ∘ σ.symm

/-- The ring of regular functions of the cluster `A`-variety of a feed `f = (I, ε, d)`, in the
field of rational functions of the feed `A`-torus of `f`, the field of fractions of the ring of
polynomials with integer coefficients in the coordinates `A_i`: the rational functions that
are, for every feed cluster transformation `c` from `f` to a feed `g`, Laurent polynomials with
integer coefficients in the pullbacks along `c` of the coordinates of the feed `A`-torus of
`g`. -/
noncomputable def clusterAVariety.regularFunctions {I : Type u} [Finite I] (f : RationalFeed I) :
    Subring (FractionRing (MvPolynomial I ℤ)) :=
  ⨅ (J : Type u) (_ : Finite J) (g : RationalFeed J) (c : ClusterTransformation f g),
    Subring.closure
      (Set.range (clusterAVariety.coordinates (fun i =>
          algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (MvPolynomial.X i))
            c) ∪
        Set.range fun j => (clusterAVariety.coordinates (fun i =>
          algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (MvPolynomial.X i))
            c j)⁻¹)

/-- The cluster `A`-variety `A_{|i|}` of a feed `i = (I, ε, d)`: the scheme over the integers
which is the affine closure of the scheme obtained by gluing the feed `A`-tori of all feeds
equivalent to `i` along the birational maps of the feed cluster transformations.  The feed
`A`-torus of a feed `(J, ε, d)` is the split torus with the coordinates `A_j`, `j ∈ J`; the
birational map of a relabelling `σ` is given by `σ^* A_{σ j} = A_j`, and that of the elementary
mutation `μ_k` by `μ_k^* A_j = A_j` for `j ≠ k` and
`μ_k^* A_k = A_k⁻¹ * (∏_{j : ε_kj > 0} A_j ^ ε_kj + ∏_{j : ε_kj < 0} A_j ^ (-ε_kj))`.

The tori are dense open subschemes of the glued scheme, and a regular function on it is a
rational function on the feed `A`-torus of `i` that is regular on every one of the tori; the
affine closure is the spectrum of the ring
`Cluster.RationalFeed.clusterAVariety.regularFunctions` of these functions.  The pullbacks
`Cluster.RationalFeed.clusterAVariety.coordinates` of the coordinates of the tori are the
cluster coordinates.

See more: fock-goncharov-quantum-dilogarithm p.12
See more: fock-goncharov-quantum-dilogarithm p.13
See more: fock-goncharov-quantum-dilogarithm p.13
Convention: feeds are `Cluster.RationalFeed`s; those equivalent to `i` are the targets of `ClusterTransformation`s from `i`, indexed in the universe of `I`; the glued scheme is not built: a function is regular on it iff regular on every torus, so its ring is the intersection of the Laurent rings of the tori. -/
noncomputable def clusterAVariety {I : Type u} [Finite I] (f : RationalFeed I) :
    AlgebraicGeometry.Scheme.{u} :=
  AlgebraicGeometry.Spec (CommRingCat.of (clusterAVariety.regularFunctions f))

end Cluster.RationalFeed
