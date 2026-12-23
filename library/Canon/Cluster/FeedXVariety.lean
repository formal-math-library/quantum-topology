import Canon.Cluster.FeedTransformation
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The cluster `X`-variety of a feed

A feed `i = (I, ε, d)` of Fock and Goncharov has a feed `X`-torus, the split torus over the
integers with one coordinate `X_i` for each index.  A feed cluster transformation from `i` to a
feed `j` gives a birational map of the feed `X`-tori, and the cluster `X`-variety of `i` is the
affine closure of the scheme obtained by gluing the feed `X`-tori of all feeds equivalent to `i`
along these maps.  The feed `X`-tori are dense open subschemes of the glued scheme, glued along
birational maps, so a regular function on the glued scheme is a rational function on the feed
`X`-torus of `i` which is regular on each of the tori: a Laurent polynomial with integer
coefficients in the coordinates of each of them.  The affine closure is the spectrum of this
ring.

## Main definitions

* `Cluster.RationalFeed.clusterXVariety f`: the cluster `X`-variety of the feed `f`.
* `Cluster.RationalFeed.clusterXVariety.regularFunctions f`: its ring of regular functions, in
  the field of rational functions of the feed `X`-torus of `f`.
* `Cluster.RationalFeed.clusterXVariety.coordinates x c`: the coordinates of the image of the
  point with coordinates `x` under the birational map of feed `X`-tori of the feed cluster
  transformation `c`; for the coordinate functions of the first torus, the cluster coordinates
  of the target of `c`.
-/

namespace Cluster.RationalFeed

universe u

open Classical in
/-- The mutation `μ_k` of feed `X`-tori in the direction `k`, from the feed `X`-torus of a feed
`g = (J, ε, d)` to that of the mutated feed, on coordinates with values in a field: the image of
the point with coordinates `x` has the coordinate `(x k)⁻¹` at `k` and the coordinate
`x j * (1 + x k ^ (-sgn ε j k)) ^ (-ε j k)` at `j ≠ k`. -/
noncomputable def mutateX {J : Type*} [Finite J] {K : Type*} [Field K] (g : RationalFeed J)
    (k : J) (x : J → K) : J → K :=
  fun j => if j = k then (x k)⁻¹ else x j * (1 + x k ^ (-Int.sign (g.ε j k))) ^ (-g.ε j k)

open ClusterTransformation in
/-- The birational map of feed `X`-tori of a feed cluster transformation `c` from a feed `f` to
a feed `g`, on coordinates with values in a field: the coordinates of the image of the point
with coordinates `x`.  The empty sequence gives `x`; an elementary mutation in the direction `k`
acts by `Cluster.RationalFeed.mutateX`; a relabelling along a bijection `σ` carries the
coordinate at `i` to the coordinate at `σ i`. -/
noncomputable def clusterXVariety.coordinates {I : Type u} [Finite I] {f : RationalFeed I}
    {K : Type*} [Field K] (x : I → K) :
    {J : Type u} → [Finite J] → {g : RationalFeed J} → ClusterTransformation f g → J → K
  | _, _, _, nil => x
  | _, _, _, mutate (g := g) c k => mutateX g k (clusterXVariety.coordinates x c)
  | _, _, _, relabel c σ _ => clusterXVariety.coordinates x c ∘ σ.symm

/-- The ring of regular functions of the cluster `X`-variety of a feed `f = (I, ε, d)`, in the
field of rational functions of the feed `X`-torus of `f`, the field of fractions of the ring of
polynomials with integer coefficients in the coordinates `X_i`: the rational functions that
are, for every feed cluster transformation `c` from `f` to a feed `g`, Laurent polynomials with
integer coefficients in the pullbacks along `c` of the coordinates of the feed `X`-torus of
`g`. -/
noncomputable def clusterXVariety.regularFunctions {I : Type u} [Finite I] (f : RationalFeed I) :
    Subring (FractionRing (MvPolynomial I ℤ)) :=
  ⨅ (J : Type u) (_ : Finite J) (g : RationalFeed J) (c : ClusterTransformation f g),
    Subring.closure
      (Set.range (clusterXVariety.coordinates (fun i =>
          algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (MvPolynomial.X i))
            c) ∪
        Set.range fun j => (clusterXVariety.coordinates (fun i =>
          algebraMap (MvPolynomial I ℤ) (FractionRing (MvPolynomial I ℤ)) (MvPolynomial.X i))
            c j)⁻¹)

/-- The cluster `X`-variety `X_{|i|}` of a feed `i = (I, ε, d)`: the scheme over the integers
which is the affine closure of the scheme obtained by gluing the feed `X`-tori of all feeds
equivalent to `i` along the birational maps of the feed cluster transformations.  The feed
`X`-torus of a feed `(J, ε, d)` is the split torus with the coordinates `X_j`, `j ∈ J`; the
birational map of a relabelling `σ` is given by `σ^* X_{σ j} = X_j`, and that of the elementary
mutation `μ_k` by `μ_k^* X_k = X_k⁻¹` and
`μ_k^* X_j = X_j * (1 + X_k ^ (-sgn ε_jk)) ^ (-ε_jk)` for `j ≠ k`.

The tori are dense open subschemes of the glued scheme, and a regular function on it is a
rational function on the feed `X`-torus of `i` that is regular on every one of the tori; the
affine closure is the spectrum of the ring
`Cluster.RationalFeed.clusterXVariety.regularFunctions` of these functions.  The pullbacks
`Cluster.RationalFeed.clusterXVariety.coordinates` of the coordinates of the tori are the
cluster coordinates.

See more: fock-goncharov-quantum-dilogarithm p.12
See more: fock-goncharov-quantum-dilogarithm p.12
Convention: feeds are `Cluster.RationalFeed`s; those equivalent to `i` are the targets of `ClusterTransformation`s from `i`, indexed in the universe of `I`; the glued scheme is not built: a function is regular on it iff regular on every torus, so its ring is the intersection of the Laurent rings of the tori. -/
noncomputable def clusterXVariety {I : Type u} [Finite I] (f : RationalFeed I) :
    AlgebraicGeometry.Scheme.{u} :=
  AlgebraicGeometry.Spec (CommRingCat.of (clusterXVariety.regularFunctions f))

end Cluster.RationalFeed
