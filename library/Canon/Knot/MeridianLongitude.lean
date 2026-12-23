/-
The meridian and the longitude of a knot in a 3-manifold.
-/
import Canon.Knot.Framing

/-!
# Meridian and longitude of a knot

A knot `K` in a 3-manifold `M` has tubular neighbourhoods; a tube `T : Knot.Tube K` parametrizes
one of them as a solid torus `S¹ × D²` with core `K`.  The same solid torus has many
parametrizations.  In each, the meridian circle `T ({0} × S¹)` is the boundary of the disc
`T ({0} × D²)`, and the parallel circle `T (S¹ × {1})` runs once along the knot and has
intersection number `±1` with every meridian circle on the boundary torus.  The parallel circle
is a longitude of the knot when it is null-homologous in the complement of the knot, that is,
when the tube is zero-framed.  The two curves are chosen independently of each other: each is
determined only up to isotopy in the boundary torus.

## Main definition

* `Knot.IsMeridianLongitude K N m l`: the curves `m` and `l` on the boundary of the
  neighbourhood `N` of the knot `K` are a meridian and a longitude of `K`.
-/

open scoped Manifold

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The curves `m` and `l` are a meridian and a longitude of the knot `K` of the 3-manifold `M`
on the boundary of the neighbourhood `N` of `K`.  That is: there are two parametrizations `T`,
`T'` of the one solid torus `N` around `K` as `S¹ × D²` with core `K` such that `m` is the
meridian circle `T ({0} × S¹)` of the first, `l` is the parallel circle `T' (S¹ × {1})` of the
second, and this parallel is null-homologous in the complement of `K` (`T'` is zero-framed).

So `m` is a smooth simple closed curve of the boundary torus that bounds a disc of `N` meeting
the knot once, and `l` is one that runs once along the knot and is null-homologous.  Their
algebraic intersection number is `±1`, and nothing bounds the number of their common points,
since the two parametrizations are independent.  The curves are subsets of `M`: they have no
direction.  The set `N` is the closed solid torus of the tubes; in a Hausdorff manifold its
boundary is the boundary torus, which is also the boundary of the closure of `M − N`.  Homology
is the abelianised fundamental group.  The source works in an oriented homology 3-sphere; here
`M` is any 3-manifold and no orientation is used.

See more: purcell-hyperbolic-knot-theory p.239
See more: gukov-a-polynomial p.15
See more: purcell-hyperbolic-knot-theory p.239
See more: gukov-a-polynomial p.15
Convention: the curves are smooth, subsets without direction; on a solid torus a curve that bounds a disc and a curve with intersection number 1 with it are, up to an isotopy of the torus, a meridian and a parallel circle, so they are these circles of two parametrizations of N; null-homologous is asked in the complement of the knot, as by Purcell; M is any 3-manifold. -/
def IsMeridianLongitude (K : Link (𝓡 3) M 1) (N m l : Set M) : Prop :=
  ∃ T T' : Tube K, T.closedTube = N ∧ T'.closedTube = N ∧ T'.IsZeroFramed ∧
    (T.meridian 0).carrier = m ∧ (T'.parallel 0).carrier = l

end Knot
