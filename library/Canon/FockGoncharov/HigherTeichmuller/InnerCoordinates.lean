/-
The coordinates of a framed local system at the inner vertices of an m-triangulation.
-/
import Canon.Cluster.MTriangulationQuiver
import Canon.FockGoncharov.HigherTeichmuller.Chart

/-!
# Coordinates on a decorated surface

On a surface with boundary the marked points are punctures and special points, and the chart of
an ideal triangulation has one coordinate for each inner vertex of its `m`-triangulation: the
vertex functions inside the triangles and the edge functions on the internal edges.

## Main definition

* `FockGoncharov.HasInnerCoordinates T L x`: `L` is generic for `T` with the coordinates `x`.
-/

open Surface
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

universe u v

/-- The framed local system `L` **has the cluster Poisson coordinates** `x` in the seed of the
`m`-triangulation of `T`.  The flags at the corners of every triangle are generic.  At a vertex
inside a face with the weights `a` the coordinate is the vertex function of the flags at the
corners `0, 1, 2`.  For a side `k` of a face `f` glued to a side `l` of a face `g` it is, at the
vertex with weight `a` at the corner `k`, the edge function `X_a` of the flags at that corner, at
the third corner of `g`, at the corner `k + 1` and at the third corner of `f`, seen at the
midpoint of the edge.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.78
See more: fock-goncharov-moduli-local-systems p.134
Convention: the corners 0, 1, 2 follow each other counterclockwise, as do the four flags; these coordinates go with the exchange matrix `Cluster.mTriangulationExchange`, and agree from both sides of an edge. -/
def HasInnerCoordinates {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M]
    {P : Finset M} {F E : Type*} (T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E)
    (L : FramedLocalSystem K m P) (x : Cluster.InnerVertex T.side m → K) : Prop :=
  (∀ f, ∃ G : Fin 3 → Flag K m, (∀ i, IsCornerFlag T L f i triangleCentre (G i)) ∧
    IsGenericTriple G ∧
    ∀ (v : Cluster.InnerVertex T.side m) (p : Cluster.TriangleVertex m),
      v.1 = Quot.mk _ (f, p) → (∀ i, Cluster.faceWeight p i ≠ 0) →
        x v = vertexCoordinate G (Cluster.faceWeight p)) ∧
  ∀ (f g : F) (k l : Fin 3), T.side f k = T.side g l → (f, k) ≠ (g, l) →
    ∃ G : Fin 4 → Flag K m,
      IsCornerFlag T L f k (triangleMid k) (G 0) ∧
      IsCornerFlag T L g (l + 2) (triangleMid l) (G 1) ∧
      IsCornerFlag T L f (k + 1) (triangleMid k) (G 2) ∧
      IsCornerFlag T L f (k + 2) (triangleMid k) (G 3) ∧
      ∀ (v : Cluster.InnerVertex T.side m) (p : Cluster.TriangleVertex m),
        v.1 = Quot.mk _ (f, p) → Cluster.faceWeight p (k + 2) = 0 →
          x v = edgeCoordinate G (Cluster.faceWeight p k)

end FockGoncharov
