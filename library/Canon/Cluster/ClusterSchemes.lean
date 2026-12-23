import Canon.Cluster.SeedTorusMutation
import Canon.Cluster.TorusGluing
import Canon.Lemmas.Cluster.TorusGluingPositive

/-!
# The cluster schemes of a seed

A seed `i = (I, I₀, ε, d)` of Fock and Goncharov has a seed `X`-torus and a seed `A`-torus, two
copies of the split torus `(G_m)^I` over the integers, with the cluster coordinates `X_i` and
`A_i`.  The seeds obtained from `i` by mutations in the directions of vertices that are not
frozen sit at the vertices of a tree, and the mutation maps of the tori along its edges are
birational.  The cluster `X`-scheme and the cluster `A`-scheme of the seed are glued from the
seed tori of the vertices of the tree along the composites of these maps.

## Main definitions

* `Cluster.CoordinateSeed.clusterSchemes s`: the pair of the cluster `A`-scheme and the cluster
  `X`-scheme of the seed `s`.
* `Cluster.CoordinateSeed.clusterSchemes.TreeVertex s`: the vertices of the tree of the seed
  `s`, with the root `TreeVertex.root s` and the path `v.path` from the root to a vertex.
* `Cluster.CoordinateSeed.clusterSchemes.seedAt s w`: the seed carried by a vertex.
* `Cluster.CoordinateSeed.clusterSchemes.xCoordinates s x w`,
  `Cluster.CoordinateSeed.clusterSchemes.aCoordinates s a w`: the cluster coordinates of the
  seed torus of a vertex, as functions on the seed torus of the root.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Cluster

namespace CoordinateSeed

variable {I : Type} [Fintype I] [DecidableEq I]

namespace clusterSchemes

/-- The seed carried by a vertex of the tree of the seed `s`: the vertex reached from the root
along the edges labelled by the terms of the sequence `w`, the last term first, carries the
seed obtained from `s` by the mutations in these directions.  The frozen subset does not
change. -/
def seedAt (s : CoordinateSeed I) :
    List {k : I // k ∉ s.frozen} → {t : CoordinateSeed I // t.frozen = s.frozen}
  | [] => ⟨s, rfl⟩
  | k :: w =>
    ⟨(seedAt s w).1.mutate k.1 ((Set.ext_iff.1 (seedAt s w).2 k.1).not.2 k.2), (seedAt s w).2⟩

/-- The vertices of the tree `T` of the seed `s`: the finite sequences of vertices of `s` that
are not frozen in which no two consecutive terms are equal.  The empty sequence is the root,
and for `k` not frozen the edge labelled `k` joins a sequence `w` that does not begin with `k`
to the sequence `k :: w`; so every vertex of the tree lies on exactly one edge with each
label. -/
def TreeVertex (s : CoordinateSeed I) : Type :=
  {w : List {k : I // k ∉ s.frozen} // w.IsChain (· ≠ ·)}

/-- The root of the tree of the seed `s`. -/
def TreeVertex.root (s : CoordinateSeed I) : TreeVertex s :=
  ⟨[], List.isChain_nil⟩

/-- The path from the root to a vertex of the tree: the labels of its edges, the last edge
first. -/
def TreeVertex.path {s : CoordinateSeed I} (v : TreeVertex s) : List {k : I // k ∉ s.frozen} :=
  v.1

/-- The cluster `X`-coordinates of the seed torus of a vertex of the tree, as functions on the
seed torus of the root: for the coordinates `x` of a point of the seed `X`-torus of `s` with
values in a field, the coordinates of its image under the composite of the mutation maps
`μ_k` of `X`-tori along the path from the root to the vertex `w`. -/
def xCoordinates (s : CoordinateSeed I) {K : Type*} [Field K] (x : I → K) :
    List {k : I // k ∉ s.frozen} → I → K
  | [] => x
  | k :: w => IsSeedTorusMap.xMutation (seedAt s w).1 k.1 (xCoordinates s x w)

/-- The cluster `A`-coordinates of the seed torus of a vertex of the tree, as functions on the
seed torus of the root: for the coordinates `a` of a point of the seed `A`-torus of `s` with
values in a field, the coordinates of its image under the composite of the mutation maps
`μ_k` of `A`-tori along the path from the root to the vertex `w`. -/
def aCoordinates (s : CoordinateSeed I) {K : Type*} [Field K] (a : I → K) :
    List {k : I // k ∉ s.frozen} → I → K
  | [] => a
  | k :: w => IsSeedTorusMap.aMutation (seedAt s w).1 k.1 (aCoordinates s a w)

/-- The cluster `X`-coordinates of every vertex of the tree are the pullbacks of the coordinates
along a positive birational automorphism of the torus. -/
theorem isPositiveCoordinates_xCoordinates (s : CoordinateSeed I)
    (w : List {k : I // k ∉ s.frozen}) :
    IsPositiveCoordinates (xCoordinates s torus.coordinate w) := by
  induction w with
  | nil => exact isPositiveCoordinates_coordinate
  | cons k w ih => exact ih.xMutation _ _

/-- The cluster `A`-coordinates of every vertex of the tree are the pullbacks of the coordinates
along a positive birational automorphism of the torus. -/
theorem isPositiveCoordinates_aCoordinates (s : CoordinateSeed I)
    (w : List {k : I // k ∉ s.frozen}) :
    IsPositiveCoordinates (aCoordinates s torus.coordinate w) := by
  induction w with
  | nil => exact isPositiveCoordinates_coordinate
  | cons k w ih => exact ih.aMutation _ _

/-- The scheme glued from the seed `X`-tori of the vertices of the tree of a seed along the
composites of the mutation maps exists. -/
theorem exists_isTorusGluing_xCoordinates (s : CoordinateSeed I) :
    ∃ (X : Scheme.{0}) (ι : TreeVertex s → (torus I ⟶ X)),
      IsTorusGluing (TreeVertex.root s) (fun v => xCoordinates s torus.coordinate v.path) X ι :=
  exists_isTorusGluing_of_isPositiveCoordinates _ _ rfl fun v =>
    isPositiveCoordinates_xCoordinates s v.path

/-- The scheme glued from the seed `A`-tori of the vertices of the tree of a seed along the
composites of the mutation maps exists. -/
theorem exists_isTorusGluing_aCoordinates (s : CoordinateSeed I) :
    ∃ (X : Scheme.{0}) (ι : TreeVertex s → (torus I ⟶ X)),
      IsTorusGluing (TreeVertex.root s) (fun v => aCoordinates s torus.coordinate v.path) X ι :=
  exists_isTorusGluing_of_isPositiveCoordinates _ _ rfl fun v =>
    isPositiveCoordinates_aCoordinates s v.path

end clusterSchemes

/-- The cluster schemes of a seed `i = (I, I₀, ε, d)`: the pair `(A*, X*)` of the cluster
`A`-scheme and the cluster `X`-scheme.  Repeated mutations of `i` in directions that are not
frozen give a tree `T` of seeds: its root carries `i`, and at each vertex, for each vertex `k`
of the seed that is not frozen, there is exactly one edge labelled `k`, which leads to a vertex
carrying the seed mutated in the direction `k`.  Take one copy of the seed `X`-torus for each
vertex of `T`.  Between the copies of two vertices `v` and `w` there is the birational map
`φ_{v,w}`, the composite of the mutation maps `μ_k` of `X`-tori of the edges of the path from
`v` to `w`.  The scheme `X*` is obtained by gluing all these tori, the copy of `v` to the copy
of `w` along the largest open subset on which `φ_{v,w}` is defined and is an isomorphism onto
an open subset.  The scheme `A*` is obtained in the same way from the seed `A`-tori and their
mutation maps.  These are schemes over the integers in the wide sense (preschemes): integral
and covered by the tori, but they need not be separated.

Each component is a scheme that has charts as in `Cluster.CoordinateSeed.IsTorusGluing`, for
the cluster coordinates `Cluster.CoordinateSeed.clusterSchemes.aCoordinates`, respectively
`Cluster.CoordinateSeed.clusterSchemes.xCoordinates`, of the tori of the vertices on the torus
of the root;
such a scheme exists and is unique up to a unique isomorphism that respects the charts.

See more: fock-goncharov-cluster-ensembles p.10
See more: fock-goncharov-cluster-ensembles p.9
See more: fock-goncharov-cluster-ensembles p.10
Convention: a seed is a `Cluster.CoordinateSeed`; every seed torus is `Spec ℤ[ℤ^I]` with coordinates `X_i` or `A_i`, `i ∈ I`; the vertices of `T` are the words in the non-frozen vertices without equal consecutive letters; the glued scheme is chosen, unique up to a unique isomorphism respecting the charts. -/
def clusterSchemes (s : CoordinateSeed I) : Scheme.{0} × Scheme.{0} :=
  ((clusterSchemes.exists_isTorusGluing_aCoordinates s).choose,
    (clusterSchemes.exists_isTorusGluing_xCoordinates s).choose)

end CoordinateSeed

end Cluster
