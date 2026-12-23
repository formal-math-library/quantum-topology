/-
Forest claspers for a link in an oriented 3-manifold, their degree, and the sets of simple strict
forest claspers of a given degree, after Habiro, Claspers and finite type invariants of links,
§3.1, §3.2 and §4.
-/
import Canon.Clasper.TreeClasper
import Mathlib.Data.ENat.Lattice

/-!
# Forest claspers

A forest clasper is a clasper made up of finitely many tree claspers, its components: they are
pairwise disjoint, and the leaves, disk-leaves, nodes and edges of the forest clasper are those
of the components.  The clasper without constituents is the forest clasper without components.

The degree of a tree clasper is the number of its nodes plus one, and the degree of a forest
clasper is the least of the degrees of its components.  The source gives these degrees to the
strict tree and forest claspers, those without leaves and with a disk-leaf in every component.

## Main definitions

* `Clasper.ForestClasper o γ`: the forest claspers for the set `γ` in the oriented manifold
  `(M, o)`: a graph clasper together with the tree claspers that make it up.
* `Clasper.ForestClasper.IsAdmissible`, `IsStrict`, `IsSimple`: every component is an admissible,
  a strict, a simple tree clasper.
* `Clasper.TreeClasper.degree`: the degree of a tree clasper.
* `Clasper.ForestClasper.degree`: the degree of a forest clasper, in `ℕ∞`.
* `Clasper.ForestClasper.simpleOfDegree o γ k`: the set `F_k(γ)` of the simple strict forest
  claspers for `γ` all of whose components have degree `k`.
-/

open scoped Manifold

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- A forest clasper `T = T₁ ∪ ⋯ ∪ T_p`, with `p ≥ 0`, for the set `γ` (in the source: a link) in
the oriented manifold `(M, o)`: a graph clasper `T` for `γ` made up of `p` tree claspers
`T₁, …, T_p` for `γ`, the components of `T`.  The components are pairwise disjoint, and the
leaves, the disk-leaves, the nodes and the edges of `T` are exactly those of its components.
For `p = 0` this is the clasper without constituents.

See more: habiro-claspers p.19; habiro-claspers p.19
Convention: the components are numbered, as the constituents of a graph clasper are; they are the connected components of the surface with their share of the decomposition, so that the graph clasper determines them up to the numbering. -/
structure ForestClasper (o : Manifold.Orientation I M) (γ : Set M) extends GraphClasper o γ where
  /-- The number `p` of components. -/
  numTrees : ℕ
  /-- The components `T₁, …, T_p`, which are tree claspers. -/
  tree : Fin numTrees → TreeClasper o γ
  /-- Different components are disjoint. -/
  pairwise_disjoint : Pairwise fun i j => Disjoint (tree i).carrier (tree j).carrier
  /-- The leaves of the forest clasper are those of its components. -/
  range_leaf : Set.range leaf = ⋃ i, Set.range (tree i).leaf
  /-- The disk-leaves of the forest clasper are those of its components. -/
  range_diskLeaf : Set.range diskLeaf = ⋃ i, Set.range (tree i).diskLeaf
  /-- The nodes of the forest clasper are those of its components. -/
  range_node : Set.range node = ⋃ i, Set.range (tree i).node
  /-- The edges of the forest clasper are those of its components. -/
  range_edge : Set.range edge = ⋃ i, Set.range (tree i).edge

variable {o : Manifold.Orientation I M} {γ : Set M}

/-- The degree of a tree clasper: the number of its nodes plus one.  The source gives it to the
strict tree claspers.

See more: habiro-claspers p.20
Convention: the number is attached to every tree clasper and is the degree of the source when the tree clasper is strict. -/
def TreeClasper.degree (T : TreeClasper o γ) : ℕ :=
  T.numNodes + 1

namespace ForestClasper

/-- A forest clasper is admissible if each of its components is an admissible tree clasper.

See more: habiro-claspers p.19 -/
def IsAdmissible (F : ForestClasper o γ) : Prop :=
  ∀ i, (F.tree i).IsAdmissible

/-- A forest clasper is strict if each of its components is a strict tree clasper.

See more: habiro-claspers p.19 -/
def IsStrict (F : ForestClasper o γ) : Prop :=
  ∀ i, (F.tree i).IsStrict

/-- A forest clasper for `γ` is simple if each of its components is a simple tree clasper: a
strict tree clasper each of whose disk-leaves meets `γ` in exactly one point.

See more: habiro-claspers p.19 -/
def IsSimple (F : ForestClasper o γ) : Prop :=
  ∀ i, (F.tree i).IsSimple

/-- The degree of a forest clasper: the least of the degrees of its components, where the degree
of a component, a tree clasper, is the number of its nodes plus one.  In particular a forest
clasper with one component has the degree of that tree clasper.  The source gives the degree to
the strict forest claspers, whose components are strict tree claspers.

See more: habiro-claspers p.20; habiro-claspers p.20
Convention: the degree is an element of `ℕ∞`, and the forest clasper without components gets `⊤`, the infimum of the empty family, where the least degree of a component has no meaning; the number is attached to every forest clasper and is the degree of the source when the forest clasper is strict. -/
noncomputable def degree (F : ForestClasper o γ) : ℕ∞ :=
  ⨅ i, ((F.tree i).degree : ℕ∞)

/-- The set `F_k(γ)` of the simple strict forest claspers of degree `k` for `γ`: the forest
claspers `T₁ ∪ ⋯ ∪ T_p`, with `p ≥ 0`, each of whose components is a simple strict tree clasper
for `γ` of degree `k`.  The forest clasper without components belongs to `F_k(γ)`, and a forest
clasper with a component of another degree does not.

See more: habiro-claspers p.32
See more: habiro-claspers p.25
See more: habiro-claspers p.36; habiro-claspers p.32 ; habiro-claspers p.25
Convention: of degree `k` means here that every component has degree `k`, as in the source's use of `F_k`, so that the forest clasper without components belongs to every `F_k(γ)`; the elements carry the numbering of their components and constituents; for `k = 0`, outside the source's range `k ≥ 1`, the set holds the forest claspers without components only, no tree clasper having degree `0`. -/
def simpleOfDegree (o : Manifold.Orientation I M) (γ : Set M) (k : ℕ) : Set (ForestClasper o γ) :=
  {F | F.IsSimple ∧ ∀ i, (F.tree i).degree = k}

end ForestClasper

end Clasper
