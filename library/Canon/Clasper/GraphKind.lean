/-
Admissible, strict and simple graph claspers, after Habiro, Claspers and finite type invariants
of links, §8.2.
-/
import Canon.Clasper.Graph

/-!
# Admissible, strict and simple graph claspers

A graph clasper for a link `γ` is a clasper whose constituents are leaves, disk-leaves and
nodes, joined by edges.  It is admissible if each of its components contains a disk-leaf,
strict if it is admissible and has no leaves, and simple if each of its disk-leaves meets `γ`
in exactly one point.

## Main definitions

* `Clasper.GraphClasper.IsOfKind admissible strict simple G`: the graph clasper `G` is
  admissible, strict, simple, according to which of the three flags are set.
-/

open scoped Manifold ContDiff

namespace Clasper

namespace GraphClasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M}

/-- The graph clasper `G` for `γ` in the oriented manifold `(M, o)` is an **admissible**, a
**strict**, a **simple graph clasper**, according to the flags that are set.  A graph clasper is
a clasper all of whose constituents are leaves, disk-leaves and nodes, the remaining pieces
being edges; these are the terms of `Clasper.GraphClasper`, and `G.IsOfKind false false false`
asks nothing more.

* Admissible: every component of `G`, that is, the connected component in the surface of `G` of
  each of its points, contains at least one disk-leaf.  This is asked if the flag `admissible`
  or the flag `strict` is set.
* Strict: `G` is admissible and has no leaves at all.  The flag `strict` asks for both.
* Simple: each disk-leaf of `G` meets `γ` in exactly one point.  This is asked if the flag
  `simple` is set.

See more: habiro-claspers p.67
Convention: Boolean flags choose the properties, several at once: `IsOfKind true false false` is "admissible", `IsOfKind false true false` "strict", `IsOfKind false false true` "simple"; `γ` is any subset of `M`; `M` is oriented, as for `Clasper.GraphClasper`, the source orienting all its 3-manifolds. -/
def IsOfKind (admissible strict simple : Bool) (G : GraphClasper o γ) : Prop :=
  (admissible ∨ strict →
      ∀ x ∈ G.carrier, ∃ d, G.diskLeaf d ⊆ connectedComponentIn G.carrier x) ∧
    (strict → G.numLeaves = 0) ∧ (simple → ∀ d, ∃ x, G.diskLeaf d ∩ γ = {x})

end GraphClasper

end Clasper
