import Canon.Jacobi.TangleSpace
import Canon.Jacobi.Operations
import Mathlib.Algebra.Lie.Free
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Relation

/-!
# Tree diagrams and the tree part of the space of Jacobi diagrams

A Jacobi diagram is a tree when its graph is connected and has no cycle. The classes of the
diagrams that have a cycle span a submodule of every space of diagrams; the quotient by it is the
tree-reduced part. A tree with coloured legs gives, for each of its legs `v`, a Lie word `T_v` in
the colours of the other legs: the tree is read from the root `v`, and every trivalent vertex
becomes a bracket.

## Main definitions

* `Jacobi.Diagram.HasCycle`: the graph has a cycle.
* `Jacobi.TangleSpace.cyclePart k κ`: the span of the classes of the diagrams having a cycle.
* `Jacobi.TangleDiagram.IsTree`: the diagram is a tree.
* `Jacobi.TangleDiagram.treeTensor R D`: the tensor `∑_v a_{c(v)} ⊗ T_v` of a diagram with
  coloured legs.
-/

noncomputable section

open TensorProduct

namespace Jacobi

namespace Diagram

variable {V L : Type*}

/-- A step of a walk on the graph that does not turn back: the walk leaves a vertex through the
half-edge `x`, follows the edge of `x`, and leaves the vertex at its other end through `y`, a
half-edge at that vertex other than the one through which it arrived. -/
def Step (D : Diagram V L) (x y : HalfEdge V L) : Prop :=
  vertexOf y = vertexOf (D.pair x) ∧ y ≠ D.pair x

/-- The graph has a cycle: some walk of at least one step that never turns back returns to the
half-edge through which it started, and so can be repeated for ever. A loop at a vertex and a pair
of edges with the same ends are cycles; a finite graph has such a walk exactly when it is not a
forest. -/
def HasCycle (D : Diagram V L) : Prop :=
  ∃ x, Relation.TransGen D.Step x x

/-- The Lie word seen through the half-edge `x`, read to the depth `n`, when the leg `l` carries
the letter `c l`: across the edge of `x` there is either a leg, which gives its letter, or a
trivalent vertex entered through its slot `i`, which gives the bracket of the words seen through
its slots `i + 2` and `i + 1`, in this order. At depth zero the word is zero. -/
def lieWord (R : Type*) [CommRing R] {X : Type*} (D : Diagram V L) (c : L → X) :
    ℕ → HalfEdge V L → FreeLieAlgebra R X
  | 0, _ => 0
  | n + 1, x =>
    match D.pair x with
    | Sum.inr l => FreeLieAlgebra.of R (c l)
    | Sum.inl (v, i) => ⁅lieWord R D c n (Sum.inl (v, i + 2)), lieWord R D c n (Sum.inl (v, i + 1))⁆

end Diagram

namespace TangleSpace

/-- The span of the classes of the diagrams that have a cycle, in the space of Jacobi diagrams on
the sites `S` of kinds `κ`. The quotient of the space by this submodule is its tree-reduced part:
an element has vanishing tree part exactly when it lies in this submodule.

See more: Habegger–Masbaum, The Kontsevich integral and Milnor's invariants
Convention: the cycle is a cycle of the graph of the diagram alone; the skeleton is not part of the graph. -/
def cyclePart (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind) :
    Submodule k (TangleSpace k κ) :=
  Submodule.span k {x | ∃ D : TangleDiagram S, D.graph.HasCycle ∧ x = of k κ D}

end TangleSpace

namespace TangleDiagram

variable {S : Type}

/-- The site at which a leg of a diagram sits. -/
def site (D : TangleDiagram S) (l : D.L) : S :=
  Classical.choose (D.legs_cover l)

/-- A tree diagram: the graph is connected and has no cycle. -/
def IsTree (D : TangleDiagram S) : Prop :=
  D.graph.Connected ∧ ¬ D.graph.HasCycle

/-- The tensor `∑_v a_{c(v)} ⊗ T_v` of a diagram whose legs are coloured by their sites, in
`H ⊗ L(H)` for the free module `H` and the free Lie algebra `L(H)` on the sites: `v` runs over
the legs, `c(v)` is the site of `v`, and `T_v` is the Lie word, in the colours of the other legs,
read from the root `v`: a trivalent vertex entered, on the way from the root, through one of its
half-edges gives the bracket of the words of the next-but-one and of the next half-edge in its
cyclic order, in this order. The words are read to a depth equal to the number of half-edges,
which exhausts a tree. -/
def treeTensor (R : Type*) [CommRing R] (D : TangleDiagram S) :
    (S →₀ R) ⊗[R] FreeLieAlgebra R S :=
  ∑ l : D.L, Finsupp.single (D.site l) (1 : R) ⊗ₜ[R]
    D.graph.lieWord R D.site (Fintype.card (HalfEdge D.V D.L)) (Sum.inr l)

end TangleDiagram

end Jacobi

end
