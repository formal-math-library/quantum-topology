import Canon.Jacobi.Diagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Card

/-!
# Presentations of chord diagrams with support a 1-manifold

Le, Murakami and Ohtsuki take a compact oriented 1-manifold `X` with labelled components and call
a *chord diagram with support `X`* the manifold `X` together with a vertex-oriented uni-trivalent
graph, the dashed graph, whose univalent vertices lie on `X`; two diagrams that differ by a
homeomorphism preserving the components and the orientation of `X` are the same diagram. Unlike
the diagrams of `Jacobi.TangleDiagram`, the dashed graph may have connected components without
univalent vertices.

A diagram is written down with choices: names for its vertices, a numbering of the three
half-edges at each trivalent vertex in their cyclic order, and a starting point on each circle of
the support. `Jacobi.ListedDiagram X` is the type of these presentations, for the 1-manifold with
components `X`. The space that the diagrams span, `Jacobi.SupportSpace` in
`Canon.Jacobi.SupportSpace`, is told which components are circles and identifies the
presentations of one diagram.
-/

namespace Jacobi

/-- Names for the vertices of a dashed graph: a finite set `V` for the trivalent vertices and a
finite set `L` for the univalent ones, with decidable equality. -/
def VertexNames : Type 1 :=
  Σ V L : Type, (Fintype V × DecidableEq V) × (Fintype L × DecidableEq L)

namespace VertexNames

/-- The names of the trivalent vertices. -/
@[implicit_reducible]
def V : VertexNames → Type
  | ⟨V, _⟩ => V

/-- The names of the univalent vertices. -/
@[implicit_reducible]
def L : VertexNames → Type
  | ⟨_, L, _⟩ => L

instance : (T : VertexNames) → Fintype T.V
  | ⟨_, _, i, _⟩ => i.1

instance : (T : VertexNames) → DecidableEq T.V
  | ⟨_, _, i, _⟩ => i.2

instance : (T : VertexNames) → Fintype T.L
  | ⟨_, _, _, i⟩ => i.1

instance : (T : VertexNames) → DecidableEq T.L
  | ⟨_, _, _, i⟩ => i.2

end VertexNames

/-- The presentations of the chord diagrams with support a 1-manifold whose components are
labelled by `X`: finite sets `V` and `L` of names for the trivalent and the univalent vertices of
the dashed graph, the graph as a perfect matching of the half-edges, and, for each component `x`,
the list of the univalent vertices that lie on `x`, in the order in which they are met along its
orientation, from the starting point if `x` is a circle. Every univalent vertex lies on exactly
one component, once. Nothing is asked of the connected components of the graph: they may have no
univalent vertex. -/
def ListedDiagram (X : Type) : Type 1 :=
  Σ T : VertexNames, Σ' (_ : Diagram T.V T.L) (legs : X → List T.L) (_ : ∀ x, (legs x).Nodup)
    (_ : ∀ x y, x ≠ y → (legs x).Disjoint (legs y)), ∀ l, ∃ x, l ∈ legs x

namespace ListedDiagram

variable {X : Type}

/-- The names of the vertices of the dashed graph. -/
abbrev names : ListedDiagram X → VertexNames
  | ⟨T, _⟩ => T

/-- The trivalent vertices of the dashed graph. -/
abbrev V (D : ListedDiagram X) : Type :=
  D.names.V

/-- The univalent vertices of the dashed graph. -/
abbrev L (D : ListedDiagram X) : Type :=
  D.names.L

/-- The dashed graph: a perfect matching of the half-edges. -/
abbrev graph : (D : ListedDiagram X) → Diagram D.V D.L
  | ⟨_, G, _⟩ => G

/-- The univalent vertices on each component, in order. -/
abbrev legs : (D : ListedDiagram X) → X → List D.L
  | ⟨_, _, legs, _⟩ => legs

theorem legs_nodup : ∀ (D : ListedDiagram X) (x : X), (D.legs x).Nodup
  | ⟨_, _, _, h, _⟩ => h

theorem legs_disjoint :
    ∀ (D : ListedDiagram X) (x y : X), x ≠ y → (D.legs x).Disjoint (D.legs y)
  | ⟨_, _, _, _, h, _⟩ => h

theorem legs_cover : ∀ (D : ListedDiagram X) (l : D.L), ∃ x, l ∈ D.legs x
  | ⟨_, _, _, _, _, h⟩ => h

/-- The presentation with the names `T` of the vertices, the dashed graph `graph` and the lists
`legs` of the univalent vertices on the components. -/
abbrev ofNames (T : VertexNames) (graph : Diagram T.V T.L) (legs : X → List T.L)
    (legs_nodup : ∀ x, (legs x).Nodup)
    (legs_disjoint : ∀ x y, x ≠ y → (legs x).Disjoint (legs y))
    (legs_cover : ∀ l, ∃ x, l ∈ legs x) : ListedDiagram X :=
  ⟨T, graph, legs, legs_nodup, legs_disjoint, legs_cover⟩

/-- The presentation with the trivalent vertices `V`, the univalent vertices `L`, the dashed graph
`graph` and the lists `legs` of the univalent vertices on the components. -/
abbrev mk (V L : Type) [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] (graph : Diagram V L)
    (legs : X → List L) (legs_nodup : ∀ x, (legs x).Nodup)
    (legs_disjoint : ∀ x y, x ≠ y → (legs x).Disjoint (legs y))
    (legs_cover : ∀ l, ∃ x, l ∈ legs x) : ListedDiagram X :=
  ofNames ⟨V, L, (inferInstance, inferInstance), (inferInstance, inferInstance)⟩ graph legs
    legs_nodup legs_disjoint legs_cover

/-- The degree of a chord diagram: half the number of the vertices of its dashed graph, the
trivalent and the univalent ones together. That number is even, so the half is exact. -/
def degree (D : ListedDiagram X) : ℕ :=
  (Fintype.card D.V + Fintype.card D.L) / 2

end ListedDiagram

end Jacobi
