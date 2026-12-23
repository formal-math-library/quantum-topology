/-
Coloured graphs on oriented surfaces.
-/
import Canon.BordismPresentation.StringNet.Orientation
import Canon.BordismPresentation.StringNet.Lines

/-!
# Coloured graphs on an oriented surface

A coloured graph consists of finitely many points and piecewise-linear arcs of the surface, an
object on each arc in a chosen direction, and at each vertex a morphism from the unit to the
product of the colours of the half-edges, taken outgoing and counterclockwise. A disc around the
vertex in which the graph is a star with its legs downwards says what counterclockwise means.

## Main definitions

* `BordismPresentation.StringNet.ColouredGraph`: a coloured graph in a part of a surface.
* `BordismPresentation.StringNet.GraphData.IsStar`: in a part of a disc the graph is one vertex
  with straight legs.
* `BordismPresentation.StringNet.GraphData.AgreeOutside`: two graphs coincide outside a set.
-/

open CategoryTheory MonoidalCategory Set Function

universe s v u

namespace BordismPresentation.StringNet

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The data of a coloured graph: points, parametrised paths with their ends and colours, and at
each point a list of half-edges with a morphism. By
`BordismPresentation.StringNets.exists_colouredGraph_iff` they are a coloured graph exactly if the
graph is embedded in the surface and the half-edges at each point are listed counterclockwise. The
laws are the fields of `BordismPresentation.StringNet.ColouredGraph`, which extends it.

See more: kirillov-string-net-turaev-viro p.4
See more: kirillov-string-net-turaev-viro p.3
Convention: the data alone of Definition 2.1, its edge colours and vertex vectors, for a finite graph drawn in any set, over any right rigid monoidal category. The hypotheses on the graph (embedded, incident half-edges counterclockwise) are dropped here; they are the fields of `ColouredGraph`. -/
structure GraphData (S : Type s) where
  /-- The number of vertices. -/
  numVertices : ℕ
  /-- The number of edges. -/
  numEdges : ℕ
  /-- The vertices. -/
  vertex : Fin numVertices → S
  /-- The edges, parametrised by `[0, 1]`. -/
  edge : Fin numEdges → ℝ → S
  /-- The vertex at which an edge starts. -/
  source : Fin numEdges → Fin numVertices
  /-- The vertex at which it ends. -/
  target : Fin numEdges → Fin numVertices
  /-- The colour of an edge in the direction of its parameter. -/
  colour : Fin numEdges → C
  /-- The half-edges at a vertex in order: `(e, true)` at the start of `e`, `(e, false)` at its
  end. -/
  halfEdges : Fin numVertices → List (Fin numEdges × Bool)
  /-- The colour of a vertex: a morphism from the unit to the product of the outgoing colours of
  its half-edges. -/
  vertexColour : ∀ v, 𝟙_ C ⟶ lineObj ((halfEdges v).map fun a => (colour a.1, a.2))

namespace GraphData

variable {C} {S : Type s}

/-- The signed colours of the half-edges at a vertex. -/
abbrev ends (G : GraphData C S) (v : Fin G.numVertices) : List (C × Bool) :=
  (G.halfEdges v).map fun a => (G.colour a.1, a.2)

/-- The points of the surface on the graph. -/
def support (G : GraphData C S) : Set S :=
  range G.vertex ∪ ⋃ e, G.edge e '' Icc (0 : ℝ) 1

/-- A half-edge as a path that starts at its vertex. -/
def germ (G : GraphData C S) (a : Fin G.numEdges × Bool) (t : ℝ) : S :=
  G.edge a.1 (cond a.2 t (1 - t))

/-- In the part `Q` of the plane, carried to the surface by `h`, the graph is a star: the
vertex `v` at the point `m` of its interior, with straight legs to the points `q` of the frontier
of `Q`, the half-edge in the `i`-th place leaving along the leg to the `i`-th point. -/
def IsStar (G : GraphData C S) (h : ℂ → S) (Q : Set ℂ) (v : Fin G.numVertices) (m : ℂ)
    (q : List ℂ) : Prop :=
  m ∈ interior Q ∧ (∀ z ∈ q, z ∈ frontier Q) ∧ q.length = (G.halfEdges v).length ∧
    G.vertex v = h m ∧
    (∀ (i : ℕ) a z, (G.halfEdges v)[i]? = some a → q[i]? = some z → ∃ ψ : ℝ → ℝ,
      ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 1) ∧ ContinuousOn ψ (Icc 0 1) ∧
        MapsTo ψ (Icc 0 1) (Icc 0 1) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, G.germ a (ψ t) = h ((1 - t : ℝ) * m + (t : ℝ) * z)) ∧
    (∀ w, G.vertex w ∈ h '' Q → w = v) ∧
    ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t ∈ h '' Q →
      ∃ z ∈ q, G.edge e t ∈ h '' segment ℝ m z

/-- Outside `K` all of `G` occurs in `G'`: the pieces of edges with their colours and directions,
and the vertices with their ordered half-edges and colours. -/
def OccursOutside (G G' : GraphData C S) (K : Set S) : Prop :=
  (∀ e, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, a < b →
    (∀ t ∈ Icc a b, G.edge e t ∉ K) →
    ∃ e' ψ, G'.colour e' = G.colour e ∧ StrictMonoOn ψ (Icc a b) ∧ ContinuousOn ψ (Icc a b) ∧
      MapsTo ψ (Icc a b) (Icc 0 1) ∧ ∀ t ∈ Icc a b, G'.edge e' (ψ t) = G.edge e t) ∧
  ∀ v, G.vertex v ∉ K → ∃ v', G'.vertex v' = G.vertex v ∧
    ∃ he : G.ends v = G'.ends v',
      G.vertexColour v ≫ eqToHom (congrArg lineObj he) = G'.vertexColour v' ∧
      ∀ (i : ℕ) a, (G.halfEdges v)[i]? = some a → ∃ a', (G'.halfEdges v')[i]? = some a' ∧
        ∃ ε ∈ Ioc (0 : ℝ) 1, ∃ ψ : ℝ → ℝ, ψ 0 = 0 ∧ StrictMonoOn ψ (Icc 0 ε) ∧
          ContinuousOn ψ (Icc 0 ε) ∧ MapsTo ψ (Icc 0 ε) (Icc 0 1) ∧
          ∀ t ∈ Icc (0 : ℝ) ε, G'.germ a' (ψ t) = G.germ a t

/-- Two graphs coincide outside `K`: the pieces of edges and the vertices of either that lie
outside `K` are those of the other, with the same colours, whatever the parametrisations and the
numbering. -/
def AgreeOutside (G G' : GraphData C S) (K : Set S) : Prop :=
  G.OccursOutside G' K ∧ G'.OccursOutside G K

end GraphData

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid (modelWithCornersSelf ℝ ℂ))]

/-- A coloured graph in the part `U` of an oriented surface: finitely many vertices and
piecewise-linear edges in `U`, which are arcs or loops that meet one another and the vertices at
their ends only; an object on every edge in the direction of its parameter, whose opposite
carries the dual object; and at every vertex a morphism from the unit to the product of the
colours of the half-edges there, taken outgoing and counterclockwise. The discs around the vertices
ask for no more than that order: `BordismPresentation.StringNets.exists_colouredGraph_iff`. An open
part is a surface of its own: Definition 2.1 is used for closed surfaces, discs and surfaces without
some points.

See more: kirillov-string-net-turaev-viro p.3
See more: kirillov-string-net-turaev-viro p.4
See more: standard textbooks
Convention: for `U` open, a surface without boundary (else a default): no legs; any right rigid category: pivotal, linear structure enter with `HasValue`, `NetSpace`. An edge is stored one way, `V(ē) = V(e)*` the right dual; the cyclic order has a first half-edge, moved by (1.3). A circle has a vertex. -/
structure ColouredGraph (σ : SurfaceOrientation S) (U : Set S) extends GraphData C S where
  /-- The vertices are distinct. -/
  vertex_injective : Injective vertex
  /-- The vertices lie in `U`. -/
  vertex_mem : ∀ v, vertex v ∈ U
  /-- The edges are piecewise linear. -/
  isPLPath : ∀ e, IsPLPath (edge e)
  /-- An edge starts at its source. -/
  edge_zero : ∀ e, edge e 0 = vertex (source e)
  /-- An edge ends at its target. -/
  edge_one : ∀ e, edge e 1 = vertex (target e)
  /-- An edge does not meet itself away from its ends. -/
  edge_injOn : ∀ e, InjOn (edge e) (Ioo 0 1)
  /-- Away from the ends an edge lies in `U` and off the vertices. -/
  edge_mem : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, edge e t ∈ U \ range vertex
  /-- Two edges do not meet away from their ends. -/
  edge_disjoint : ∀ e e', e ≠ e' → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1,
    edge e t ≠ edge e' t'
  /-- No half-edge is listed twice. -/
  nodup_halfEdges : ∀ v, (halfEdges v).Nodup
  /-- The half-edges at a vertex are the starts and ends of edges there. -/
  mem_halfEdges : ∀ v a, a ∈ halfEdges v ↔ cond a.2 (source a.1 = v) (target a.1 = v)
  /-- Around a vertex the graph is that vertex, its half-edges counterclockwise in their order. -/
  star : ∀ v, ∃ h : ℂ → S, IsEmbeddedDisc σ U h ∧
    toGraphData.IsStar h unitSquare v ⟨1 / 2, 1 / 2⟩
      ((List.range (halfEdges v).length).map fun i =>
        ⟨(i + 1 : ℝ) / ((halfEdges v).length + 1), 0⟩)

variable {C}

/-- A coloured graph in `U` seen in a larger part of the surface. -/
def ColouredGraph.ofSubset {σ : SurfaceOrientation S} {U U' : Set S} (hU : U ⊆ U')
    (G : ColouredGraph C σ U) : ColouredGraph C σ U' :=
  { G with
    vertex_mem := fun v => hU (G.vertex_mem v)
    edge_mem := fun e t ht => ⟨hU (G.edge_mem e t ht).1, (G.edge_mem e t ht).2⟩
    star := fun v =>
      let ⟨h, hh, hp⟩ := G.star v
      ⟨h, hh.mono hU, hp⟩ }

/-- The graph with no vertices and no edges. -/
def ColouredGraph.empty (σ : SurfaceOrientation S) (U : Set S) : ColouredGraph C σ U where
  numVertices := 0
  numEdges := 0
  vertex := Fin.elim0
  edge := Fin.elim0
  source := Fin.elim0
  target := Fin.elim0
  colour := Fin.elim0
  halfEdges := Fin.elim0
  vertexColour v := v.elim0
  vertex_injective v := v.elim0
  vertex_mem v := v.elim0
  isPLPath e := e.elim0
  edge_zero e := e.elim0
  edge_one e := e.elim0
  edge_injOn e := e.elim0
  edge_mem e := e.elim0
  edge_disjoint e := e.elim0
  nodup_halfEdges v := v.elim0
  mem_halfEdges v := v.elim0
  star v := v.elim0

end BordismPresentation.StringNet
