/-
Presentations of ribbon graphs by plexuses in skeletons of closed manifolds.
-/
import Canon.EulerStructure.Canonical
import Canon.FurtherTheory.GraphHQFT.Colouring
import Canon.Lemmas.Triangulation.SignedChain

/-!
# Presentations of graphs by plexuses

A ribbon graph in a closed manifold is drawn as a plexus in a skeleton. The plexus cuts the faces of
the skeleton into pieces. A homotopy class of maps from the complement of the graph to a pointed
space labels these pieces by elements of the fundamental group.

## Main definitions

* `FurtherTheory.GraphHQFT.PlexusPresentation`: presentations of a `G`-graph by plexuses in
  skeletons dual to triangulations.
* `FurtherTheory.GraphHQFT.PlexusPresentation.Face`: the faces of the plexus.
* `FurtherTheory.GraphHQFT.PlexusPresentation.IsLabel`: the labels of the faces.
* `FurtherTheory.GraphHQFT.StateSumPresentation`: presentations in a normal form, in which each half
  of an arc crosses two edges of the skeleton.
-/

open Set RibbonGraphB
open scoped Manifold unitInterval

universe w' v'

noncomputable section

namespace TriangulationB

variable {M : Type*} [TopologicalSpace M] (T : TriangulationB M)

/-- The triangles `t` are a row from the edge `a` to the edge `b`.  Each one is entered at its long
side, between its first and last vertex, and left at the side without its last vertex, if it is
marked `true`, or at the side without its first one. -/
def IsRow {n : ℕ} (t : Fin n → T.Simplex 2 × Bool) (a b : T.Simplex 1) : Prop :=
  ∃ e : Fin (n + 1) → T.Simplex 1, e 0 = a ∧ e (Fin.last n) = b ∧
    ∀ i, (t i).1.face 1 = e i.castSucc ∧ (t i).1.face (bif (t i).2 then 2 else 0) = e i.succ

end TriangulationB

namespace FurtherTheory.GraphHQFT

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The places of arcs on the bases of coupons. -/
abbrev Leg : Type :=
  Σ (c : Fin Γ.coupons) (top : Bool), Fin (Γ.legs c top).length

variable {Γ} (l : Γ.Leg)

/-- The end of an arc at a place. -/
abbrev Leg.tip : Fin Γ.arcs × Bool :=
  (Γ.legs l.1 l.2.1).get l.2.2

/-- The way in the coupon from its middle to the place of the arc, where it arrives straight. -/
def Leg.way : Set (ℝ × ℝ) :=
  (fun t : ℝ => (AffineMap.lineMap (1 / 2) (legPlace l.2.2 l.2.1).1.1 (t * (2 - t)),
    AffineMap.lineMap (1 / 2) (level l.2.1) t)) '' Icc 0 1

/-- The **strip** at a place: the way from the middle of the coupon to the middle of the arc,
thickened along the framing. -/
def Leg.strip : Set W.W :=
  Γ.coupon l.1 '' {q | (q.1, q.2.1) ∈ l.way ∧ q.2.2 ∈ Icc (-1 : ℝ) 1} ∪
  Γ.arc l.tip.1 '' {q | q.1 = 1 / 2 ∧ q.2.1 ∈ uIcc (level l.tip.2) (1 / 2) ∧
    q.2.2 ∈ Icc (-1 : ℝ) 1}

end RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- A **presentation** of the `G`-graph `P` in a closed manifold for its state sum: a plexus in a
skeleton that represents the ribbon graph, a map in the homotopy class and a system of tracks.

The skeleton is dual to a triangulation: its balls are those around the vertices, and its edges are
dual to triangles. The strips of the graph, from the middles of the coupons to those of the arcs and
thickened along the framing, are subcomplexes. There are vertices behind and in front of the middle
of every coupon and of every arc, and a strip consists of two triangles, `near` the coupon and `far`
from it. So a coupon lies in one face of the skeleton, and each half of an arc crosses two edges.

The map sends the vertices to the base point `x` of `X`.  The track of a stratum leads to the vertex
in front of it, and its image is trivial.

See more: turaev-virelizier-3-dimensional-homotopy p.35
See more: turaev-virelizier-3-dimensional-homotopy p.36
See more: turaev-virelizier-3-dimensional-homotopy p.34
Convention: a normal form of the source's choices, which every graph has after the stabilisation of arcs that return to their coupons: skeletons dual to `C¹` triangulations, plexuses without crossings and with two switches in each half of an arc, maps for which the tracks have trivial images. -/
structure StateSumPresentation (P : GGraph X x) where
  boundary_eq : (𝓡∂ (2 + 1)).boundary P.space.W = ∅
  /-- The triangulation. -/
  T : TriangulationB P.space.W
  isOfClass : T.IsOfClass (𝓡∂ (2 + 1)) 1
  /-- The signs of the tetrahedra. -/
  sign : T.Simplex 3 → ℤˣ
  isFundamentalCycle :
    Manifold.IsFundamentalCycle P.space.orientation.toOrientation (T.signedChain sign)
  vertex_mem : ∀ v, T.vertex v ∈ P.graph.supportᶜ
  /-- The vertex behind the middle of an arc or a coupon. -/
  back : P.graph.Stratum → Fin T.numVertices
  /-- The vertex in front of the middle of an arc or a coupon. -/
  front : P.graph.Stratum → Fin T.numVertices
  vertex_back : ∀ e, T.vertex (back e) = P.graph.thick e (1 / 2, 1 / 2, -1)
  vertex_front : ∀ e, T.vertex (front e) = P.graph.copy e
  /-- A coupon meets only simplices that contain the edge through its middle. -/
  coupon_pos : ∀ c, ∀ q ∈ unitSquare,
    0 < (T.toHomeomorph.symm (P.graph.coupon c (q.1, q.2, 0))).1 (back (.inr c)) ∧
      0 < (T.toHomeomorph.symm (P.graph.coupon c (q.1, q.2, 0))).1 (front (.inr c))
  /-- The diagonal of a strip rises, from the vertex behind the coupon to the one in front of the
  arc, or falls, from the vertex in front of the coupon to the one behind the arc. -/
  rises : P.graph.Leg → Bool
  /-- The triangle of a strip next to the coupon. -/
  near : P.graph.Leg → T.Simplex 2
  near_vertex : ∀ l, ⇑(near l).vertex =
    if rises l then ![back (.inr l.1), front (.inl l.tip.1), front (.inr l.1)]
    else ![back (.inr l.1), back (.inl l.tip.1), front (.inr l.1)]
  /-- The triangle of a strip next to the middle of the arc. -/
  far : P.graph.Leg → T.Simplex 2
  far_vertex : ∀ l, ⇑(far l).vertex =
    if rises l then ![back (.inr l.1), back (.inl l.tip.1), front (.inl l.tip.1)]
    else ![back (.inl l.tip.1), front (.inl l.tip.1), front (.inr l.1)]
  strip_eq : ∀ l : P.graph.Leg, l.strip = T.simplex (near l).1 ∪ T.simplex (far l).1
  /-- A map in the homotopy class. -/
  map : P.mapClass.Rep
  map_vertex : ∀ v, map.1.1 ⟨T.vertex v, vertex_mem v⟩ = x
  /-- The base points at which the tracks start. -/
  point : P.graph.Stratum → P.Point
  /-- The tracks. -/
  track : ∀ e, P.Track (point e) e
  track_map : ∀ e, ∃ h, ((track e).map map.1.1).cast (map.1.2 _ (point e).2).symm h = .refl x

namespace StateSumPresentation

variable {P : GGraph X x} (Q : StateSumPresentation P)

/-- A triangle seen from one of its sides. A strip is seen from the left for `true`, looking along
the arc towards the coupon with the framing pointing towards the viewer. -/
abbrev Side : Type :=
  Q.T.Simplex 2 × Bool

/-- The triangle opposite to the vertex `i` of a tetrahedron, seen from there. -/
def side (s : Q.T.Simplex 3) (i : Fin 4) : Q.Side :=
  (s.face i, decide ((-1) ^ (i : ℕ) * Q.sign s = -1))

/-- Two triangles, seen from one side each, have a common edge on which these sides are not
separated by a strip: they are the two sides of a triangle that is in no strip, or belong to one
tetrahedron. -/
def Meets (a b : Q.Side × Fin 3) : Prop :=
  a.1.1.face a.2 = b.1.1.face b.2 ∧
    (a.1.1 = b.1.1 ∧ a.1.1 ∉ range Q.near ∪ range Q.far ∨
      ∃ s, a.1 ∈ range (Q.side s) ∧ b.1 ∈ range (Q.side s))

/-- The faces of the plexus: the pieces into which it cuts the faces of the skeleton, which are dual
to the edges of the triangulation. -/
def Face : Type :=
  Quot Q.Meets

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The element `a` is the label of the face `r`: the map sends a path through a tetrahedron, from
the upper to the lower vertex of an edge, to a loop with this class. -/
def IsLabel (r : Q.Face) (a : G) : Prop :=
  ∃ s i j, r = Quot.mk _ (Q.side s i, j) ∧
    ∃ δ : Path (⟨_, Q.vertex_mem (((s.face i).face j).vertex 1)⟩ : ↥P.graph.supportᶜ)
        ⟨_, Q.vertex_mem (((s.face i).face j).vertex 0)⟩,
      (∀ t ∈ Ioo (0 : I) 1, ∀ v ∈ s.1, 0 < (Q.T.toHomeomorph.symm (δ t)).1 v) ∧
        ∃ p : Path x x, (∀ t, p t = Q.map.1.1 (δ t)) ∧ φ (.mk p) = a

end StateSumPresentation

/-- A **presentation** of the `G`-graph `P` in a closed manifold for its state sum: a plexus in a
skeleton that represents the ribbon graph, a map in the homotopy class and a system of tracks.

The skeleton is dual to a triangulation: its balls are those around the vertices, its faces are dual
to the edges and its edges to the triangles. An arc or a coupon is in its middle in the face dual to
an edge, which runs from back to front. The strips of the graph, from the middles of the coupons to
those of the arcs and thickened along the framing, are rows of triangles. So a coupon lies in one
face of the skeleton, and an arc crosses the edges that are dual to these triangles.

The map sends the vertices to the base point `x` of `X`.  The track of a stratum leads to the vertex
in front of it, and its image is trivial.

See more: turaev-virelizier-3-dimensional-homotopy p.35
See more: turaev-virelizier-3-dimensional-homotopy p.36
See more: turaev-virelizier-3-dimensional-homotopy p.34
Convention: skeletons are dual to `C¹` triangulations, balls, faces and edges to vertices, edges and triangles; the graph itself is the plexus, without crossings; towards the middles of arcs a switch leads from the edge `02` of its triangle to `01` or `12`, as a fine triangulation allows; tracks have trivial images. -/
structure PlexusPresentation (P : GGraph X x) where
  boundary_eq : (𝓡∂ (2 + 1)).boundary P.space.W = ∅
  /-- The triangulation. -/
  T : TriangulationB P.space.W
  isOfClass : T.IsOfClass (𝓡∂ (2 + 1)) 1
  /-- The signs of the tetrahedra. -/
  sign : T.Simplex 3 → ℤˣ
  isFundamentalCycle :
    Manifold.IsFundamentalCycle P.space.orientation.toOrientation (T.signedChain sign)
  vertex_mem : ∀ v, T.vertex v ∈ P.graph.supportᶜ
  /-- The edge through the middle of an arc or a coupon. -/
  edge : P.graph.Stratum → T.Simplex 1
  vertex_back : ∀ e, T.vertex ((edge e).vertex 0) = P.graph.thick e (1 / 2, 1 / 2, -1)
  vertex_front : ∀ e, T.vertex ((edge e).vertex 1) = P.graph.copy e
  /-- A coupon meets only simplices that contain the edge through its middle. -/
  coupon_pos : ∀ c, ∀ q ∈ unitSquare, ∀ i,
    0 < (T.toHomeomorph.symm (P.graph.coupon c (q.1, q.2, 0))).1 ((edge (.inr c)).vertex i)
  /-- The number of triangles in a strip. -/
  number : P.graph.Leg → ℕ
  /-- The triangles of a strip, from the coupon to the middle of the arc. -/
  strip : ∀ l, Fin (number l) → T.Simplex 2 × Bool
  isRow : ∀ l, T.IsRow (strip l) (edge (.inr l.1)) (edge (.inl l.tip.1))
  strip_eq : ∀ l : P.graph.Leg, l.strip = ⋃ i, T.simplex (strip l i).1.1
  /-- A map in the homotopy class. -/
  map : P.mapClass.Rep
  map_vertex : ∀ v, map.1.1 ⟨T.vertex v, vertex_mem v⟩ = x
  /-- The base points at which the tracks start. -/
  point : P.graph.Stratum → P.Point
  /-- The tracks. -/
  track : ∀ e, P.Track (point e) e
  track_map : ∀ e, ∃ h, ((track e).map map.1.1).cast (map.1.2 _ (point e).2).symm h = .refl x

namespace PlexusPresentation

variable {P : GGraph X x} (Q : PlexusPresentation P)

/-- The triangles of the strips. They are dual to the edges of the skeleton that the plexus
crosses. -/
def switches : Set (Q.T.Simplex 2) :=
  {t | ∃ l i, (Q.strip l i).1 = t}

/-- A triangle seen from one of its sides. A strip is seen from the left for `true`, looking along
the arc towards the coupon with the framing pointing towards the viewer. -/
abbrev Side : Type :=
  Q.T.Simplex 2 × Bool

/-- The triangle opposite to the vertex `i` of a tetrahedron, seen from there. -/
def side (s : Q.T.Simplex 3) (i : Fin 4) : Q.Side :=
  (s.face i, decide ((-1) ^ (i : ℕ) * Q.sign s = -1))

/-- Two triangles, seen from one side each, have a common edge on which these sides are not
separated by a strip: they are the two sides of a triangle that is in no strip, or belong to one
tetrahedron. -/
def Meets (a b : Q.Side × Fin 3) : Prop :=
  a.1.1.face a.2 = b.1.1.face b.2 ∧
    (a.1.1 = b.1.1 ∧ a.1.1 ∉ Q.switches ∨ ∃ s, a.1 ∈ range (Q.side s) ∧ b.1 ∈ range (Q.side s))

/-- The faces of the plexus: the pieces into which it cuts the faces of the skeleton, which are dual
to the edges of the triangulation. -/
def Face : Type :=
  Quot Q.Meets

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The element `a` is the label of the face `r`: the map sends a path through a tetrahedron, from
the upper to the lower vertex of an edge, to a loop with this class. -/
def IsLabel (r : Q.Face) (a : G) : Prop :=
  ∃ s i j, r = Quot.mk _ (Q.side s i, j) ∧
    ∃ δ : Path (⟨_, Q.vertex_mem (((s.face i).face j).vertex 1)⟩ : ↥P.graph.supportᶜ)
        ⟨_, Q.vertex_mem (((s.face i).face j).vertex 0)⟩,
      (∀ t ∈ Ioo (0 : I) 1, ∀ v ∈ s.1, 0 < (Q.T.toHomeomorph.symm (δ t)).1 v) ∧
        ∃ p : Path x x, (∀ t, p t = Q.map.1.1 (δ t)) ∧ φ (.mk p) = a

end PlexusPresentation

end FurtherTheory.GraphHQFT
