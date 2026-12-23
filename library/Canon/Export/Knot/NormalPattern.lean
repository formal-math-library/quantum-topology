import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Finset.Card
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# Arc patterns on the triangles of a simplicial complex

A surface in general position to a triangulated pseudomanifold traces on the 2-skeleton a pattern
of arcs: finitely many points on the edges, joined in pairs across each triangle without crossing.
This file gives such patterns on the triangles of any simplicial complex, their weight, and the
conditions of being normal, reduced and acyclic.

## Main definitions

* `Export.IsPseudomanifold K`: a three-dimensional pseudomanifold, possibly with boundary:
  finite, pure, strongly connected and non-singular along edges.
* `Export.ArcPattern K`: a pattern of arcs on the triangles of `K`, with `ArcPattern.weight`,
  `ArcPattern.count`, `ArcPattern.IsNormal`, `ArcPattern.IsReduced` and `ArcPattern.IsAcyclic`.
-/

namespace Export

variable {V : Type*}

/-- Two tetrahedra of `K` are adjacent at a set `e` of vertices when they share a triangle that
contains `e`. For empty `e` this is adjacency across any triangle. -/
def IsAdjacentAt (K : PreAbstractSimplicialComplex V) (e u w : Finset V) : Prop :=
  u ∈ K.faces ∧ u.card = 4 ∧ w ∈ K.faces ∧ w.card = 4 ∧
    ∃ F : Finset V, F.card = 3 ∧ e ⊆ F ∧ F ⊆ u ∧ F ⊆ w

/-- A three-dimensional **pseudomanifold**, possibly with boundary: a nonempty finite abstract
simplicial complex in which every face lies in a tetrahedron, every triangle lies in at most two
tetrahedra and any two tetrahedra are joined by a chain of tetrahedra in which neighbours share a
triangle (strong connectivity), such that moreover the tetrahedra at each edge are joined by such
chains through triangles at that edge. Thus the link of each edge is one path or one circle, while
vertices may be singular.

This is more than `Published2.Pseudomanifold.IsPseudomanifoldWithBoundary K 3` asks, the wider notion
in which only every face lies in a tetrahedron and every triangle in at most two: here the complex is
also finite, nonempty and strongly connected, and so is the star of each of its edges.

See more: standard textbooks
Convention: the classical notion (Seifert–Threlfall) in dimension three, asked to be non-singular along edges as in normal surface theory; boundary and singular vertices are allowed; an abstract simplicial complex is a family of nonempty finite vertex sets closed under nonempty subsets. -/
structure IsPseudomanifold (K : PreAbstractSimplicialComplex V) : Prop where
  /-- There are only finitely many faces. -/
  finite_faces : K.faces.Finite
  /-- The complex is not empty. -/
  nonempty : K.faces.Nonempty
  /-- Every face lies in a tetrahedron. -/
  exists_tetrahedron : ∀ s ∈ K.faces, ∃ t ∈ K.faces, t.card = 4 ∧ s ⊆ t
  /-- Every triangle lies in at most two tetrahedra. -/
  ncard_tetrahedra_le : ∀ F ∈ K.faces, F.card = 3 →
    {t | t ∈ K.faces ∧ t.card = 4 ∧ F ⊆ t}.ncard ≤ 2
  /-- Strong connectivity: any two tetrahedra are joined across triangles. -/
  strongly_connected : ∀ s ∈ K.faces, s.card = 4 → ∀ t ∈ K.faces, t.card = 4 →
    Relation.EqvGen (IsAdjacentAt K ∅) s t
  /-- Any two tetrahedra at an edge are joined across triangles at that edge. -/
  connected_at_edge : ∀ e ∈ K.faces, e.card = 2 → ∀ s ∈ K.faces, s.card = 4 → e ⊆ s →
    ∀ t ∈ K.faces, t.card = 4 → e ⊆ t → Relation.EqvGen (IsAdjacentAt K e) s t

/-- The point `x`, given by its edge and its place there, is one of the points `S` lying on the
sides of the triangle `F` of `K`. -/
def IsRimPoint (K : PreAbstractSimplicialComplex V) (S : Finset (Finset V × ℤ)) (F : Finset V)
    (x : Finset V × ℤ) : Prop :=
  F ∈ K.faces ∧ F.card = 3 ∧ x ∈ S ∧ x.1 ⊆ F

variable [LinearOrder V]

/-- The place of a point on the rim of the triangle with vertices `a < b < c`, run through from
`a` by way of `b` and `c` back to `a`. Places along an edge grow from its lower vertex to its
higher one, so the side `ac` is run through backwards. -/
def rimPlace (F : Finset V) (x : Finset V × ℤ) : ℕ ×ₗ ℤ :=
  if ∀ v ∈ x.1, ∃ w ∈ F, v < w then toLex (0, x.2)
  else if ∀ v ∈ x.1, ∃ w ∈ F, w < v then toLex (1, x.2)
  else toLex (2, -x.2)

/-- A **pattern of arcs** on the triangles of an abstract simplicial complex `K`: finitely many
points on the edges (the faces with two vertices), and in every triangle (face with three vertices)
a division of the points on its three sides into pairs, the two ends of an arc, such that disjoint
arcs can be drawn inside the triangle, that is, no two pairs interleave on its rim.

See more: standard textbooks
Convention: a point is an edge and an integer place on it, rising from its lower to its higher vertex in a fixed linear order of the vertices; arcs with both ends on one side are allowed (see `IsNormal`); a triangle sends a point off its rim to itself; complexes are abstract. -/
structure ArcPattern (K : PreAbstractSimplicialComplex V) where
  /-- The points where the arcs meet the edges, each an edge with a place on it. -/
  points : Finset (Finset V × ℤ)
  /-- Every point is on an edge of the complex. -/
  edge_mem : ∀ x ∈ points, x.1 ∈ K.faces ∧ x.1.card = 2
  /-- The other end of the arc in a triangle at a point. -/
  partner : Finset V → Finset V × ℤ → Finset V × ℤ
  /-- The other end of an arc is again a point on the rim of the same triangle. -/
  partner_mem : ∀ F x, IsRimPoint K points F x → IsRimPoint K points F (partner F x)
  /-- The two ends of an arc are distinct. -/
  partner_ne : ∀ F x, IsRimPoint K points F x → partner F x ≠ x
  /-- Each end of an arc is the other end of the other. -/
  partner_partner : ∀ F x, IsRimPoint K points F x → partner F (partner F x) = x
  /-- Off the rim there is no arc. -/
  partner_eq_self : ∀ F x, ¬ IsRimPoint K points F x → partner F x = x
  /-- An arc that starts strictly between the ends of another ends there too. -/
  not_crossing : ∀ F x z, IsRimPoint K points F x → IsRimPoint K points F z →
    rimPlace F x < rimPlace F z → rimPlace F z < rimPlace F (partner F x) →
      rimPlace F x < rimPlace F (partner F z) ∧
        rimPlace F (partner F z) < rimPlace F (partner F x)

namespace ArcPattern

variable {K : PreAbstractSimplicialComplex V} (P : ArcPattern K)

/-- The **weight** of a pattern: the total number of its points on the edges.

See more: standard textbooks -/
def weight : ℕ :=
  P.points.card

/-- The **number of points** of a pattern on the edge `m`.

See more: standard textbooks
Convention: a set of vertices that is no edge carries no points. -/
def count (m : Finset V) : ℕ :=
  {x ∈ P.points | x.1 = m}.card

/-- A pattern is **normal** when each arc joins two different sides of its triangle.

See more: standard textbooks -/
def IsNormal : Prop :=
  ∀ F x, IsRimPoint K P.points F x → (P.partner F x).1 ≠ x.1

/-- Two points are on one curve of the pattern on the boundary of the tetrahedron `t` when arcs in
the triangles of `t` join them. -/
def OnSameCurve (t : Finset V) : Finset V × ℤ → Finset V × ℤ → Prop :=
  Relation.EqvGen fun a b => ∃ F, F ⊆ t ∧ IsRimPoint K P.points F a ∧ P.partner F a = b

/-- A pattern is **reduced** when, on the boundary of each tetrahedron, every curve that its arcs
form meets every edge at most once.

See more: standard textbooks
Convention: only tetrahedra of the complex are tested, so a complex without any imposes nothing. -/
def IsReduced : Prop :=
  ∀ t ∈ K.faces, t.card = 4 → ∀ x ∈ P.points, ∀ y ∈ P.points, x.1 ⊆ t →
    P.OnSameCurve t x y → x.1 = y.1 → x = y

/-- A mod 2 cycle of arcs: a finite set of arcs, each recorded by both of its ends in its
triangle, with an even number of ends at every point. -/
def IsCycle (A : Finset (Finset V × Finset V × ℤ)) : Prop :=
  (∀ a ∈ A, IsRimPoint K P.points a.1 a.2) ∧ (∀ a ∈ A, (a.1, P.partner a.1 a.2) ∈ A) ∧
    ∀ x, Even {a ∈ A | a.2 = x}.card

/-- A pattern is **acyclic** when every cycle of its arcs is a sum mod 2 of cycles each lying on
the boundary of a single tetrahedron: filling each curve on a tetrahedron by a disc kills the
first homology mod 2 of the arcs.

See more: standard textbooks
Convention: homology is mod 2; in a complex without tetrahedra this says that no nonempty cycle of arcs exists. -/
def IsAcyclic : Prop :=
  ∀ A, P.IsCycle A → ∃ 𝓑 : Finset (Finset (Finset V × Finset V × ℤ)),
    (∀ B ∈ 𝓑, P.IsCycle B ∧ ∃ t ∈ K.faces, t.card = 4 ∧ ∀ a ∈ B, a.1 ⊆ t) ∧
      ∀ a, a ∈ A ↔ Odd {B ∈ 𝓑 | a ∈ B}.card

end ArcPattern

end Export
