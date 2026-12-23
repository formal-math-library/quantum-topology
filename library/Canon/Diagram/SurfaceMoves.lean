/-
Single Reidemeister moves and the framed first move of diagrams on a surface.
-/
import Canon.Diagram.MarkedMoves
import Canon.Diagram.SurfaceMoves.LinkIsotopy

/-!
# One Reidemeister move on a surface, plain or framed

Two link diagrams on a surface `F` that differ inside one disc by a kink, by a bigon or by a
strand moved across a vertex present the same link in a thickening of `F`.  For framed links with
the blackboard framing the kink is not allowed, and its place is taken by the framed first move,
which adds two kinks of opposite signs at once.

This file states the relation "one move apart" for the marked diagrams of
`Canon.Diagram.Marked`, for both lists of moves.  Diagrams count up to isotopy of the surface, so
an isotopy may come before and after the move, and the relation records the correspondence of
the components that results.  At a vertex the marked corner and the opposite corner make the same
branch the upper one, so the isotopies are those of `ComplementaryLemmas.LinkIsotopicVia`, which may
exchange the two.

## Main definitions

* `Diagram.MarkedDiagram.IsFramedMove1`: two marked diagrams differ by the framed first move.
* `Diagram.MarkedDiagram.IsReidemeisterRelatedVia`: two marked diagrams are one Reidemeister
  move apart, or one framed Reidemeister move apart, up to isotopy.
-/

namespace Diagram

namespace MarkedDiagram

open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n n' : ℕ}

/-- The marked diagram `D'` is the marked diagram `D` with two kinks of opposite signs added, one
after the other, inside the closed disc of the chart `e`: the two diagrams differ only on the arc
`[a, b]` of the `i`-th circle, which is all that the disc contains of them (outside the open arc
the curves and the marks are the same, and a point of the circles is mapped into the disc exactly
if it lies on the closed arc); the arc of `D` has no double point, and the arc of `D'` has
exactly two, the first passed at the parameters `s < t` and the second, after it, at `s' < t'`;
of the two new vertices one has the sign `1` and the other the sign `-1`, the sign of a vertex
being the one that it contributes to the Tait number. -/
def AddsTwoKinks (D D' : MarkedDiagram J F n)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (i : Fin n) (a b s t s' t' : ℝ) :
    Prop :=
  IsDiscChart J e ∧
    (∀ j u, ¬ PlaneDiagram.InArc i a b j u →
      D' j u = D j u ∧ (D'.IsAhead j u ↔ D.IsAhead j u)) ∧
    (∀ j u, D j u ∈ disc e ↔ PlaneDiagram.OnArc i a b j u) ∧
    (∀ j u, D' j u ∈ disc e ↔ PlaneDiagram.OnArc i a b j u) ∧
    D.arcSelfMeet i a b = ∅ ∧
    D'.arcSelfMeet i a b = {(s, t), (t, s), (s', t'), (t', s')} ∧
    s < t ∧ t < s' ∧ s' < t' ∧
    (D'.selfSign i (D' i s) = 1 ∧ D'.selfSign i (D' i s') = -1 ∨
      D'.selfSign i (D' i s) = -1 ∧ D'.selfSign i (D' i s') = 1)

/-- The marked diagrams `D` and `D'` differ by the framed first move: one of them is the other
with two kinks of opposite signs added.  There is a closed disc of the surface which meets both
diagrams in the same single arc, outside of which they agree; in one diagram the arc has no
double point, and in the other it has exactly two, which are the vertices of two kinks following
each other on the arc, one of sign `1` and one of sign `-1`. -/
def IsFramedMove1 (D D' : MarkedDiagram J F n) : Prop :=
  (∃ e i a b s t s' t', AddsTwoKinks D D' e i a b s t s' t') ∨
    ∃ e i a b s t s' t', AddsTwoKinks D' D e i a b s t s' t'

/-- The marked diagrams `D` and `D'` on the surface `F` are **one Reidemeister move apart**
(`framed = false`), or **one framed Reidemeister move apart** (`framed = true`), and `e` is the
correspondence of their components that the move gives.

Diagrams count up to isotopy of `F`: there are marked diagrams `X` and `Y` such that `D` is
isotopic to `X`, `Y` is isotopic to `D'`, and `X` and `Y` differ by one move inside a closed
disc of the surface.  The disc is the preimage of the closed unit disc under a smooth chart;
outside the arcs that it contains, `X` and `Y` have the same curves and the same marked corners;
and what the disc contains of `X` and of `Y` is, in one order or the other, one of these
pictures:

* `Ω₁`, for `framed = false` only: an arc without double point, and an arc with one kink, any
  corner of the new vertex being marked, so that the kinks of both signs occur (`IsMove1`);
* `FΩ₁`, the framed first move, for `framed = true` only: an arc without double point, and an arc
  with two kinks following each other, of signs `1` and `-1` (`IsFramedMove1`);
* `Ω₂`: two disjoint arcs without double points, and two arcs which meet in exactly two points,
  one of them passing over the other at both (`IsMove2`);
* `Ω₃`: three arcs which meet pairwise in one point, one passing over the other two and one
  passing under the other two, before and after a strand was moved across the vertex of the two
  others, every vertex keeping its upper branch (`IsMove3`).

The components are numbered.  A move keeps every component in its place, since the two diagrams
agree outside the disc; so `e` is the composite of the correspondences `e₁` and `e₂` of the two
isotopies.

See more: cdm-vassiliev-book p.21
See more: cdm-vassiliev-book p.33
See more: przytycki-skein-modules-handbook p.29
Convention: diagrams are `Diagram.MarkedDiagram`s: numbered smooth closed curves (the source's: piecewise-linear, unnumbered), a marked corner at each vertex giving the upper branch; the disc is a coordinate disc whose boundary need not meet the diagrams transversally; each kink of `FΩ₁` lies on either side. -/
def IsReidemeisterRelatedVia (framed : Bool) (D : MarkedDiagram J F n) (e : Fin n ≃ Fin n')
    (D' : MarkedDiagram J F n') : Prop :=
  ∃ (X Y : MarkedDiagram J F n) (e₁ : Fin n ≃ Fin n) (e₂ : Fin n ≃ Fin n'),
    ComplementaryLemmas.LinkIsotopicVia D e₁ X ∧ ComplementaryLemmas.LinkIsotopicVia Y e₂ D' ∧
      e₁.trans e₂ = e ∧
      ((if framed then X.IsFramedMove1 Y else X.IsMove1 Y) ∨ X.IsMove2 Y ∨ X.IsMove3 Y)

end MarkedDiagram

end Diagram
