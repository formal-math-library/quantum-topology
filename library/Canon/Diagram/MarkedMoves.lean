/-
Isotopy and Reidemeister moves of marked diagrams on a surface.
-/
import Canon.Diagram.MarkedSymmetry
import Canon.Diagram.PlaneMoves
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Moves on marked diagrams

Two marked diagrams on a surface `F` stand for the same framed link exactly when they are related
by isotopies of `F` and by three kinds of local moves, the Reidemeister moves read through the
marked corners, and have the same Tait numbers.  This file defines the isotopy relation, the
three moves and the equivalence relation that they generate.

The diagrams of the source are graphs on `F`; here their components are parametrised and
numbered.  An isotopy of `F` may carry the `i`-th component of one diagram onto any component of
the other, so the isotopy relation and the generated equivalence record this correspondence of
components as a bijection of the index sets.  Two diagrams are related in the sense of the source
when they are related for some bijection.

A move changes a diagram only inside a closed disc of the surface.  The disc is the preimage of
the closed unit disc under a smooth chart of `F`, and the moves are described, as for plane
diagrams, by what the disc contains before and after:

* `R̄₁`: the disc meets the diagram in one arc without double points; afterwards the arc has
  exactly one double point (a kink), with any of its corners marked;
* `R̄₂`: the disc meets the diagram in two disjoint arcs; afterwards the two arcs meet in exactly
  two points and, read through the marked corners, one of them passes over the other at both;
* `R̄₃`: the disc meets the diagram in three arcs which meet pairwise in one point, the first
  above the other two and the second above the third; afterwards the same holds, and along each
  arc the two vertices come in the opposite order.

Which branch passes over at a vertex is read in the chart: turning counterclockwise from the
upper branch one sweeps the marked corner.  A chart of the other handedness exchanges upper and
lower at all vertices of the disc at once, which does not affect the three moves.

## Main definitions

* `Diagram.MarkedDiagram.IsotopicVia`: an isotopy of the surface carries one marked diagram onto
  another, matching their components by a given bijection.
* `Diagram.MarkedDiagram.IsMove1`, `IsMove2`, `IsMove3`: two marked diagrams differ by a move
  `R̄₁`, `R̄₂`, `R̄₃` (for the first two: in either direction).
* `Diagram.MarkedDiagram.MoveEquivalentVia`: a finite sequence of isotopies and moves transforms
  one marked diagram into another, matching their components by a given bijection.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n n' : ℕ}

/-- An isotopy of the surface `F` carries the marked diagram `D` onto the marked diagram `D'`,
the `i`-th component of `D` onto the `e i`-th component of `D'`: there are a smooth family of
diffeomorphisms `ψ t` of `F` with `ψ 0` the identity, a choice `ε` of components whose direction
is reversed, and for each component a direction preserving change of parameter `φ i` of the
circle, such that `ψ 1 (D i (φ i t))` is the point of the `e i`-th component of `D'` at the
parameter `t`, or at `-t` if `ε i` is true, for all `i` and `t`, and such that the marked corners
of `D'` are the images of the marked corners of `D`.

Two marked diagrams are isotopic as graphs on `F` when this holds for some bijection `e`, which
is then the correspondence of their components given by the isotopy.

See more: przytycki-fundamentals-kbsm p.9
See more: przytycki-skein-modules-handbook p.27
Convention: the source's diagrams are graphs, without parametrisation or numbering of the components, so the isotopy may be followed by a change of parameter of each circle, in either direction, and the bijection `e` records which component is carried onto which. -/
def IsotopicVia (D : MarkedDiagram J F n) (e : Fin n ≃ Fin n') (D' : MarkedDiagram J F n') :
    Prop :=
  ∃ (ε : Fin n → Bool) (φ : Fin n → ℝ → ℝ), (∀ i, IsCircleReparam (φ i)) ∧
    Knot.SmoothAmbientIsotopic J (fun x : Fin n × ℝ => D x.1 (φ x.1 x.2))
      (fun x : Fin n × ℝ => (D'.reindex e).reorient ε x.1 x.2) ∧
    ∀ i t, ((D'.reindex e).reorient ε).IsAhead i t ↔ D.IsAhead i (φ i t)

/-- The map `e` is a smooth chart of the surface `F` onto an open subset of the plane which
contains the closed unit disc: `e` and its inverse are smooth on the source and on the target
of `e`.  The preimage of the closed unit disc is then a closed disc embedded in `F`. -/
def IsDiscChart (J : ModelWithCorners ℝ E H)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ e.symm e.target ∧
    Metric.closedBall 0 1 ⊆ e.target

/-- The closed disc of the chart `e`: the points of the surface which `e` maps into the closed
unit disc of the plane. -/
def disc (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) : Set F :=
  e.symm '' Metric.closedBall 0 1

/-- The direction, read in the chart `e`, of the half-branch at the parameter `s` of the `i`-th
curve which bounds the marked corner: the velocity of the curve in the chart if the half-branch
ahead bounds the marked corner, and the opposite of the velocity otherwise. -/
noncomputable def markedDir (D : MarkedDiagram J F n)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (i : Fin n) (s : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  D.aheadSign i s • deriv (fun u => e (D i u)) s

/-- Read in the chart `e`, the branch through the parameter `s` of the `i`-th curve passes over
the branch through the parameter `t` of the `j`-th curve at their common vertex: the half-branch
of the second which bounds the marked corner points to the left of the half-branch of the first
which bounds it, so that turning counterclockwise from the first branch one sweeps the marked
corner. -/
def OverIn (D : MarkedDiagram J F n) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (i : Fin n) (s : ℝ) (j : Fin n) (t : ℝ) : Prop :=
  0 < planeDet (D.markedDir e i s) (D.markedDir e j t)

/-- The double points of the arc `[a, b]` of the `i`-th curve of `D`, as ordered pairs of
different parameters of the arc with the same image; a double point passed at the parameters `s`
and `t` gives the two pairs `(s, t)` and `(t, s)`. -/
def arcSelfMeet (D : MarkedDiagram J F n) (i : Fin n) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc a b ∧ p.1 ≠ p.2 ∧ D i p.1 = D i p.2}

/-- The points where the arc `[a, b]` of the `i`-th curve of `D` meets the arc `[a', b']` of the
`j`-th curve, as pairs of a parameter of the first arc and a parameter of the second with the same
image. -/
def arcMeet (D : MarkedDiagram J F n) (i : Fin n) (a b : ℝ) (j : Fin n) (a' b' : ℝ) :
    Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Icc a' b' ∧ D i p.1 = D j p.2}

/-- The marked diagram `D'` is the marked diagram `D` with a kink added inside the closed disc of
the chart `e`: the two diagrams differ only on the arc `[a, b]` of the `i`-th circle, which is all
that the disc contains of them (outside the open arc the curves and the marks are the same, and a
point of the circles is mapped into the disc exactly if it lies on the closed arc); the arc of `D`
has no double point, and the arc of `D'` has exactly one, passed at the parameters `s` and `t`. -/
def AddsKink (D D' : MarkedDiagram J F n) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (i : Fin n) (a b s t : ℝ) : Prop :=
  IsDiscChart J e ∧
    (∀ j u, ¬ PlaneDiagram.InArc i a b j u →
      D' j u = D j u ∧ (D'.IsAhead j u ↔ D.IsAhead j u)) ∧
    (∀ j u, D j u ∈ disc e ↔ PlaneDiagram.OnArc i a b j u) ∧
    (∀ j u, D' j u ∈ disc e ↔ PlaneDiagram.OnArc i a b j u) ∧
    D.arcSelfMeet i a b = ∅ ∧ D'.arcSelfMeet i a b = {(s, t), (t, s)}

/-- The marked diagrams `D` and `D'` differ by a move `R̄₁`: one of them is the other with a kink
added.  There is a closed disc of the surface which meets both diagrams in the same single arc,
outside of which they agree; in one diagram the arc has no double point and in the other it has
exactly one.  Any corner of the new vertex may be marked, and the loop may lie on either side, so
all forms of the kink are allowed.

See more: przytycki-fundamentals-kbsm p.11
See more: przytycki-skein-modules-handbook p.29
Convention: the move is described by the content of a coordinate disc rather than by a drawing, in either direction; the diagrams are parametrised, so the strand keeps its direction. -/
def IsMove1 (D D' : MarkedDiagram J F n) : Prop :=
  (∃ e i a b s t, AddsKink D D' e i a b s t) ∨ ∃ e i a b s t, AddsKink D' D e i a b s t

/-- The marked diagram `D'` is the marked diagram `D` with one strand pushed over another inside
the closed disc of the chart `e`: the two diagrams differ only on the arc `[a, b]` of the `i`-th
circle and the arc `[a', b']` of the `j`-th circle, which are all that the disc contains of them;
no arc has a double point; the two arcs of `D` are disjoint, and the two arcs of `D'` meet in
exactly two points, with pairs of parameters `p` and `q`; at both points the marked corners make
the first arc pass over the second, read in the chart. -/
def AddsBigon (D D' : MarkedDiagram J F n)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (i j : Fin n) (a b a' b' : ℝ)
    (p q : ℝ × ℝ) : Prop :=
  IsDiscChart J e ∧
    (∀ k u, ¬ PlaneDiagram.InArc i a b k u → ¬ PlaneDiagram.InArc j a' b' k u →
      D' k u = D k u ∧ (D'.IsAhead k u ↔ D.IsAhead k u)) ∧
    (∀ k u, D k u ∈ disc e ↔ PlaneDiagram.OnArc i a b k u ∨ PlaneDiagram.OnArc j a' b' k u) ∧
    (∀ k u, D' k u ∈ disc e ↔ PlaneDiagram.OnArc i a b k u ∨ PlaneDiagram.OnArc j a' b' k u) ∧
    D.arcSelfMeet i a b = ∅ ∧ D.arcSelfMeet j a' b' = ∅ ∧ D.arcMeet i a b j a' b' = ∅ ∧
    D'.arcSelfMeet i a b = ∅ ∧ D'.arcSelfMeet j a' b' = ∅ ∧
    D'.arcMeet i a b j a' b' = {p, q} ∧ p ≠ q ∧
    D'.OverIn e i p.1 j p.2 ∧ D'.OverIn e i q.1 j q.2

/-- The marked diagrams `D` and `D'` differ by a move `R̄₂`: one of them is the other with one
strand pushed over another.  There is a closed disc of the surface which meets both diagrams in
the same two arcs, outside of which they agree; in one diagram the two arcs are disjoint, and in
the other they meet in exactly two points, where the marked corners make the same arc the upper
one at both.

See more: przytycki-fundamentals-kbsm p.12
See more: przytycki-skein-modules-handbook p.29
Convention: the move is described by the content of a coordinate disc rather than by a drawing, in either direction; upper and lower branches are read from the marked corners in the chart of the disc, the marked corner being swept when turning counterclockwise from the upper branch. -/
def IsMove2 (D D' : MarkedDiagram J F n) : Prop :=
  (∃ e i j a b a' b' p q, AddsBigon D D' e i j a b a' b' p q) ∨
    ∃ e i j a b a' b' p q, AddsBigon D' D e i j a b a' b' p q

/-- The closed disc of the chart `e` meets the marked diagram `D` in three layered arcs forming a
triangle: the disc contains exactly the arc `[a, b]` of the `i`-th circle (the top arc), the arc
`[a', b']` of the `j`-th circle (the middle arc) and the arc `[a'', b'']` of the `k`-th circle
(the bottom arc); no arc has a double point; the top and the middle arc meet in exactly one
point, with pair of parameters `x`, the top and the bottom arc in exactly one point, with pair of
parameters `y`, and the middle and the bottom arc in exactly one point, with pair of parameters
`z`; read in the chart, the marked corners make the top arc pass over at `x` and at `y`, and the
middle arc at `z`. -/
def IsTriangle (D : MarkedDiagram J F n) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (i j k : Fin n) (a b a' b' a'' b'' : ℝ) (x y z : ℝ × ℝ) : Prop :=
  (∀ l u, D l u ∈ disc e ↔ PlaneDiagram.OnArc i a b l u ∨ PlaneDiagram.OnArc j a' b' l u ∨
      PlaneDiagram.OnArc k a'' b'' l u) ∧
    D.arcSelfMeet i a b = ∅ ∧ D.arcSelfMeet j a' b' = ∅ ∧ D.arcSelfMeet k a'' b'' = ∅ ∧
    D.arcMeet i a b j a' b' = {x} ∧ D.arcMeet i a b k a'' b'' = {y} ∧
    D.arcMeet j a' b' k a'' b'' = {z} ∧
    D.OverIn e i x.1 j x.2 ∧ D.OverIn e i y.1 k y.2 ∧ D.OverIn e j z.1 k z.2

/-- The parameters `u`, `v` come in one order and the parameters `u'`, `v'` in the opposite
order: `u` before `v` and `v'` before `u'`, or `v` before `u` and `u'` before `v'`. -/
def OppositeOrder (u v u' v' : ℝ) : Prop :=
  u < v ∧ v' < u' ∨ v < u ∧ u' < v'

/-- The marked diagrams `D` and `D'` differ by a move `R̄₃`: a strand is moved across the vertex
of two other strands.  There is a closed disc of the surface which meets both diagrams in the
same three arcs, outside of which they agree (outside the open arcs the curves and the marks are
the same); in both diagrams the three arcs form a triangle of a top, a middle and a bottom arc,
the marked corners making the top arc pass over the other two and the middle arc over the bottom
one; and along each of the three arcs the two vertices are met in one order in `D` and in the
opposite order in `D'`.

See more: przytycki-fundamentals-kbsm p.12
See more: przytycki-skein-modules-handbook p.29
Convention: the move is described by the content of a coordinate disc rather than by a drawing; upper and lower branches are read from the marked corners in the chart of the disc, the marked corner being swept when turning counterclockwise from the upper branch. -/
def IsMove3 (D D' : MarkedDiagram J F n) : Prop :=
  ∃ e i j k a b a' b' a'' b'' x y z x' y' z', IsDiscChart J e ∧
    (∀ l u, ¬ PlaneDiagram.InArc i a b l u → ¬ PlaneDiagram.InArc j a' b' l u →
      ¬ PlaneDiagram.InArc k a'' b'' l u →
      D' l u = D l u ∧ (D'.IsAhead l u ↔ D.IsAhead l u)) ∧
    D.IsTriangle e i j k a b a' b' a'' b'' x y z ∧
    D'.IsTriangle e i j k a b a' b' a'' b'' x' y' z' ∧
    OppositeOrder x.1 y.1 x'.1 y'.1 ∧ OppositeOrder x.2 z.1 x'.2 z'.1 ∧
    OppositeOrder y.2 z.2 y'.2 z'.2

/-- The marked diagram `D` is transformed into the marked diagram `D'` by a finite sequence of
isotopies of the surface and moves `R̄₁`, `R̄₂`, `R̄₃`, each move in either direction, and `e` is
the correspondence of the components of `D` with the components of `D'` induced by the sequence.
The empty sequence leaves `D` as it is and induces the identity.  An isotopy at the end of a
sequence carries each component of the diagram reached so far onto a component of the next
diagram, and the correspondence is composed with that of the isotopy.  A move changes the diagram
only inside a disc and keeps every component in its place, so it does not change the
correspondence.

Two marked diagrams are related by isotopies and moves in the sense of the source when this
holds for some bijection `e`.

See more: przytycki-fundamentals-kbsm p.12
See more: przytycki-skein-modules-handbook p.30
Convention: the source's diagrams have no numbering of components; here they are numbered and `e` is the correspondence induced by the sequence, the composite of those of its isotopies; `IsMove1`, `IsMove2`, `IsMove3` are symmetric relations, so a step is a move or its inverse. -/
inductive MoveEquivalentVia (D : MarkedDiagram J F n) :
    ∀ {n' : ℕ}, Fin n ≃ Fin n' → MarkedDiagram J F n' → Prop
  /-- The empty sequence: `D` is transformed into itself, each component staying in place. -/
  | refl : MoveEquivalentVia D (Equiv.refl (Fin n)) D
  /-- A sequence followed by an isotopy of the surface. -/
  | isotopy {n' n'' : ℕ} {e : Fin n ≃ Fin n'} {e' : Fin n' ≃ Fin n''} {X : MarkedDiagram J F n'}
      {Y : MarkedDiagram J F n''} :
      MoveEquivalentVia D e X → X.IsotopicVia e' Y → MoveEquivalentVia D (e.trans e') Y
  /-- A sequence followed by a move `R̄₁`. -/
  | move1 {n' : ℕ} {e : Fin n ≃ Fin n'} {X Y : MarkedDiagram J F n'} :
      MoveEquivalentVia D e X → X.IsMove1 Y → MoveEquivalentVia D e Y
  /-- A sequence followed by a move `R̄₂`. -/
  | move2 {n' : ℕ} {e : Fin n ≃ Fin n'} {X Y : MarkedDiagram J F n'} :
      MoveEquivalentVia D e X → X.IsMove2 Y → MoveEquivalentVia D e Y
  /-- A sequence followed by a move `R̄₃`. -/
  | move3 {n' : ℕ} {e : Fin n ≃ Fin n'} {X Y : MarkedDiagram J F n'} :
      MoveEquivalentVia D e X → X.IsMove3 Y → MoveEquivalentVia D e Y

end MarkedDiagram

end Diagram
