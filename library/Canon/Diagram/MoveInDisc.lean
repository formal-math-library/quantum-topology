/-
Reidemeister moves in a named disc.
-/
import Canon.Diagram.PlaneMoves
import Canon.Skein.Diagram.Curve

/-!
# Reidemeister moves in a named disc

Two plane diagrams differ by a Reidemeister move when one of them becomes the other by a change
inside some disc of the plane.  Here the disc is part of the data: the move takes place in a given
closed disc of the plane, of any shape, whose boundary crosses the two diagrams transversally and
outside of which nothing changes.

The moves of `Diagram.PlaneDiagram.IsReidemeisterMove` are described by the content of a round
disc.  The descriptions are repeated here for a subset `Δ` of the plane in the place of the round
disc, with the interior of `Δ` in the place of the open disc; for a round disc of positive radius
they say the same.

## Main definitions

* `Diagram.PlaneDiagram.OppositeOrder`: two pairs of parameters that come in opposite orders.
* `Diagram.PlaneDiagram.IsTransversalToBoundary`: the boundary of a subset of the plane crosses a
  diagram transversally.
* `Diagram.PlaneDiagram.MeetsRegion`, `ChangedInRegion`: the arcs in which a subset of the plane
  meets a diagram; two diagrams that differ only inside the subset.
* `Diagram.PlaneDiagram.AddsKinkIn`, `AddsBigonIn`, `SlidesTriangleIn`: the three types of moves
  inside a subset of the plane.
* `Diagram.PlaneDiagram.IsReidemeisterMoveIn D D' Δ`: the diagram `D'` arises from the diagram `D`
  by a Reidemeister move of type I, II or III in the closed disc `Δ`.
-/

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- The parameters `s` and `t` come in one order and the parameters `s'` and `t'` in the opposite
order: the differences `s - t` and `s' - t'` have opposite signs. -/
def OppositeOrder (s t s' t' : ℝ) : Prop :=
  (s - t) * (s' - t') < 0

/-- The boundary of the subset `Δ` of the plane crosses the diagram `D` transversally: at every
point `(j, u)` of the circles that `D` maps to the boundary of `Δ`, the boundary is near `D j u` a
continuously differentiable curve, and the curve `D j` is not tangent to it.  In detail, there is
a continuously differentiable function `f` on the plane such that, near `D j u`, the points of `Δ`
are the points at which `f ≤ 0`, and the derivative of `f` along the curve `D j` at the parameter
`u` is not zero. -/
def IsTransversalToBoundary (D : PlaneDiagram n) (Δ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ j u, D j u ∈ frontier Δ → ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ 1 f ∧
    (∀ᶠ x in nhds (D j u), x ∈ Δ ↔ f x ≤ 0) ∧ deriv (fun v => f (D j v)) u ≠ 0

/-- The subset `Δ` of the plane meets the diagram `D` in a family of arcs described by two
predicates on the points `(j, u)` of the circles, `C` for the closed arcs and `O` for the open
arcs: a point of the circles is mapped into `Δ` exactly if it satisfies `C`, and into the interior
of `Δ` exactly if it satisfies `O`.  So the arcs are all that `Δ` contains of the diagram, and only
their end points lie on the boundary of `Δ`. -/
def MeetsRegion (D : PlaneDiagram n) (Δ : Set (EuclideanSpace ℝ (Fin 2)))
    (C O : Fin n → ℝ → Prop) : Prop :=
  (∀ j u, D j u ∈ Δ ↔ C j u) ∧ ∀ j u, D j u ∈ interior Δ ↔ O j u

/-- The diagrams `D` and `D'` differ only inside the subset `Δ` of the plane, which meets both of
them in the same arcs, described by the predicates `C` (closed arcs) and `O` (open arcs) as in
`MeetsRegion`: at the points of the circles outside the open arcs the curves and the overcrossings
of `D` and `D'` are the same. -/
def ChangedInRegion (D D' : PlaneDiagram n) (Δ : Set (EuclideanSpace ℝ (Fin 2)))
    (C O : Fin n → ℝ → Prop) : Prop :=
  (∀ j u, ¬ O j u → D' j u = D j u ∧ (D'.IsOver j u ↔ D.IsOver j u)) ∧
    D.MeetsRegion Δ C O ∧ D'.MeetsRegion Δ C O

/-- The diagram `D'` is the diagram `D` with a kink added inside `Δ`: the two diagrams differ only
on the arc `[a, b]` of the `i`-th circle, which is all that `Δ` contains of them, with only its end
points on the boundary of `Δ`; the arc of `D` has no double point, and the arc of `D'` has exactly
one, passed at the parameters `s < t`. -/
def AddsKinkIn (D D' : PlaneDiagram n) (Δ : Set (EuclideanSpace ℝ (Fin 2))) (i : Fin n)
    (a b s t : ℝ) : Prop :=
  ChangedInRegion D D' Δ (OnArc i a b) (InArc i a b) ∧ D.arcSelfMeet i a b = ∅ ∧
    D'.arcSelfMeet i a b = {(s, t)}

/-- The diagram `D'` is the diagram `D` with one strand pushed over another inside `Δ`: the two
diagrams differ only on the arc `[a, b]` of the `i`-th circle and the arc `[a', b']` of the `j`-th
circle, which are all that `Δ` contains of them, with only their end points on the boundary of
`Δ`; no arc has a double point; the two arcs of `D` are disjoint, and the two arcs of `D'` meet in
exactly two points, with pairs of parameters `p` and `q`, the first arc meeting `p` before `q`; at
both points the first arc is the overcrossing. -/
def AddsBigonIn (D D' : PlaneDiagram n) (Δ : Set (EuclideanSpace ℝ (Fin 2))) (i j : Fin n)
    (a b a' b' : ℝ) (p q : ℝ × ℝ) : Prop :=
  ChangedInRegion D D' Δ (fun k u => OnArc i a b k u ∨ OnArc j a' b' k u)
      (fun k u => InArc i a b k u ∨ InArc j a' b' k u) ∧
    D.arcSelfMeet i a b = ∅ ∧ D.arcSelfMeet j a' b' = ∅ ∧ D.arcMeet i a b j a' b' = ∅ ∧
    D'.arcSelfMeet i a b = ∅ ∧ D'.arcSelfMeet j a' b' = ∅ ∧
    D'.arcMeet i a b j a' b' = {p, q} ∧ p.1 < q.1 ∧ D'.IsOver i p.1 ∧ D'.IsOver i q.1

/-- The subset `Δ` of the plane meets the diagram `D` in three layered arcs forming a triangle:
`Δ` contains exactly the arc `[a, b]` of the `i`-th circle (the top arc), the arc `[a', b']` of the
`j`-th circle (the middle arc) and the arc `[a'', b'']` of the `k`-th circle (the bottom arc), with
only their end points on the boundary of `Δ`; no arc has a double point; the top and the middle
arc meet in exactly one point, with pair of parameters `x`, the top and the bottom arc in exactly
one point, with pair of parameters `y`, and the middle and the bottom arc in exactly one point,
with pair of parameters `z`; the top arc is the overcrossing at `x` and at `y`, and the middle arc
at `z`. -/
def IsTriangleIn (D : PlaneDiagram n) (Δ : Set (EuclideanSpace ℝ (Fin 2))) (i j k : Fin n)
    (a b a' b' a'' b'' : ℝ) (x y z : ℝ × ℝ) : Prop :=
  D.MeetsRegion Δ (fun l u => OnArc i a b l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u)
      (fun l u => InArc i a b l u ∨ InArc j a' b' l u ∨ InArc k a'' b'' l u) ∧
    D.arcSelfMeet i a b = ∅ ∧ D.arcSelfMeet j a' b' = ∅ ∧ D.arcSelfMeet k a'' b'' = ∅ ∧
    D.arcMeet i a b j a' b' = {x} ∧ D.arcMeet i a b k a'' b'' = {y} ∧
    D.arcMeet j a' b' k a'' b'' = {z} ∧ D.IsOver i x.1 ∧ D.IsOver i y.1 ∧ D.IsOver j z.1

/-- The diagram `D'` is the diagram `D` with a strand moved across a crossing inside `Δ`: the two
diagrams differ only on three arcs, which in both diagrams are all that `Δ` contains and form a
triangle of a top, a middle and a bottom arc (`IsTriangleIn`, with crossing parameters `x y z` in
`D` and `x' y' z'` in `D'`); and along each of the three arcs the two crossings are met at
different parameters, in one order in `D` and in the opposite order in `D'`. -/
def SlidesTriangleIn (D D' : PlaneDiagram n) (Δ : Set (EuclideanSpace ℝ (Fin 2))) (i j k : Fin n)
    (a b a' b' a'' b'' : ℝ) (x y z x' y' z' : ℝ × ℝ) : Prop :=
  (∀ l u, ¬ InArc i a b l u → ¬ InArc j a' b' l u → ¬ InArc k a'' b'' l u →
      D' l u = D l u ∧ (D'.IsOver l u ↔ D.IsOver l u)) ∧
    D.IsTriangleIn Δ i j k a b a' b' a'' b'' x y z ∧
    D'.IsTriangleIn Δ i j k a b a' b' a'' b'' x' y' z' ∧
    OppositeOrder x.1 y.1 x'.1 y'.1 ∧ OppositeOrder x.2 z.1 x'.2 z'.1 ∧
    OppositeOrder y.2 z.2 y'.2 z'.2

/-- The diagram `D'` arises from the diagram `D` by a Reidemeister move in the closed disc `Δ` of
the plane.  The set `Δ` is a closed disc, the image of the closed unit disc under an embedding
into the plane, and its boundary crosses both diagrams transversally.  The two diagrams meet `Δ`
in the same arcs of the circles, of which only the end points lie on the boundary of `Δ`; at every
point of the circles outside the open arcs they have the same curve, run in the same direction,
and the same overcrossings; and what `Δ` contains of them differs by a move of one of the three
types:

* type I: one arc, which has no double point in one of the two diagrams and exactly one double
  point in the other;
* type II: two arcs without double points, which are disjoint in one of the two diagrams and meet
  in exactly two points in the other, where the same arc passes over at both;
* type III: three arcs without double points, which in both diagrams meet pairwise in exactly one
  point, one arc passing over the other two and a second one over the third, and along each arc
  the two crossings come in opposite orders in the two diagrams.

A move of type I or II may add or remove its crossings.

See more: bar-natan-tangles-cobordisms p.30
See more: bar-natan-tangles-cobordisms p.31
Convention: the named disc is any image of the closed unit disc under a topological embedding into the plane, so it need not be round, and away from the diagrams its boundary need not be smooth; that the boundary crosses a curve transversally at a point is said by a local equation: near the point the disc is the set where a continuously differentiable function is at most zero, and the derivative of this function along the curve is not zero there; the diagrams are parametrized, so every component is directed and has a base point. -/
def IsReidemeisterMoveIn (D D' : PlaneDiagram n) (Δ : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  (CurveDiagram.IsClosedDisc (EuclideanSpace ℝ (Fin 2)) Δ ∧ D.IsTransversalToBoundary Δ ∧
      D'.IsTransversalToBoundary Δ) ∧
    ((∃ i a b s t, AddsKinkIn D D' Δ i a b s t ∨ AddsKinkIn D' D Δ i a b s t) ∨
      (∃ i j a b a' b' p q,
        AddsBigonIn D D' Δ i j a b a' b' p q ∨ AddsBigonIn D' D Δ i j a b a' b' p q) ∨
      ∃ i j k a b a' b' a'' b'' x y z x' y' z',
        SlidesTriangleIn D D' Δ i j k a b a' b' a'' b'' x y z x' y' z')

end PlaneDiagram

end Diagram
