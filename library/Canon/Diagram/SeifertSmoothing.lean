/-
The oriented smoothing of all crossings of a plane diagram.
-/
import Canon.Diagram.PlaneMoves

/-!
# Seifert circles in the plane

Smoothing every crossing of an oriented plane diagram compatibly with the directions gives
pairwise disjoint oriented simple closed curves, the Seifert circles.  As curves they are
determined up to a change inside small discs around the crossings, so they are described by a
relation.

## Main definitions

* `Diagram.PlaneDiagram.IsSeifertSmoothing D r S`: the crossingless diagram `S` is obtained from
  `D` by smoothing each crossing `p` inside the closed disc of radius `r p` about it.
-/

namespace Diagram

namespace PlaneDiagram

/-- The closed disc with centre `c` and radius `r` meets the diagram `D` in exactly two disjoint
arcs of its circles, the arc `[a, b]` of the `i`-th and the arc `[a', b']` of the `j`-th circle,
with only their end points on the boundary circle. -/
def MeetsInTwoArcs {k : ℕ} (D : PlaneDiagram k) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (i j : Fin k) (a b a' b' : ℝ) : Prop :=
  a < b ∧ b < a + 2 * Real.pi ∧ a' < b' ∧ b' < a' + 2 * Real.pi ∧
    (∀ l u, OnArc i a b l u → ¬ OnArc j a' b' l u) ∧
    D.MeetsDisc c r (fun l u => OnArc i a b l u ∨ OnArc j a' b' l u)
      (fun l u => InArc i a b l u ∨ InArc j a' b' l u)

/-- The diagram `S` is a Seifert smoothing of the oriented diagram `D` inside the discs of radius
`r p` about its crossings `p`, and its curves are then the Seifert circles of `D`.

* `S` has no crossing: its curves are disjoint simple closed curves.
* The closed discs are pairwise disjoint, and the disc about `p` meets `D` in two arcs, one
  through each branch at `p`; hence `p` is its only crossing in the disc.
* The same disc meets `S` in two arcs, which are disjoint as `S` has no crossing.
* Outside the open discs `S` and `D` consist of the same points, run in the same direction.

As the directions agree on the boundary circles, each of the two arcs of `S` runs from a point
where `D` enters the disc to a point where it leaves it; being disjoint, they turn from either
branch of the crossing to the other one, which is the smoothing compatible with the orientations.

See more: birman-brendle-braids-survey p.14
See more: birman-brendle-braids-survey p.17
Convention: a smoothing is performed inside round discs about the crossings, of radii given by the function `r`, whose values away from the crossings play no role; the circles carry parametrizations and a numbering, which are immaterial. -/
def IsSeifertSmoothing {k m : ℕ} (D : PlaneDiagram k) (r : EuclideanSpace ℝ (Fin 2) → ℝ)
    (S : PlaneDiagram m) : Prop :=
  S.crossings = ∅ ∧
    (∀ p ∈ D.crossings, 0 < r p) ∧
    D.crossings.Pairwise
      (fun p q => Disjoint (Metric.closedBall p (r p)) (Metric.closedBall q (r q))) ∧
    (∀ p ∈ D.crossings, ∃ i j a b a' b', D.MeetsInTwoArcs p (r p) i j a b a' b' ∧
      (∃ s ∈ Set.Ioo a b, D i s = p) ∧ ∃ t ∈ Set.Ioo a' b', D j t = p) ∧
    (∀ p ∈ D.crossings, ∃ i j a b a' b', S.MeetsInTwoArcs p (r p) i j a b a' b') ∧
    (∀ i t, (∀ p ∈ D.crossings, S i t ∉ Metric.ball p (r p)) →
      ∃ j u, ∃ c : ℝ, 0 < c ∧ D j u = S i t ∧ deriv (D j) u = c • deriv (S i) t) ∧
    ∀ j u, (∀ p ∈ D.crossings, D j u ∉ Metric.ball p (r p)) → ∃ i t, S i t = D j u

end PlaneDiagram

end Diagram
