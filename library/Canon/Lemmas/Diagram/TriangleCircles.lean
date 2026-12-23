/-
The circles of a triangle of three arcs that lie in the disc altogether.
-/
import Canon.Diagram.PlaneMoves
import Canon.Lemmas.Diagram.FramedTrade

/-!
# Circles inside the disc of a third Reidemeister move

`Diagram.PlaneDiagram.IsTriangle.eq_bottom_of_forall_mem_closedBall`: of the circles of a
triangle of three arcs, only the one of the bottom arc, if it is not the one of the top arc, may
lie in the closed disc altogether.  The circle of the top arc always has a point outside the
disc (`Diagram.PlaneDiagram.SlidesTriangle.exists_notMem_closedBall`).
-/

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- In a triangle of three arcs, a circle all of whose points are mapped into the closed disc,
other than the circle of the top arc, is the circle of the bottom arc: the middle arc does not
fill its circle. -/
theorem IsTriangle.eq_bottom_of_forall_mem_closedBall {D : PlaneDiagram n}
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i j k : Fin n} {a b a' b' a'' b'' : ℝ}
    {x y z : ℝ × ℝ} (h : D.IsTriangle c r i j k a b a' b' a'' b'' x y z) {m : Fin n}
    (hm : ∀ u, D m u ∈ Metric.closedBall c r) (hmi : m ≠ i) : m = k := by
  by_contra hmk
  have hon : ∀ u, OnArc j a' b' m u := fun u => by
    rcases (h.1.1 m u).1 (hm u) with h1 | h1 | h1
    · exact absurd h1.1 hmi
    · exact h1
    · exact absurd h1.1 hmk
  obtain rfl : m = j := (hon 0).1
  obtain ⟨u, hu, -⟩ := exists_not_onArc_notMem (i := m)
    (lt_add_two_pi_of_arcSelfMeet_eq_empty h.2.2.1) isClosed_empty (Set.notMem_empty a')
  exact hu (hon u)

end PlaneDiagram

end Diagram
