/-
The determinant of two plane vectors and their linear independence.
-/
import Canon.Diagram.Plane

/-!
# Plane vectors with nonzero determinant

## Main results

* `Diagram.linearIndependent_of_planeDet_ne_zero`
-/

namespace Diagram

/-- Two plane vectors with nonzero determinant are linearly independent. -/
theorem linearIndependent_of_planeDet_ne_zero {u v : EuclideanSpace ℝ (Fin 2)}
    (h : planeDet u v ≠ 0) : LinearIndependent ℝ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h0 : a * u 0 + b * v 0 = 0 := by
    have := congrFun (congrArg WithLp.ofLp hab) 0
    simpa using this
  have h1 : a * u 1 + b * v 1 = 0 := by
    have := congrFun (congrArg WithLp.ofLp hab) 1
    simpa using this
  simp only [planeDet] at h
  have ha : a * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination v 1 * h0 - v 0 * h1
  have hb : b * (u 0 * v 1 - u 1 * v 0) = 0 := by linear_combination u 0 * h1 - u 1 * h0
  exact ⟨(mul_eq_zero.1 ha).resolve_right h, (mul_eq_zero.1 hb).resolve_right h⟩

end Diagram
