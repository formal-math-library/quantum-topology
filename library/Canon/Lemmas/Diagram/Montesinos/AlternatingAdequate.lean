/-
Reduced alternating diagrams are A-adequate.
-/
import Canon.Lemmas.Diagram.Adequate
import Canon.Lemmas.Diagram.AlternatingFaces

/-!
# Reduced alternating diagrams are `A`-adequate

At a crossing that is not nugatory of an alternating diagram, switching the all-`A` state loses a
circle, so the two arcs there lie on different circles.
-/

namespace Diagram.PD

open LinkPoly

variable {D : PD}

/-- A reduced alternating diagram is `A`-adequate. -/
theorem IsAlternating.isAAdequate (ha : D.IsAlternating) (hr : D.IsReduced) : D.IsAAdequate := by
  refine D.isAAdequate_iff_dartCircle_ne.2 fun c h => ?_
  have h1 := ha.numCircles_singleton_lt (hr c)
  have hs : stateOf D {c} = Function.update (fun _ => false) c true := by
    funext x
    by_cases hx : x = c
    · subst hx; simp [stateOf]
    · simp [stateOf, hx]
  rw [stateOf_empty, hs] at h1
  rcases D.numCircles_update_not (fun _ => false) c with ⟨h2, -⟩ | ⟨-, h2⟩
  · exact h2 h
  · simp only [Bool.not_false] at h2
    omega

end Diagram.PD
