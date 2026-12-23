import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# A point moving along the line

The pictures of one point at `0` or at `1` of the line, the surface of the frame in which the
point moves smoothly from the one to the other during the times `[1/3, 2/3]`, and the movie with
that one frame.
-/

open Set

namespace BarNatan

/-- A point on the line at `0` or at `1`. -/
noncomputable def pointAt (a : Bool) : ℝ := if a then 1 else 0

/-- The picture of one point. -/
noncomputable def pointPicture (a : Bool) : Set ℝ := {pointAt a}

/-- The frame in which the point waits, moves from `pointAt a` to `pointAt b` during the times
`[1/3, 2/3]`, and waits. -/
noncomputable def pointFrame {a b : Bool} (_ : a ⟶ b) : Set (ℝ × ℝ) :=
  {q | q.1 = pointAt a + (pointAt b - pointAt a) * Real.smoothTransition (3 * q.2 - 1) ∧
    q.2 ∈ Icc (0 : ℝ) 1}

/-- The movie with the one frame that moves the point from `0` to `1`. -/
def pointMovie : Quiver.Path false true :=
  Quiver.Path.nil.cons (CategoryTheory.homOfLE (Bool.false_le true))

end BarNatan
