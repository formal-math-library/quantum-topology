import Canon.Knot.Framed

/-!
# Homotopy of framings of a closed curve

Two framings of a parametrised closed curve are homotopic when one is deformed into the other
through framings of that curve.

## Main definitions

* `Export.IsHomotopicThroughFramings`: two fields along a closed curve are homotopic through
  framings of it.
-/

open scoped ContDiff

noncomputable section

namespace Export

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The fields `w` and `w'` along the closed curve `γ` are homotopic through framings of `γ`:
there is a smooth family `G u` of `2π`-periodic fields along the curve, none of whose vectors is
a multiple of the velocity of the curve, with `G 0 = w` and `G 1 = w'`.  So both are framings of
the curve, and the curve itself does not move.

See more: standard textbooks
Convention: a framing is a nowhere tangent periodic field, as in `Knot.FramedLink`; the family is smooth in both parameters and indexed by the real line, the two fields at `0` and `1`. -/
def IsHomotopicThroughFramings (γ w w' : ℝ → F) : Prop :=
  ∃ G : ℝ → ℝ → F, ContDiff ℝ ∞ (fun p : ℝ × ℝ => G p.1 p.2) ∧
    (∀ u, Function.Periodic (G u) (2 * Real.pi)) ∧
    (∀ u t (a : ℝ), G u t ≠ a • deriv γ t) ∧ G 0 = w ∧ G 1 = w'

end Export

end
