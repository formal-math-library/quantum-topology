/-
Winding numbers of the curves of a plane diagram and the winding colour of a drawn oriented code.
-/
import Canon.ClarkMorrisonWalker.StepSurface
import Canon.Knot.Movie
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.Basic

/-!
# Winding colours

An oriented diagram in the plane colours each of its strands by the parity of the number of times
that the whole diagram winds about the points just to the left of the strand.

## Main definitions

* `Export.IsWindingNumber D i q k`: the component `i` of the plane diagram `D` winds `k` times
  about the point `q`.
* `Export.IsWindingColour F k`: `k` is the winding colour of the code drawn by the frame `F`.
-/

open Filter Topology

namespace Export

/-- The component `i` of the plane diagram `D` misses the point `q` and winds `k` times about it:
the direction from `q` to the curve has a continuous angle, which grows by `2 π k` over a
period.

See more: standard textbooks
Convention: a turn counterclockwise counts `1`, and a point on the curve has no winding number. -/
def IsWindingNumber {n : ℕ} (D : Diagram.PlaneDiagram n) (i : Fin n)
    (q : EuclideanSpace ℝ (Fin 2)) (k : ℤ) : Prop :=
  (∀ t, D i t ≠ q) ∧ ∃ θ : ℝ → ℝ, Continuous θ ∧
    (∀ t, D i t - q = ‖D i t - q‖ • !₂[Real.cos (θ t), Real.sin (θ t)]) ∧
    θ (2 * Real.pi) = θ 0 + 2 * Real.pi * k

/-- The point at the distance `h` times the speed to the left of the component `i` at the
parameter `t`. -/
noncomputable def leftPoint {n : ℕ} (D : Diagram.PlaneDiagram n) (i : Fin n) (t h : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  D i t + h • !₂[-(deriv (D i) t 1), deriv (D i) t 0]

/-- At the parameter `t` of the component `i` the components of the diagram wind, taken together,
an odd number of times about the points just to the left if `b` is true, and an even number if
not. -/
def IsLeftParity {n : ℕ} (D : Diagram.PlaneDiagram n) (i : Fin n) (t : ℝ) (b : Bool) : Prop :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ w : Fin n → ℤ,
    (∀ j, IsWindingNumber D j (leftPoint D i t h) (w j)) ∧ (b = true ↔ Odd (∑ j, w j))

/-- `k` is the **winding colour** of the oriented link diagram that the frame `F` draws: a dart is
coloured `true` when the diagram winds an odd number of times about the points just to the left of
the oriented strand a short way along the dart, and a free loop when it does so just to the left of
its circle, anywhere on it.

See more: rasmussen-slice-genus p.5
See more: clark-morrison-walker-functoriality p.61
Convention: a strand is directed as the link of the frame, which on darts is the direction that the code records; for a free loop the code records none in the plane. With left in the standard orientation of the plane, on a circle of the oriented resolution the colour adds one for the counterclockwise direction to the nesting depth, mod 2. -/
def IsWindingColour {X : Σ P : Diagram.PD, P.Orientation} (F : Knot.Frame X)
    (k : ClarkMorrisonWalker.CodePoint X → Bool) : Prop :=
  (∀ d, ∀ᶠ a in 𝓝[>] (0 : ℝ), IsLeftParity F.diagram (F.comp d)
      (if X.2.out d then F.par d + a else F.par d - a) (k (Sum.inl d))) ∧
    ∀ l t, IsLeftParity F.diagram (F.loop l) t (k (Sum.inr l))

end Export
