/-
Trivial tangles in a ball, after Habiro, Claspers and finite type invariants of links, section 3.
-/
import Canon.Knot.BallTangle

/-!
# Trivial tangles in a ball

A tangle in a ball all of whose components are arcs is trivial when some diffeomorphism of the
ball moves it into a disc through the centre of the ball.

## Main definitions

* `Knot.BallTangle.IsTrivial T`: the tangle `T` is trivial.
-/

open Set Metric

namespace Knot.BallTangle

variable {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ}

/-- The map `h` flattens the tangle `T` in the closed ball `B`: it restricts to a diffeomorphism
of `B` onto itself and moves every point of `T` into the equatorial disc of `B`, the set of the
points of `B` whose third coordinate is that of the centre. -/
def IsFlattenedBy (T : BallTangle c r)
    (h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsBallDiffeomorphism c r h ∧ ∀ p ∈ T.carrier, h p 2 = c 2

/-- The tangle `T` in the closed ball `B` is trivial: it has no closed components, and some
diffeomorphism of `B` onto itself moves every point of `T` into the equatorial disc of `B`, the
set of the points of `B` whose third coordinate is that of the centre.

See more: habiro-claspers p.27
See more: habiro-claspers p.27
Convention: a 3-ball is a round ball `B` of `ℝ³`, to which every smooth 3-ball is diffeomorphic; the cylinder over `D²` with smoothed corners is `B` again, and its level disc `D² × {0}` the equatorial disc of `B`; a tangle with closed components is not trivial; the diffeomorphism need not fix the sphere.
-/
def IsTrivial (T : BallTangle c r) : Prop :=
  T.circles = 0 ∧ ∃ h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), T.IsFlattenedBy h

end Knot.BallTangle
