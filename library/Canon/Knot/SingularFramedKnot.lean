/-
Singular framed knots: closed curves in three-space with transversal double points, carrying a
normal vector field with simple zeros.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Singular framed knots

In the theory of finite type invariants of framed knots, a framed knot is allowed to degenerate
in two ways: the knot may cross itself, and the framing may vanish.  A singular framed knot is a
closed curve in `ℝ³` with finitely many transversal self-crossings, together with a normal vector
field that has finitely many zeros, all of them simple and none of them at a self-crossing.

## Main definitions

* `Knot.SingularFramedKnot`: singular framed knots in `ℝ³`, given by a parametrisation of period
  `2π` and a normal vector field along it.
-/

open scoped ContDiff InnerProductSpace

namespace Knot

/-- A singular framed knot: a closed curve immersed in `ℝ³` whose self-intersections are finitely
many transversal double points, together with a singular framing, that is, a smooth vector field
along the curve, perpendicular to it, with finitely many zeros, each of them simple and none of
them at a double point.

The curve is the smooth map `toFun` of period `2π` whose derivative vanishes nowhere.  When two
parameters that are different modulo `2π` are sent to the same point, the derivatives of the curve
at the two parameters are linearly independent and no third parameter, modulo `2π`, is sent to
that point; only finitely many points of `ℝ³` are reached at two such parameters.  The field is
the smooth map `framing` of period `2π`: the vector `framing t` is attached at the point of
parameter `t` and is perpendicular to the derivative of the curve at `t`.  It vanishes at finitely
many parameters of the period `[0, 2π)`; where it vanishes its derivative does not, which is what
is meant by a simple zero; and a parameter at which it vanishes is the only one, modulo `2π`, that
is sent to its point of the curve.

See more: cdm-vassiliev-book p.82
See more: cdm-vassiliev-book p.82
Convention: the closed curve is given by a parametrisation of period `2π`, as for `Knot.Link`, and the field by its vectors at the parameters; a curve without double points and a field without zeros are allowed. -/
structure SingularFramedKnot where
  /-- The curve, as a map of period `2π`. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The vector of the field at the point of parameter `t`. -/
  framing : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The curve is smooth. -/
  contDiff_toFun : ContDiff ℝ ∞ toFun
  /-- The curve is closed: it has period `2π`. -/
  periodic_toFun : Function.Periodic toFun (2 * Real.pi)
  /-- The curve is immersed: its derivative vanishes nowhere. -/
  deriv_ne_zero : ∀ t, deriv toFun t ≠ 0
  /-- The self-intersections are transversal double points. -/
  transversal : ∀ s t, toFun s = toFun t → (¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
    LinearIndependent ℝ ![deriv toFun s, deriv toFun t] ∧
      ∀ r, toFun r = toFun s →
        (∃ k : ℤ, r - s = k * (2 * Real.pi)) ∨ ∃ k : ℤ, r - t = k * (2 * Real.pi)
  /-- There are finitely many double points. -/
  finite_doublePoints :
    {p | ∃ s t, toFun s = p ∧ toFun t = p ∧ ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)}.Finite
  /-- The field is smooth. -/
  contDiff_framing : ContDiff ℝ ∞ framing
  /-- The field has period `2π`. -/
  periodic_framing : Function.Periodic framing (2 * Real.pi)
  /-- The field is perpendicular to the curve. -/
  inner_framing_deriv : ∀ t, ⟪framing t, deriv toFun t⟫_ℝ = 0
  /-- The field has finitely many zeros. -/
  finite_zeros : {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ framing t = 0}.Finite
  /-- The zeros of the field are simple. -/
  deriv_framing_ne_zero : ∀ t, framing t = 0 → deriv framing t ≠ 0
  /-- No zero of the field is at a double point of the curve. -/
  eq_of_framing_eq_zero : ∀ s t, framing s = 0 → toFun t = toFun s →
    ∃ k : ℤ, t - s = k * (2 * Real.pi)

end Knot
