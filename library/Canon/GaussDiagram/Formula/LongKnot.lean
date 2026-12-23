import Canon.Diagram.Projection

/-!
# Long knots

A long knot is a smooth embedding of the real line into `ℝ³` that coincides with a fixed straight
line outside a compact set. This file defines long knots, their isotopy, and regular projections
of long knots, that is, generic diagrams.

The fixed line is the first coordinate axis `t ↦ (t, 0, 0)`, diagrams are seen from above along
the third axis (`Diagram.vertProj`), and the higher of two points over a point of the plane is
the one with the larger third coordinate.

## Main definitions

* `Knot.LongKnot`: long knots.
* `Knot.LongKnot.Isotopic`: isotopy of long knots, fixed outside a compact set.
* `Knot.LongKnot.IsRegular`: the vertical projection of a long knot is a generic diagram.
-/

open scoped ContDiff

namespace Knot

/-- The fixed straight line of long knots, parametrised by its first coordinate. -/
def LongKnot.line (t : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[t, 0, 0]

/-- A long knot: a smooth embedding of the real line into `ℝ³` that agrees with the straight line
`t ↦ (t, 0, 0)` outside a compact set of parameters. An injective immersion which agrees with
this line near both ends is proper, so it is an embedding. Long knots are oriented by the
increasing parameter.

See more: standard textbooks
Convention: the fixed line is the first coordinate axis with its parametrisation `t ↦ (t, 0, 0)`; agreement outside a compact set is agreement, as parametrised curves, for all `|t| ≥ R`. -/
structure LongKnot where
  /-- The parametrised curve. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The curve is smooth. -/
  contDiff' : ContDiff ℝ ∞ toFun
  /-- The velocity of the curve vanishes nowhere. -/
  deriv_ne_zero' : ∀ t, deriv toFun t ≠ 0
  /-- The curve has no self-intersection. -/
  injective' : Function.Injective toFun
  /-- Outside a bounded interval of parameters the curve is the fixed line. -/
  eq_line' : ∃ R : ℝ, ∀ t, R ≤ |t| → toFun t = LongKnot.line t

namespace LongKnot

instance : CoeFun LongKnot (fun _ => ℝ → EuclideanSpace ℝ (Fin 3)) := ⟨toFun⟩

/-- Two long knots with the same curve are equal. -/
@[ext] theorem ext {K K' : LongKnot} (h : ∀ t, K t = K' t) : K = K' := by
  cases K; cases K'
  congr
  funext t
  exact h t

/-- The vertical projection of a long knot: the plane curve seen from above. -/
def proj (K : LongKnot) (t : ℝ) : EuclideanSpace ℝ (Fin 2) := Diagram.vertProj (K t)

/-- The long knots `K` and `K'` are isotopic: a family `F u` of long knots, depending smoothly on
`u ∈ ℝ` jointly with the parameter of the line, joins `K = F 0` to `K' = F 1` and is constant,
equal to the fixed line, outside one compact set of parameters.

See more: standard textbooks
Convention: isotopy through long knots with a common compact support, indexed by `u ∈ ℝ` with the two knots at `0` and `1`; by isotopy extension this is ambient isotopy of `ℝ³` fixed outside a compact set. -/
def Isotopic (K K' : LongKnot) : Prop :=
  ∃ F : ℝ → LongKnot, ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) ∧
    (∃ R : ℝ, ∀ u t, R ≤ |t| → F u t = line t) ∧ F 0 = K ∧ F 1 = K'

/-- The vertical projection of the long knot `K` is regular, so that `K`, seen from above, is a
generic diagram of a long knot: the projected curve is immersed, two different parameters over
the same point of the plane are crossed with linearly independent velocities, and no three
different parameters lie over one point. The two points of `K` over a crossing have different
heights, as `K` is injective, and the higher one is the overcrossing.

See more: cdm-vassiliev-book p.21
Convention: a diagram of a long knot is recorded by a long knot with this projection, so a generic diagram of `K` is a long knot isotopic to `K` whose projection is regular; the plane of the first two coordinates has its standard orientation. -/
def IsRegular (K : LongKnot) : Prop :=
  (∀ t, deriv K.proj t ≠ 0) ∧
    (∀ s t, s ≠ t → K.proj s = K.proj t →
      LinearIndependent ℝ ![deriv K.proj s, deriv K.proj t]) ∧
    ∀ s t u, K.proj s = K.proj t → K.proj t = K.proj u → s = t ∨ t = u ∨ s = u

end LongKnot

end Knot
