/-
Meridians in a punctured disc along a system of arcs.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Algebra.Group.Opposite
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Order.ProjIcc

/-!
# Meridians in a punctured disc

An arc from the base point to a puncture of the closed disc gives a meridian of the puncture:
run along the arc, turn once in the positive sense around the puncture, and run back.  A system of
arcs that meet only at the base point gives in this way generators of the fundamental group.

## Main definitions

* `DiscStringLink.puncturedDisc p`: the closed unit disc without the points `p`.
* `DiscStringLink.IsArcSystem p b a`: the arcs `a` run from `b` to the points `p`, disjointly.
* `DiscStringLink.IsMeridianHom a e`: the homomorphism `e` sends the generators to the meridians.
-/

open Set unitInterval

noncomputable section

namespace DiscStringLink

variable {k : ℕ} {p : Fin k → ℂ}

/-- The closed unit disc without the points `p 0, …, p (k - 1)`.

See more: standard textbooks
-/
def puncturedDisc (p : Fin k → ℂ) : Set ℂ := Metric.closedBall 0 1 \ range p

/-- The arcs `a j` form a system of arcs from `b` to the points `p j` in the closed unit disc:
they are embedded, `a j` runs from `b` to `p j`, two of them meet only at `b`, they stay in the
open disc except possibly at `b`, and none passes through the end point of another.

See more: Milnor 1957, Isotopy of links; Habegger–Lin 1990, §1
Convention: the base point may lie on the circle or inside the disc; the numbering of the arcs need not follow their order around the base point. -/
def IsArcSystem (p : Fin k → ℂ) (b : ℂ) (a : Fin k → C(I, ℂ)) : Prop :=
  b ∈ Metric.closedBall (0 : ℂ) 1 ∧ (∀ j, a j 0 = b ∧ a j 1 = p j) ∧
  (∀ j, Function.Injective (a j)) ∧ (∀ j t, t ≠ 0 → ‖a j t‖ < 1) ∧
  (∀ j l, j ≠ l → ∀ s t, a j s = a l t → s = 0 ∧ t = 0) ∧
  ∀ j l t, a j t = p l → l = j

/-- The closed curve on `[0, 1]` that runs along the arc `a` up to the parameter `τ`, once in the
positive sense around the circle through that point with centre `c`, and back along the arc. -/
def meridianCurve (a : C(I, ℂ)) (c : ℂ) (τ : I) (t : ℝ) : ℂ :=
  if t ≤ 1 / 3 then a (projIcc 0 1 zero_le_one (3 * t * τ))
  else if t ≤ 2 / 3 then c + (a τ - c) * Circle.exp (2 * Real.pi * (3 * t - 1))
  else a (projIcc 0 1 zero_le_one (3 * (1 - t) * τ))

/-- The homomorphism `e` of the free group to the fundamental group of the punctured disc at `b`
sends the `j`-th generator to the standard meridian of `p j` along the arc `a j`: along the arc
to a small circle about `p j`, once around this circle in the positive sense and back along the
arc.  The circle is small enough that its disc lies in the unit disc, contains no other puncture
and contains the rest of the arc.

See more: Habegger–Lin 1990, §1
See more: cdm-vassiliev-book p.379
Convention: a product of loops runs along its first factor first, so the values lie in the opposite of Mathlib's fundamental group; the class does not depend on the small circle. -/
def IsMeridianHom {b : puncturedDisc p} (a : Fin k → C(I, ℂ))
    (e : FreeGroup (Fin k) →* (FundamentalGroup (puncturedDisc p) b)ᵐᵒᵖ) : Prop :=
  ∀ j, ∃ (r : ℝ) (τ : I) (c : Path b b), 0 < r ∧
    Metric.closedBall (p j) r ⊆ Metric.closedBall 0 1 ∧
    (∀ l, l ≠ j → p l ∉ Metric.closedBall (p j) r) ∧
    ‖a j τ - p j‖ = r ∧ (∀ t, τ ≤ t → a j t ∈ Metric.closedBall (p j) r) ∧
    (∀ t : I, (c t : ℂ) = meridianCurve (a j) (p j) τ t) ∧
    e (FreeGroup.of j) =
      MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c))

end DiscStringLink
