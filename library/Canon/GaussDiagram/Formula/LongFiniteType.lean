import Canon.GaussDiagram.Formula.LongKnot
import Canon.Knot.TripleProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic

/-!
# Vassiliev invariants of long knots

A singular long knot has finitely many transversal double points, each of which is resolved
either into a positive or into a negative crossing. An invariant of long knots is of order at
most `d` if its alternating sum over the complete resolutions vanishes for every singular long
knot with more than `d` double points.

## Main definitions

* `Knot.SingularLongKnot k`: singular long knots with `k` double points, listed in the order in
  which the line first meets them.
* `Knot.SingularLongKnot.IsResolution`: complete resolutions into positive and negative crossings.
* `Knot.LongKnot.IsVassilievOfOrderLE`: Vassiliev invariants of order at most `d`.
-/

open scoped ContDiff

namespace Knot

/-- A singular long knot with `k` double points: a smooth immersion of the real line into `ℝ³`
which agrees with the line `t ↦ (t, 0, 0)` outside a compact set and which is injective except
that, for each `j < k`, the parameters `branch j true` and `branch j false` have the same image,
where the two velocities are linearly independent. The `2k` parameters are pairwise different,
so every double point has exactly two preimages. The parameters are no further datum, being
read off from the curve: `branch j true` is the first and `branch j false` the second passage
through the `j`-th double point, and `j` follows the order of the first passages.

See more: cdm-vassiliev-book p.72
Convention: the knots of the source are here long knots; the double points are listed in the order of their first passages and the two preimages of each in their order on the line, so the curve determines both lists; `k = 0`, a long knot, is allowed. -/
structure SingularLongKnot (k : ℕ) where
  /-- The parametrised curve. -/
  toFun : ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The two parameters `branch j true` and `branch j false` over the `j`-th double point. -/
  branch : Fin k → Bool → ℝ
  /-- The curve is smooth. -/
  contDiff' : ContDiff ℝ ∞ toFun
  /-- The velocity of the curve vanishes nowhere. -/
  deriv_ne_zero' : ∀ t, deriv toFun t ≠ 0
  /-- Two parameters have the same image exactly when they are equal or lie over one of the
  double points. -/
  eq_iff' : ∀ s t, toFun s = toFun t ↔ s = t ∨ ∃ j b, s = branch j b ∧ t = branch j !b
  /-- The preimages of the double points are pairwise different. -/
  branch_injective' : ∀ j b j' b', branch j b = branch j' b' → j = j' ∧ b = b'
  /-- The first passage through a double point comes before the second. -/
  branch_lt' : ∀ j, branch j true < branch j false
  /-- The double points are listed in the order of their first passages. -/
  branch_strictMono' : StrictMono fun j => branch j true
  /-- The two branches through a double point are transversal. -/
  transversal' : ∀ j,
    LinearIndependent ℝ ![deriv toFun (branch j true), deriv toFun (branch j false)]
  /-- Outside a bounded interval of parameters the curve is the fixed line. -/
  eq_line' : ∃ R : ℝ, ∀ t, R ≤ |t| → toFun t = LongKnot.line t

namespace SingularLongKnot

variable {k : ℕ}

/-- A family `F u` of curves, smooth in `u ∈ ℝ ^ k` and in the parameter of the line, unfolds the
singular long knot `K`: `F 0` is `K`; the `F u` are immersions which agree with the fixed line
outside one compact set; two parameters have the same image under `F u` exactly when they are
equal or lie over a double point `j` of `K` with `u j = 0`; and where `u j = 0` the velocities
`a`, `b` of the branches through `branch j true` and `branch j false` and the velocity `w` at
which the first branch moves away from the second as `u j` increases form a positively oriented
basis `(a, b, w)`. So the crossing is positive for `u j > 0` and negative for `u j < 0`, and the
`F u` with all `u j ≠ 0` are long knots. -/
def IsUnfolding (K : SingularLongKnot k)
    (F : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiff ℝ ∞ (fun x : (Fin k → ℝ) × ℝ => F x.1 x.2) ∧
    (∀ t, F 0 t = K.toFun t) ∧
    (∀ u t, deriv (F u) t ≠ 0) ∧
    (∃ R : ℝ, ∀ u t, R ≤ |t| → F u t = LongKnot.line t) ∧
    (∀ u s t, F u s = F u t ↔
      s = t ∨ ∃ j b, u j = 0 ∧ s = K.branch j b ∧ t = K.branch j !b) ∧
    ∀ (u : Fin k → ℝ) (j : Fin k), u j = 0 → 0 < tripleProduct
      (deriv (F u) (K.branch j true)) (deriv (F u) (K.branch j false))
      (deriv (fun a => F (Function.update u j a) (K.branch j true)) 0 -
        deriv (fun a => F (Function.update u j a) (K.branch j false)) 0)

/-- A family `T` of `2 ^ k` long knots, indexed by sequences `ε` of truth values, is a complete
resolution of the singular long knot `K`: some family of curves unfolds `K`
(`Knot.SingularLongKnot.IsUnfolding`) and has `T ε` as its member at the corner `u j = ±1`, with
`+` where `ε j` is true. Thus `T ε` is `K` with the `j`-th double point replaced by a positive
crossing if `ε j` is true and by a negative crossing otherwise.

See more: cdm-vassiliev-book p.72
See more: cdm-vassiliev-book p.73
Convention: a crossing is positive when the velocity of the upper branch, that of the lower branch and a vector from the lower to the upper branch form a positively oriented basis, whichever branch is upper. -/
def IsResolution (K : SingularLongKnot k) (T : (Fin k → Bool) → LongKnot) : Prop :=
  ∃ F : (Fin k → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3), K.IsUnfolding F ∧
    ∀ ε t, T ε t = F (fun j => if ε j then 1 else -1) t

end SingularLongKnot

namespace LongKnot

/-- The function `v` on long knots, with values in an abelian group, is a Vassiliev invariant of
order at most `d`: it takes the same value on isotopic long knots, and for every singular long
knot with more than `d` double points and every complete resolution `T` of it the alternating
sum of the values `v (T ε)`, with sign `(-1) ^ m` for `m` negative crossings, vanishes. The sum
is the value on the singular knot of the extension of `v` by the Vassiliev skein relation
`v(×) = v(+) - v(-)`.

See more: cdm-vassiliev-book p.73
Convention: values in any abelian group; vanishing is asked for every number of double points above `d`, which is the same as vanishing at exactly `d + 1` double points, by resolving the others. -/
def IsVassilievOfOrderLE {A : Type*} [AddCommGroup A] (d : ℕ) (v : LongKnot → A) : Prop :=
  (∀ K K' : LongKnot, K.Isotopic K' → v K = v K') ∧
    ∀ (k : ℕ) (K : SingularLongKnot k) (T : (Fin k → Bool) → LongKnot),
      d < k → K.IsResolution T →
        ∑ ε : Fin k → Bool,
          (-1 : ℤ) ^ (Finset.univ.filter fun j => ε j = false).card • v (T ε) = 0

end LongKnot

end Knot
