/-
The label model of a sweep: the state sum of the Conway potential function as a transfer along
the events.
-/
import Canon.Lemmas.CGP.Sweep.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The label model of a sweep

A row of `n` strands cuts the horizontal line into `n + 1` intervals.  A *labelling* of the row
gives each interval a mark `true` (the marker of the face of this interval lies above the line
and is reached through this interval) or `false`.  Every event of a sweep sends a labelling to a
combination of labellings of the next row, with the corner weights of the Conway potential
function as coefficients; the transfer along a sweep computes the state sums of the potential
function.

## Main definitions

* `RibbonDiagramB.cornerWeight`: the four corner weights of a crossing of two strands.
* `RibbonDiagramB.SweepStep.moves`, `RibbonDiagramB.SweepStep.op`, `RibbonDiagramB.Sweep.op`: the
  transfer of labellings along an event and along a sweep.
* `RibbonDiagramB.cutOp`: the cut of a strand.
* `RibbonDiagramB.Sweep.amplitude`, `RibbonDiagramB.Sweep.cutAmplitude`: the read-outs.
-/

universe u

namespace RibbonDiagramB

variable {R : Type*} [CommRing R]

/-- The weight of the corner `k` of a crossing drawn by `LinkState.cross o a b`: the strand `a`
runs from the bottom left (end `0`) to the top right (end `2`), the strand `b` from the bottom
right (end `1`) to the top left (end `3`), `b` passes over `a` when `o` is true, `sa` and `sb`
tell whether `a` and `b` are directed upwards, and `ta`, `tb` are their variables.  The corner
`k` lies between the ends `k - 1` and `k`: corner `0` is on the left, `1` at the bottom, `2` on
the right, `3` at the top.  These are the weights `LinkPoly.potentialWeight` of the crossing. -/
def cornerWeight (o sa sb : Bool) (ta tb : Rˣ) (k : ZMod 4) : R :=
  let u : Rˣ := if o then tb else ta
  let v : Rˣ := if o then ta else tb
  if ((!sa) == (!sb)) != o then
    match quad (!sa, !sb, sa, sb) (k - 1), quad (!sa, !sb, sa, sb) k with
    | false, false => (u : R)
    | false, true => (u : R) * ((v⁻¹ : Rˣ) : R)
    | true, true => -((v⁻¹ : Rˣ) : R)
    | true, false => 1
  else
    match quad (!sa, !sb, sa, sb) (k - 1), quad (!sa, !sb, sa, sb) k with
    | false, false => ((u⁻¹ : Rˣ) : R)
    | false, true => 1
    | true, true => -(v : R)
    | true, false => ((u⁻¹ : Rˣ) : R) * (v : R)

variable {C : Type u}

namespace SweepStep

/-- The moves of an event on a labelling of its source row: the labellings of the target row
that it produces, each with its weight.  `t V` is the variable of the colour `V`.

* A cup splits the interval in which it is drawn: a mark `false` gives `false` on both parts, a
  mark `true` goes to one of the two parts; the new interval inside the cup is marked `true`.
* A cap needs `false` on the interval that it closes and joins its two neighbours, which are
  not both `false`: the new interval is marked `true` when both are.
* A crossing with the middle interval marked `true` keeps the labelling, with the weight of its
  bottom corner.  With the middle interval marked `false` it keeps the labelling with the weight
  of its top corner, or takes the mark `true` of its left or right interval into the new middle
  interval, with the weight of the left or right corner.
* A curl keeps the labelling, with the weight of the corner inside its loop. -/
def moves (t : C → Rˣ) : {r r' : List (C × Bool)} → SweepStep C r r' → List Bool →
    List (List Bool × R)
  | _, _, cup _ _, x :: l =>
    if x then [(true :: true :: false :: l, 1), (false :: true :: true :: l, 1)]
    else [(false :: true :: false :: l, 1)]
  | _, _, cap _ _, x :: m :: y :: l =>
    if m then [] else if x && y then [(true :: l, 1)] else if x || y then [(false :: l, 1)]
    else []
  | _, _, cross o a b _, x :: m :: y :: l =>
    if m then [(x :: true :: y :: l, cornerWeight o a.2 b.2 (t a.1) (t b.1) 1)]
    else (x :: false :: y :: l, cornerWeight o a.2 b.2 (t a.1) (t b.1) 3) ::
      ((if x then [(false :: true :: y :: l, cornerWeight o a.2 b.2 (t a.1) (t b.1) 0)]
        else []) ++
      (if y then [(x :: true :: false :: l, cornerWeight o a.2 b.2 (t a.1) (t b.1) 2)]
        else []))
  | _, _, curl o a _, l => [(l, cornerWeight o a.2 a.2 (t a.1) (t a.1) 2)]
  | _, _, shift _ s, x :: l => (s.moves t l).map fun q => (x :: q.1, q.2)
  | _, _, _, _ => []

/-- The transfer of an event on combinations of labellings. -/
noncomputable def op (t : C → Rˣ) {r r' : List (C × Bool)} (s : SweepStep C r r') :
    (List Bool →₀ R) →ₗ[R] (List Bool →₀ R) :=
  Finsupp.linearCombination R fun l => ((s.moves t l).map fun q => Finsupp.single q.1 q.2).sum

end SweepStep

namespace Sweep

/-- The transfer of a sweep on combinations of labellings: the transfers of its events, one
after the other. -/
noncomputable def op (t : C → Rˣ) : {r r' : List (C × Bool)} → Sweep C r r' →
    (List Bool →₀ R) →ₗ[R] (List Bool →₀ R)
  | _, _, nil _ => LinearMap.id
  | _, _, cons s S => (S.op t).comp (s.op t)

end Sweep

/-- The cut of the strand number `j` of a row (the first strand is number `0`): a labelling
with the mark `true` on both intervals next to the strand, the intervals `j` and `j + 1`, goes
to the labelling with `false` there; the other labellings go to zero. -/
noncomputable def cutOp (j : ℕ) : (List Bool →₀ R) →ₗ[R] (List Bool →₀ R) :=
  Finsupp.linearCombination R fun l =>
    if l.getD j false && l.getD (j + 1) false then
      Finsupp.single ((l.set j false).set (j + 1) false) 1
    else 0

namespace Sweep

/-- The amplitude of a sweep from the empty row to a row of two strands: the coefficient of the
labelling `true, true, false` in the transfer of the labelling `true` of the empty row. -/
noncomputable def amplitude (t : C → Rˣ) {x y : C × Bool} (S : Sweep C [] [x, y]) : R :=
  S.op t (Finsupp.single [true] 1) [true, true, false]

/-- The amplitude of a sweep cut at the strand `j` of an intermediate row: the coefficient of
the labelling `false, false, false` of the last row, of two strands, after the transfer along
the first part of the sweep, the cut, and the transfer along the second part. -/
noncomputable def cutAmplitude (t : C → Rˣ) {r : List (C × Bool)} {x y : C × Bool}
    (S₁ : Sweep C [] r) (j : ℕ) (S₂ : Sweep C r [x, y]) : R :=
  S₂.op t (cutOp j (S₁.op t (Finsupp.single [true] 1))) [false, false, false]

end Sweep

end RibbonDiagramB
