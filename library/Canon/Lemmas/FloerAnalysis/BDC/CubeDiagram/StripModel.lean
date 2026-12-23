/-
The strip of one crossing in the bridge position of a picture.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The strip of a crossing

In the coordinates of a crossing the over strand is the real axis, entered at `-1`, and the under
strand is the imaginary axis, entered at `-I`.  A strip of width twenty about a diagonal runs from
a little below the crossing without end; across it lie levels, one for each strand passed.  The
under strand keeps one lower arc through the crossing, the over strand a short one before it.
On each of the four legs and on both sides of the middle of each level lies one more lower arc;
the upper arcs between are stubs about the crossing and short pieces in the middle of the levels.

## Main definitions

* `FloerAnalysis.BDC.StripModel.strip`: the strip.
* `FloerAnalysis.BDC.StripModel.lowerArc`, `FloerAnalysis.BDC.StripModel.upperArc`: the arcs
  inside it.
* `FloerAnalysis.BDC.StripModel.stem`: where the long upper arcs enter it.
-/

open Set

noncomputable section

namespace FloerAnalysis.BDC.StripModel

/-- The coordinate across the strip which runs along the diagonal through `-1 + e * I`. -/
def across (e : ℤˣ) (z : ℂ) : ℝ :=
  z.re + ((e : ℤ) : ℝ) * z.im

/-- The coordinate along the strip, towards its endless part. -/
def along (e : ℤˣ) (z : ℂ) : ℝ :=
  -z.re + ((e : ℤ) : ℝ) * z.im

/-- The point with the coordinates `t` across and `r` along. -/
def point (e : ℤˣ) (t r : ℝ) : ℂ :=
  ⟨(t - r) / 2, ((e : ℤ) : ℝ) * ((t + r) / 2)⟩

theorem unit_mul_self (e : ℤˣ) : ((e : ℤ) : ℝ) * ((e : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> norm_num

@[simp]
theorem across_point (e : ℤˣ) (t r : ℝ) : across e (point e t r) = t := by
  simp only [across, point, ← mul_assoc, unit_mul_self]
  ring

@[simp]
theorem along_point (e : ℤˣ) (t r : ℝ) : along e (point e t r) = r := by
  simp only [along, point, ← mul_assoc, unit_mul_self]
  ring

@[simp]
theorem point_across_along (e : ℤˣ) (z : ℂ) : point e (across e z) (along e z) = z := by
  refine Complex.ext ?_ ?_
  · simp only [point, across, along]
    ring
  · rcases Int.units_eq_one_or e with rfl | rfl <;> simp only [point, across, along] <;>
      push_cast <;> ring

/-- The height of the level `j`. -/
def level (j : ℕ) : ℝ :=
  40 + 10 * j

/-- The strip of a crossing with `n` levels. -/
def strip (e : ℤˣ) (n : ℕ) : Set ℂ :=
  {z | |across e z| ≤ 10 ∧ -(30 + (n : ℝ)) ≤ along e z}

/-- The lower arcs of a strip: through the crossing, before it on the over strand, one on each
leg, and two on each level. -/
inductive LowerRole (n : ℕ)
  | cross
  | gap
  | leg (i : Fin 4)
  | hit (j : Fin n) (side : Bool)
  deriving DecidableEq, Fintype

/-- The short upper arcs of a strip: the stubs of the over strand before and after the gap, those
of the under strand before and after the crossing, and one on each level. -/
inductive UpperRole (n : ℕ)
  | west
  | east
  | south
  | north
  | mid (j : Fin n)
  deriving DecidableEq, Fintype

/-- The places at which long upper arcs enter a strip. -/
inductive OuterRole (n : ℕ)
  | leg (i : Fin 4)
  | hit (j : Fin n) (side : Bool)
  deriving DecidableEq, Fintype

/-- The sign of a side of a level. -/
def sideSign (side : Bool) : ℝ :=
  bif side then 1 else -1

variable (e : ℤˣ) {n : ℕ}

/-- The ends of a lower arc; `true` gives the one further out on legs and levels. -/
def lowerEnd : LowerRole n → Bool → ℂ
  | .cross, b => bif b then ⟨0, 1 / 2⟩ else ⟨0, -1⟩
  | .gap, b => bif b then ⟨-(1 / 2), 0⟩ else ⟨-1, 0⟩
  | .leg i, b => (bif b then 8 else 2 : ℂ) * Complex.I ^ (i : ℕ)
  | .hit j side, b => point e (sideSign side * bif b then 8 else 4) (level j)

variable {e} in
/-- The two ends of a lower arc differ. -/
theorem lowerEnd_ne (r : LowerRole n) : lowerEnd e r false ≠ lowerEnd e r true := by
  intro h
  cases r with
  | cross => exact absurd (congrArg Complex.im h) (by norm_num [lowerEnd])
  | gap => exact absurd (congrArg Complex.re h) (by norm_num [lowerEnd])
  | leg i => simp [lowerEnd] at h
  | hit j side =>
    have := congrArg (across e) h
    cases side <;> norm_num [lowerEnd, sideSign] at this

/-- A lower arc. -/
def lowerArc (r : LowerRole n) : Set ℂ :=
  segment ℝ (lowerEnd e r false) (lowerEnd e r true)

/-- The ends of a short upper arc. -/
def upperEnd : UpperRole n → Bool → ℂ
  | .west, b => bif b then ⟨-2, 0⟩ else ⟨-1, 0⟩
  | .east, b => bif b then ⟨2, 0⟩ else ⟨-(1 / 2), 0⟩
  | .south, b => bif b then ⟨0, -2⟩ else ⟨0, -1⟩
  | .north, b => bif b then ⟨0, 2⟩ else ⟨0, 1 / 2⟩
  | .mid j, b => point e (bif b then 4 else -4) (level j)

/-- A short upper arc. -/
def upperArc (r : UpperRole n) : Set ℂ :=
  segment ℝ (upperEnd e r false) (upperEnd e r true)

/-- The end of a stem at `b = false`, and its point on the side of the strip at `b = true`. -/
def stemEnd : OuterRole n → Bool → ℂ
  | .leg i, b => (bif b then 10 else 8 : ℂ) * Complex.I ^ (i : ℕ)
  | .hit j side, b => point e (sideSign side * bif b then 10 else 8) (level j)

/-- The part in the strip of a long upper arc which enters it. -/
def stem (r : OuterRole n) : Set ℂ :=
  segment ℝ (stemEnd e r false) (stemEnd e r true)

/-- The lower arc which goes on where a stem ends. -/
def OuterRole.lowerRole : OuterRole n → LowerRole n
  | .leg i => .leg i
  | .hit j side => .hit j side

theorem stemEnd_false (r : OuterRole n) :
    stemEnd e r false = lowerEnd e r.lowerRole true := by
  cases r <;> rfl

/-- All upper arcs in the strip. -/
def upperSet (n : ℕ) : Set ℂ :=
  (⋃ r : UpperRole n, upperArc e r) ∪ ⋃ r : OuterRole n, stem e r

end FloerAnalysis.BDC.StripModel
