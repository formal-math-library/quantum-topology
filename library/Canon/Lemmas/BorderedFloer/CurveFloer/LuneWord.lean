/-
Lune trees on a walk along the axis.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Lune trees

A meander meets the axis in a walk `w 0, w 1, …`, each step being an arc above or below the axis,
alternately. A lune above from `w i` to `w j`, `w i < w j`, is a tree: a word of steps above
between which lunes below are inserted, in which exactly one step, the peak, runs to the right.
Below the axis left and right are exchanged.

## Main definitions

* `BorderedFloer.CurveFloer.Forward`: forward on one side of the axis.
* `BorderedFloer.CurveFloer.IsLuneWord`: words of steps and lunes, with or without a peak.
* `BorderedFloer.CurveFloer.IsLune`: lune trees.
-/

namespace BorderedFloer.CurveFloer

/-- Forward along the axis as the boundary of the side `up`: to the right above, to the left
below. -/
def Forward (w : ℕ → ℝ) (up : Bool) (i j : ℕ) : Prop :=
  if up then w i < w j else w j < w i

/-- A word of steps on the side `up` from `i` to `j`, with lunes on the other side between
consecutive steps. The second flag says whether one step is forward; the others are backward. -/
inductive IsLuneWord (w : ℕ → ℝ) : Bool → Bool → ℕ → ℕ → Prop
  | peak {up : Bool} {i : ℕ} (h : Forward w up i (i + 1)) : IsLuneWord w up true i (i + 1)
  | side {up : Bool} {i : ℕ} (h : Forward w up (i + 1) i) : IsLuneWord w up false i (i + 1)
  | consPeak {up : Bool} {i k j : ℕ} (h : Forward w up i (i + 1))
      (child : IsLuneWord w (!up) true (i + 1) k) (hchild : Forward w (!up) (i + 1) k)
      (rest : IsLuneWord w up false k j) : IsLuneWord w up true i j
  | consSide {up b : Bool} {i k j : ℕ} (h : Forward w up (i + 1) i)
      (child : IsLuneWord w (!up) true (i + 1) k) (hchild : Forward w (!up) (i + 1) k)
      (rest : IsLuneWord w up b k j) : IsLuneWord w up b i j

/-- A lune tree on the side `up` from `i` to `j`: a word with one peak between two points of which
the second is forward of the first. -/
def IsLune (w : ℕ → ℝ) (up : Bool) (i j : ℕ) : Prop :=
  IsLuneWord w up true i j ∧ Forward w up i j

end BorderedFloer.CurveFloer
