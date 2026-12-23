/-
Ladder webs of `sl_2`.
-/
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import Mathlib.Logic.Function.Basic

/-!
# Ladder webs of `sl_2`

A ladder web has `m` upward uprights, numbered from `0`, whose segments are labelled `0`, `1` or
`2`. Neighbouring uprights `i` and `i + 1` are joined by rungs labelled `1` or `2`. A rung moves
as many units as its label from the upright at which it starts to the one at which it ends, and a
ladder that would need another label is zero.

A ladder is recorded as the list of its rungs, read like a composite of functions: the last rung
is the lowest. The labels at the top are then found from those at the bottom by letting the rungs
act, `none` standing for the zero object.

* `FoamCat.Sl2.Labels m`: the sequences of labels.
* `FoamCat.Sl2.Step m`: a direction at a node, with its left and right uprights.
* `FoamCat.Sl2.Rung m`: the rungs.
* `FoamCat.Sl2.Rung.act`: the effect of a rung on the labels.
-/

namespace FoamCat.Sl2

variable {m : ℕ}

/-- A sequence of labels `0`, `1`, `2` of the `m` uprights at one height. With the zero object
adjoined, `Option (Labels m)`, these are the objects of the 2-category of foams for all sums `N` of
the labels at once; every rung keeps the sum, so for each `N` the sequences of that sum and the
zero object are closed under ladders.

See more: lqr-khovanov-homology-skew p.49
Convention: all sums `N` are taken together, the source's objects for one `N` being the fibre of the sum; the zero object is no sequence and is adjoined as `none` where sequences serve as objects. -/
abbrev Labels (m : ℕ) : Type := Fin m → Fin 3

/-- A direction together with a node: `(1, i)` goes from the upright `i + 1` to the upright `i`,
as `E_i` does, and `(-1, i)` from `i` to `i + 1`, as `F_i` does.

See more: lqr-khovanov-homology-skew p.63
Convention: uprights are numbered from `0`; the mirror image of the source's numbering. -/
abbrev Step (m : ℕ) : Type := ℤˣ × Fin (m - 1)

/-- The left one of the two uprights joined at a step: the upright `i` for the node `i`.

See more: lqr-khovanov-homology-skew p.63 -/
def Step.left (a : Step m) : Fin m := ⟨a.2, by have := a.2.isLt; omega⟩

/-- The right one of the two uprights joined at a step: the upright `i + 1` for the node `i`.

See more: lqr-khovanov-homology-skew p.63 -/
def Step.right (a : Step m) : Fin m := ⟨a.2 + 1, by have := a.2.isLt; omega⟩

/-- The upright from which a step takes units. -/
def Step.source (a : Step m) : Fin m := if a.1 = 1 then a.right else a.left

/-- The upright to which a step brings units. -/
def Step.target (a : Step m) : Fin m := if a.1 = 1 then a.left else a.right

/-- The step in the opposite direction. -/
def Step.reverse (a : Step m) : Step m := (-a.1, a.2)

/-- A step and the opposite step exchange their two uprights. -/
theorem Step.source_reverse (a : Step m) : a.reverse.source = a.target := by
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp [Step.source, Step.target, Step.reverse, Step.left, Step.right, h,
      show (-1 : ℤˣ) ≠ 1 by decide]

/-- A step and the opposite step exchange their two uprights. -/
theorem Step.target_reverse (a : Step m) : a.reverse.target = a.source := by
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp [Step.source, Step.target, Step.reverse, Step.left, Step.right, h,
      show (-1 : ℤˣ) ≠ 1 by decide]

/-- Reversing twice changes nothing. -/
@[simp]
theorem Step.reverse_reverse (a : Step m) : a.reverse.reverse = a := by
  simp [Step.reverse]

/-- The two uprights of a step are different. -/
theorem Step.source_ne_target (a : Step m) : a.source ≠ a.target := by
  rcases Int.units_eq_one_or a.1 with h | h <;>
    simp [Step.source, Step.target, Step.left, Step.right, h, Fin.ext_iff,
      show (-1 : ℤˣ) ≠ 1 by decide]

/-- A rung of an `sl_2` ladder web: labelled `1` (`single`) or `2` (`double`), along a step.

See more: lqr-khovanov-homology-skew p.49
See more: lqr-khovanov-homology-skew p.63
Convention: uprights are numbered from `0` and run upwards; `(1, i)` moves units from the upright `i + 1` to the upright `i`, the mirror image of the source's numbering, in which `E_i` takes units from the upright `i`. -/
inductive Rung (m : ℕ) : Type
  /-- A rung labelled `1`. -/
  | single (a : Step m)
  /-- A rung labelled `2`. -/
  | double (a : Step m)
  deriving DecidableEq

/-- The step of a rung. -/
def Rung.step : Rung m → Step m
  | single a => a
  | double a => a

/-- The label of a rung. -/
def Rung.label : Rung m → ℕ
  | single _ => 1
  | double _ => 2

/-- The labels above a rung, given those below: the label of the rung is taken from the upright
at which the rung starts and given to the one at which it ends. The value is `none`, the zero
object, if a label would leave `{0, 1, 2}` or if the labels below already are `none`.

See more: lqr-khovanov-homology-skew p.63
Convention: `none` is the zero object and absorbs every rung. -/
def Rung.act (l : Rung m) : Option (Labels m) → Option (Labels m)
  | none => none
  | some ℓ =>
    if h : l.label ≤ (ℓ l.step.source : ℕ) ∧ (ℓ l.step.target : ℕ) + l.label ≤ 2 then
      some (Function.update (Function.update ℓ l.step.source ⟨ℓ l.step.source - l.label, by omega⟩)
        l.step.target ⟨ℓ l.step.target + l.label, by omega⟩)
    else none

/-- The zero object absorbs every rung. -/
@[simp]
theorem Rung.act_none (l : Rung m) : l.act none = none := rfl

end FoamCat.Sl2
