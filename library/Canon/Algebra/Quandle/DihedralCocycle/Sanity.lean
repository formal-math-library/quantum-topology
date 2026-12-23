/-
Tests for the 3-cocycle of the dihedral quandle of order three.
-/
import Canon.Algebra.Quandle.DihedralCocycle
import Canon.Algebra.Quandle.Cocycle
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Tests for the `3`-cocycle of the dihedral quandle of order three

* Its values at the six triples and at some others, and its table as a sum.
* It is a `3`-cocycle and is no coboundary.
-/

namespace Quandle

namespace DihedralCocycleSanity

open Quandles

local instance : Fintype (Dihedral 3) := inferInstanceAs (Fintype (ZMod 3))

local instance : DecidableEq (Dihedral 3) := inferInstanceAs (DecidableEq (ZMod 3))

/-- It is the generator at `(0, 1, 2)` and `(2, 0, 2)`. -/
theorem value_generator :
    dihedralThreeCocycle (0 : ZMod 3) (1 : ZMod 3) (2 : ZMod 3) = Multiplicative.ofAdd 1 ∧
      dihedralThreeCocycle (2 : ZMod 3) (0 : ZMod 3) (2 : ZMod 3) = Multiplicative.ofAdd 1 := by
  decide

/-- It is the generator at `(2, 0, 1)` and `(1, 0, 2)`, not at `(1, 2, 1)`. -/
theorem value_generator' :
    dihedralThreeCocycle (2 : ZMod 3) (0 : ZMod 3) (1 : ZMod 3) = Multiplicative.ofAdd 1 ∧
      dihedralThreeCocycle (1 : ZMod 3) (0 : ZMod 3) (2 : ZMod 3) = Multiplicative.ofAdd 1 ∧
      dihedralThreeCocycle (1 : ZMod 3) (2 : ZMod 3) (1 : ZMod 3) = 1 := by
  decide

/-- It takes the value `t` exactly at six triples and the value `t²` at none. -/
theorem count_values :
    (Finset.univ.filter fun p : Dihedral 3 × Dihedral 3 × Dihedral 3 =>
      dihedralThreeCocycle p.1 p.2.1 p.2.2 = Multiplicative.ofAdd 1).card = 6 ∧
    ∀ x y z : Dihedral 3, dihedralThreeCocycle x y z ≠ Multiplicative.ofAdd 2 := by
  decide

/-- It is `1` at `(0, 1, 0)` and at `(1, 2, 0)`. -/
theorem value_one :
    dihedralThreeCocycle (0 : ZMod 3) (1 : ZMod 3) (0 : ZMod 3) = 1 ∧
      dihedralThreeCocycle (1 : ZMod 3) (2 : ZMod 3) (0 : ZMod 3) = 1 := by
  decide

/-- It is a `3`-cocycle of the dihedral quandle. -/
theorem isThreeCocycle : IsThreeCocycle dihedralThreeCocycle := by
  exact ⟨by decide, by decide +kernel⟩

/-- It is no coboundary: the coboundary of a normalised function multiplies to `1` over the
`3`-cycle `(0, 1, 0) + (0, 2, 1)`, and it to `t`. -/
theorem ne_coboundary (f : Dihedral 3 → Dihedral 3 → Multiplicative (ZMod 3))
    (hf : ∀ x, f x x = 1) :
    dihedralThreeCocycle ≠
      fun x y z => f x z / f x y / f (y ◃ x) z * f (z ◃ x) (z ◃ y) := by
  intro h
  have a := congrFun (congrFun (congrFun h (0 : ZMod 3)) (1 : ZMod 3)) (0 : ZMod 3)
  have b := congrFun (congrFun (congrFun h (0 : ZMod 3)) (2 : ZMod 3)) (1 : ZMod 3)
  change _ = f (0 : ZMod 3) (0 : ZMod 3) / f (0 : ZMod 3) (1 : ZMod 3) /
    f (2 : ZMod 3) (0 : ZMod 3) * f (0 : ZMod 3) (2 : ZMod 3) at a
  change _ = f (0 : ZMod 3) (1 : ZMod 3) / f (0 : ZMod 3) (2 : ZMod 3) /
    f (1 : ZMod 3) (1 : ZMod 3) * f (2 : ZMod 3) (0 : ZMod 3) at b
  have e := congrArg₂ (· * ·) a b
  have c : ∀ p q r : Multiplicative (ZMod 3), 1 / p / r * q * (p / q / 1 * r) = 1 := by decide
  rw [show f (0 : ZMod 3) (0 : ZMod 3) = 1 from hf (0 : ZMod 3), show f (1 : ZMod 3) (1 : ZMod 3) = 1 from hf (1 : ZMod 3), c] at e
  revert e
  decide

end DihedralCocycleSanity

end Quandle
