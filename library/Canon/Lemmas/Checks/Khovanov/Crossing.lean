/-
The two smoothings of a crossing, told apart by a traffic rule.
-/
import Canon.BarNatan.PlanarSmoothing
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The smoothings of a crossing

Bar-Natan tells the `0`-smoothing from the `1`-smoothing of a crossing by a traffic rule: enter on
the lower road, or on the upper one, and turn right.  The rule holds for the smoothings
`BarNatan.crossingSmoothing`, and it determines them.

## Main definitions

* `Checks.Crossing.dart`: the four ends of a crossing in the plane.
* `Checks.Crossing.roadLevel`: the level of the road at an end.

## Main result

* `Checks.Crossing.pair_eq_crossingSmoothing_iff`: the rule.
-/

open BarNatan

noncomputable section

namespace Checks.Crossing

/-- The end of number `p` of a crossing at the origin of the plane: the four ends follow one another
anticlockwise on the unit circle. -/
def dart (p : Fin 4) : ℂ := Complex.I ^ (p : ℕ)

/-- The level of the road through an end of a crossing: `true` for the upper one. -/
def roadLevel (oddOver : Bool) (p : Fin 4) : Bool := decide (p = 1 ∨ p = 3) == oddOver

/-- The four ends are different points of the plane. -/
theorem dart_injective : Function.Injective dart := fun p q h =>
  Fin.ext (Complex.isPrimitiveRoot_I.pow_inj p.isLt q.isLt h)

/-- The next end lies a quarter turn further on. -/
theorem dart_add_one (p : Fin 4) : dart (p + 1) = Complex.I * dart p := by
  fin_cases p <;> simp [dart, pow_succ]

/-- **The rule of the road.**  Who enters a crossing at the end `p` heads for the opposite end
`-dart p`, and to the right of a direction `z` lies `-I * z`.  The smoothing of number `b` is the
one in which all who enter on level `b` turn right. -/
theorem pair_eq_crossingSmoothing_iff (oddOver b : Bool) (O : Smoothing 4) :
    O.pair = (crossingSmoothing oddOver b).pair ↔
      ∀ p, roadLevel oddOver p = b → dart (O.pair p) = -Complex.I * -dart p := by
  have hright : ∀ p, dart (O.pair p) = -Complex.I * -dart p ↔ O.pair p = p + 1 := fun p => by
    rw [neg_mul_neg, ← dart_add_one, dart_injective.eq_iff]
  have hother : ∀ o b p, roadLevel o p ≠ b → roadLevel o (p - 1) = b := by decide
  simp only [hright]
  refine ⟨fun h p hp => (congrFun h p).trans (if_pos hp), fun h => funext fun p => ?_⟩
  by_cases hp : roadLevel oddOver p = b
  · exact (h p hp).trans (if_pos hp).symm
  · have h1 := h (p - 1) (hother _ _ _ hp)
    rw [sub_add_cancel] at h1
    exact ((congrArg O.pair h1).symm.trans (O.pair_pair _)).trans (if_neg hp).symm

end Checks.Crossing
