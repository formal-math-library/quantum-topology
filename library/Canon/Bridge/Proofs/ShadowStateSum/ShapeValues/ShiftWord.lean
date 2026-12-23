import Canon.Bridge.Proofs.ShadowStateSum.ShapeValues.Shift
import Canon.Bridge.Proofs.ShadowStateSum.ShapeValues.Staples
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.ShiftPicture

/-!
# The word of a shift

The staples of the pattern of a shift give the word whose value is found in `ShapeValues.Shift`:
the strand of the last arc lies below the three others.

## Main results

* `Canon.ShadowRow.slices_stapleWord_shift`
-/

noncomputable section

namespace Canon.ShadowRow

open Geometry.SimplicialComplex.ShadowPicture (shiftPattern)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
variable (colour : Fin 10 → κ) (b : Fin 10 → Bool)

/-- The word of a shift, some arcs turned. -/
theorem slices_stapleWord_shift :
    (stapleWord (shiftPattern.turn b) colour [0, 1, 2, 3] : SlicedTangle κ Coupon _ _).slices =
      shiftSlices (turnedStart colour b 3) (turnedStart colour b 2) (turnedStart colour b 1)
        (turnedStart colour b 0) := by
  have f0 : endsBefore shiftPattern 0 (stapleEnds shiftPattern [1, 2, 3]) =
        [(3, false), (2, false), (1, false)] ∧
      endsBetween shiftPattern 0 (stapleEnds shiftPattern [1, 2, 3]) = [(3, true)] ∧
      endsAfter shiftPattern 0 (stapleEnds shiftPattern [1, 2, 3]) =
        [(1, true), (2, true)] ∧
      leftEnd shiftPattern 0 = (0, false) := by decide
  have f1 : endsBefore shiftPattern 1 (stapleEnds shiftPattern [2, 3]) =
        [(3, false), (2, false)] ∧
      endsBetween shiftPattern 1 (stapleEnds shiftPattern [2, 3]) = [(3, true)] ∧
      endsAfter shiftPattern 1 (stapleEnds shiftPattern [2, 3]) = [(2, true)] ∧
      leftEnd shiftPattern 1 = (1, false) := by decide
  have f2 : endsBefore shiftPattern 2 (stapleEnds shiftPattern [3]) = [(3, false)] ∧
      endsBetween shiftPattern 2 (stapleEnds shiftPattern [3]) = [(3, true)] ∧
      endsAfter shiftPattern 2 (stapleEnds shiftPattern [3]) = [] ∧
      leftEnd shiftPattern 2 = (2, false) := by decide
  have f3 : endsBefore shiftPattern 3 (stapleEnds shiftPattern []) = [] ∧
      endsBetween shiftPattern 3 (stapleEnds shiftPattern []) = [] ∧
      endsAfter shiftPattern 3 (stapleEnds shiftPattern []) = [] ∧
      leftEnd shiftPattern 3 = (3, false) := by decide
  rw [slices_stapleWord_turn_cons_one _ _ _ f0.1 f0.2.1 f0.2.2.1 (by decide),
    slices_stapleWord_turn_cons_one _ _ _ f1.1 f1.2.1 f1.2.2.1 (by decide),
    slices_stapleWord_turn_cons_one _ _ _ f2.1 f2.2.1 f2.2.2.1 (by decide),
    slices_stapleWord_turn_cons _ _ _ f3.1 f3.2.1 f3.2.2.1,
    slices_stapleWord_nil]
  simp [f0.2.2.2, f1.2.2.2, f2.2.2.2, f3.2.2.2, arcEndOf_turnEnd_false, arcEndOf_turnEnd_true,
    shiftSlices]

end Canon.ShadowRow

end
