import Canon.CobordismGeneral.Generation.Proofs.Slots.CellSlots
import Canon.CobordismGeneral.Values.Proofs.Hemispheres.UpperTilt

/-!
# The cube and the tilt of a reflected frame

The cube with one label is the index at which the squares of the sheared caps lie in the halves.
The involution of the values across the axis takes the tilt of a frame with reflected last time
to the reflection of the tilt of that frame; so the upper image of a tilted cap is the upper tilt
of the reflected cap.

## Main definitions

* `CobordismGeneral.Values.cubeCell n`: the cube with one label.

## Main results

* `CobordismGeneral.Values.descendValue_tiltValue_reflectTimes`: the involution of the values takes
  the tilt of a reflected frame to the reflected tilt.
-/

open CategoryTheory Set HigherCat Canon.Bordism
open CobordismLow (Local.Index)
open CobordismLow.Local (Index.mk)

noncomputable section

namespace CobordismGeneral.Values

open Slices (slicedType)
open Generation (cubeIndex)

variable {n : ℕ}

variable (n) in
/-- The cube with one label. -/
abbrev cubeCell : Local.Index (n + 1) :=
  Index.mk 1 (cubeIndex (n + 1))

/-- The involution takes the tilt of a reflected frame to the reflected tilt. -/
theorem descendValue_tiltValue_reflectTimes (w : Fin (n + 1) → Ambient (n + 1)) :
    descendValue (tiltValue 1 one_ne_zero fun a ↦ reflectTimes (Fin.last n) (w a)) =
      (slicedType (n + 1)).map (reflectTimes (Fin.last n) : Ambient (n + 1) →ₗ[ℝ] Ambient (n + 1))
        (tiltValue 1 one_ne_zero w) := by
  refine Prod.ext (funext fun j ↦ ?_) (Subtype.ext (funext fun j ↦ ?_))
  · change timeSign (Fin.last (n + 1)) j • (Fin.snoc (fun a ↦ reflectTimes (Fin.last n) (w a))
        (-(1 : ℝ)⁻¹ • ∑ a, (reflectTimes (Fin.last n) (w a)).2 (Fin.last n) •
          reflectTimes (Fin.last n) (w a)) : Fin (n + 1 + 1) → Ambient (n + 1)) j =
      reflectTimes (Fin.last n) ((Fin.snoc w (-(1 : ℝ)⁻¹ • ∑ a, (w a).2 (Fin.last n) • w a) :
        Fin (n + 1 + 1) → Ambient (n + 1)) j)
    induction j using Fin.lastCases with
    | last => simp [map_sum]
    | cast a => simp [timeSign_of_ne _ (Fin.castSucc_ne_last a)]
  · change -(timeSign (Fin.last (n + 1)) j *
        tiltVector 1 (fun a ↦ reflectTimes (Fin.last n) (w a)) j) = tiltVector 1 w j
    induction j using Fin.lastCases with
    | last => simp
    | cast a => simp [timeSign_of_ne _ (Fin.castSucc_ne_last a)]

end CobordismGeneral.Values
