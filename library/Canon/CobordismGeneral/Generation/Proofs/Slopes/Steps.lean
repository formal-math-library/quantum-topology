import Canon.CobordismGeneral.Generation.Proofs.Classes.OpenClasses
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Exists
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Local
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Open

/-!
# The slope conditions of the steps cost nothing

At the step of Morse points of index `k` the points of the middle of the step are asked the Morse
slope condition, at the step of births of indices `j` and `j + 1` the allowed points of index at
most `j + 1` the birth slope condition.  The conditions are open, convex in the differential of
the lower times and can be met, so asking them gives local inclusions.

## Main results

* `CobordismGeneral.Generation.isOpenCondition_morseStep`, `isOpenCondition_birthStep`.
* `CobordismGeneral.Generation.isWeakEquivalence_morseStepSlope`, `isLocal_morseStepSlope`.
* `CobordismGeneral.Generation.isWeakEquivalence_birthStepSlope`, `isLocal_birthStepSlope`.
-/

open CategoryTheory Set Canon Canon.Bordism HigherCat
open CobordismLow

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

open CriticalData

variable {n : ℕ}

/-- The condition of the step of Morse points is open. -/
theorem isOpenCondition_morseStep (k : ℕ) :
    IsOpenCondition fun J : CriticalData (n + 1) ↦ J.IsBeforeBirths k ∧ J.IsMorseSlope k where
  isOpen := (isOpenCondition_isBeforeBirths k).isOpen.inter
    ((isOpen_isMorseSlope k).preimage continuous_subtype_val)
  isKernelDetermined := (isOpenCondition_isBeforeBirths k).isKernelDetermined.and
    (isKernelDetermined_isMorseSlope k)

/-- The condition of the step of births is open. -/
theorem isOpenCondition_birthStep (j : ℕ) :
    IsOpenCondition fun J : CriticalData (n + 1) ↦ J.IsAllowed (j + 1) ∧ J.IsBirthSlope j where
  isOpen := (isOpenCondition_isAllowed (j + 1)).isOpen.inter
    ((isOpen_isBirthSlope j).preimage continuous_subtype_val)
  isKernelDetermined := (isOpenCondition_isAllowed (j + 1)).isKernelDetermined.and
    (isKernelDetermined_isBirthSlope j)

/-- The slope of the step of Morse points costs nothing at every level. -/
theorem isWeakEquivalence_morseStepSlope (k : ℕ) (d : Local.Index (n + 1)) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE (criticalSub_mono
      fun J (h : J.IsBeforeBirths k ∧ J.IsMorseSlope k) ↦ h.1 :
        criticalSub (fun J : CriticalData (n + 1) ↦ J.IsBeforeBirths k ∧ J.IsMorseSlope k) ≤
          criticalSub fun J : CriticalData (n + 1) ↦ J.IsBeforeBirths k)).app d) :=
  isWeakEquivalence_criticalSub_and (fun _ h ↦ h.isAllowed) (isOpenCondition_morseStep k)
    (fun J T ↦
      ⟨fun h ↦ IsBeforeBirths.congr (J := { J with slope := T }) rfl rfl (fun _ _ ↦ rfl) h,
        fun h ↦ IsBeforeBirths.congr (J := J) rfl rfl (fun _ _ ↦ rfl) h⟩)
    (fun J _ _ h ↦ isMorseSlope_congr J h)
    (fun z _ ↦ convex_isMorseSlope_linear (ofJet z.1) k)
    (fun z hz ↦ exists_isMorseSlope (isRegular_ofJet z) hz) d

/-- The slope of the step of births costs nothing at every level. -/
theorem isWeakEquivalence_birthStepSlope (j : ℕ) (d : Local.Index (n + 1)) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE (criticalSub_mono
      fun J (h : J.IsAllowed (j + 1) ∧ J.IsBirthSlope j) ↦ h.1 :
        criticalSub (fun J : CriticalData (n + 1) ↦ J.IsAllowed (j + 1) ∧ J.IsBirthSlope j) ≤
          criticalSub fun J : CriticalData (n + 1) ↦ J.IsAllowed (j + 1))).app d) :=
  isWeakEquivalence_criticalSub_and (fun _ h ↦ h) (isOpenCondition_birthStep j)
    (fun J T ↦ ⟨fun h ↦ IsAllowed.congr (J := { J with slope := T }) rfl rfl (fun _ _ ↦ rfl) h,
      fun h ↦ IsAllowed.congr (J := J) rfl rfl (fun _ _ ↦ rfl) h⟩)
    (fun J _ _ h ↦ isBirthSlope_congr J h)
    (fun z _ ↦ convex_isBirthSlope_linear (ofJet z.1) j)
    (fun z hz ↦ exists_isBirthSlope (isRegular_ofJet z) hz) d

/-- **The slope of the step of Morse points costs nothing.** The bordisms of the middle of the
step with a Morse slope include locally in all those of the middle of the step. -/
theorem isLocal_morseStepSlope (k : ℕ) :
    Local.IsLocal (Local.Sub.homOfLE (criticalSub_mono
      fun J (h : J.IsBeforeBirths k ∧ J.IsMorseSlope k) ↦ h.1 :
        criticalSub (fun J : CriticalData (n + 1) ↦ J.IsBeforeBirths k ∧ J.IsMorseSlope k) ≤
          criticalSub fun J : CriticalData (n + 1) ↦ J.IsBeforeBirths k)) :=
  Local.isLocal_of_levelwise (isWeakEquivalence_morseStepSlope k)

/-- **The slope of the step of births costs nothing.** The allowed bordisms with a birth slope
include locally in all allowed ones. -/
theorem isLocal_birthStepSlope (j : ℕ) :
    Local.IsLocal (Local.Sub.homOfLE (criticalSub_mono
      fun J (h : J.IsAllowed (j + 1) ∧ J.IsBirthSlope j) ↦ h.1 :
        criticalSub (fun J : CriticalData (n + 1) ↦ J.IsAllowed (j + 1) ∧ J.IsBirthSlope j) ≤
          criticalSub fun J : CriticalData (n + 1) ↦ J.IsAllowed (j + 1))) :=
  Local.isLocal_of_levelwise (isWeakEquivalence_birthStepSlope j)

end CobordismGeneral.Generation
