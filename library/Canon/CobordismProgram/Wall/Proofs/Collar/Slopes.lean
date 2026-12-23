import Canon.CobordismGeneral.Generation.Proofs.Slopes.Steps
import Canon.CobordismProgram.Wall.Proofs.Collar.SlopeMove
import Canon.CobordismProgram.Wall.Proofs.Relative.SplitSlopes
import Canon.CobordismProgram.Wall.Proofs.Relative.StepLocal

/-!
# The slopes of the steps along the wall cost nothing among collared bordisms

Among collared bordisms the data of a step along the wall include locally in the data without the
slope: those of the middle for Morse points, those allowed after the step for births.

## Main results

* `CobordismProgram.Collar.isLocal_wallMorseData`, `isLocal_wallBirthData`.
-/

open CategoryTheory Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Local (Sub IsLocal)
open CobordismGeneral (CriticalData IsOpenCondition)
open CobordismGeneral.Generation (Coord isOpenCondition_morseStep isOpenCondition_birthStep
  isOpenCondition_isBeforeBirths isOpenCondition_isInFiltration)

noncomputable section

namespace CobordismProgram.Collar

/-- **The slope of the step of Morse points costs nothing along collars.** -/
theorem isLocal_wallMorseData (n k : ℕ) :
    IsLocal (Sub.homOfLE (Relative.wallMorseData_le (n := n) (C := collarSub n) k)) :=
  isLocal_wallSlope_and (fun _ h ↦ h.isAllowed) (isOpenCondition_isBeforeBirths k)
    (isOpenCondition_morseStep k)
    (fun J T ↦
      ⟨fun h ↦ CriticalData.IsBeforeBirths.congr (J := { J with slope := T }) rfl rfl
        (fun _ _ ↦ rfl) h,
      fun h ↦ CriticalData.IsBeforeBirths.congr (J := J) rfl rfl (fun _ _ ↦ rfl) h⟩)
    (fun J _ _ h ↦ CobordismGeneral.Generation.isMorseSlope_congr J h)
    (fun J ↦ CobordismGeneral.Generation.convex_isMorseSlope_linear J k)
    (fun _ hJ hs hb ↦ Relative.exists_flat_isMorseSlope hJ hs hb) _

/-- **The slope of the step of births costs nothing along collars.** -/
theorem isLocal_wallBirthData {j : ℕ} (p : Fin (j + 2)) :
    IsLocal (Sub.homOfLE (Relative.wallBirthData_le (p := p) (C := collarSub (j + 1)))) := by
  have e : ∀ J : CriticalData (j + 1 + 1),
      CriticalData.IsInFiltration ((p : ℕ) + 2) J ↔ J.IsAllowed ((p : ℕ) + 1) :=
    fun J ↦ J.isInFiltration_succ
  have h := isLocal_wallSlope_and (n := j + 1)
    (Q := fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1))
    (R := fun J ↦ J.IsBirthSlope (p : ℕ)) (fun _ h ↦ h)
    (CobordismGeneral.Generation.isOpenCondition_isAllowed ((p : ℕ) + 1))
    (isOpenCondition_birthStep (p : ℕ))
    (fun J T ↦ ⟨fun h ↦ CriticalData.IsAllowed.congr (J := { J with slope := T }) rfl rfl
        (fun _ _ ↦ rfl) h,
      fun h ↦ CriticalData.IsAllowed.congr (J := J) rfl rfl (fun _ _ ↦ rfl) h⟩)
    (fun J _ _ h ↦ CobordismGeneral.Generation.isBirthSlope_congr J h)
    (fun J ↦ CobordismGeneral.Generation.convex_isBirthSlope_linear J _)
    (fun _ hJ hs hb ↦ Relative.exists_flat_isBirthSlope hJ hs hb)
    (fun _ _ z hz ↦ ⟨Relative.wallCriticalSub_mono _ _ (fun _ hJ ↦ hJ.1) z hz.1, hz.2⟩)
  have heq : Sub.inter (Relative.wallCriticalSub (n := j + 1)
      (CobordismGeneral.Generation.isOpenCondition_isAllowed ((p : ℕ) + 1)))
        (collarSub (j + 1)) = Relative.wallOld (j + 1) ((p : ℕ) + 2) (collarSub (j + 1)) :=
    le_antisymm
      (fun _ _ z hz ↦ ⟨Relative.wallCriticalSub_mono _ _ (fun J hJ ↦ (e J).2 hJ) z hz.1, hz.2⟩)
      fun _ _ z hz ↦ ⟨Relative.wallCriticalSub_mono _ _ (fun J hJ ↦ (e J).1 hJ) z hz.1, hz.2⟩
  have key : ∀ (A B : Sub (Opens.fieldBord (CobordismGeneral.labelType (j + 2))))
      (_ : A = B) {X : Sub (Opens.fieldBord (CobordismGeneral.labelType (j + 2)))}
      (hA : X ≤ A) (hB : X ≤ B), IsLocal (Sub.homOfLE hA) → IsLocal (Sub.homOfLE hB) := by
    rintro A _ rfl X hA hB h
    exact h
  exact key _ _ heq _ _ h

end CobordismProgram.Collar
