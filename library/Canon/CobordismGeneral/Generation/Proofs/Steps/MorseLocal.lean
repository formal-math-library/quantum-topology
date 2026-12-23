import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseData
import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseExistence
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Steps
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseAttached

/-!
# The step of Morse points includes locally in its middle

A point of the step whose data are not old is a Morse point of its index with the slope of the
step, so it has a neighbourhood with the Morse form.  As the slope costs nothing, the bordisms
which are one allowed part of the step include locally in those of the middle of the step.

## Main results

* `CobordismGeneral.Generation.isLocal_morseStepSub`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismGeneral.Generation

open CobordismLow
open Local (Sub IsLocal)

variable {n k : ℕ} (hG : Tower.IsPartProperty
  (stepPart (IsMorseStepData k : CriticalData (n + 1) → Prop) (CriticalData.IsInFiltration k)
    (morseFormPart n k)))

/-- **The Morse step includes locally in its middle.** -/
theorem isLocal_morseStepSub : IsLocal (Sub.homOfLE (morseStepSub_le_beforeBirths hG)) :=
  isLocal_singleSub_stepPart (isOpenCondition_morseStep k) (isOpenCondition_isInFiltration k)
    hG (fun y hy e he h₀ ↦ by
      obtain ⟨hcrit, hdata⟩ := exists_critical_and_isSignedData (k := k) (σ := y) (p := ⟨_, he⟩)
        (fun c hc hc' ↦ ⟨(hy _ c hc hc').1, Or.inr (hy _ c hc hc').2⟩) h₀
      obtain ⟨W, hW, hmem, -, hform⟩ :=
        exists_isMorseForm_nhds y ⟨_, he⟩ hcrit hdata isOpen_univ (mem_univ _)
      exact ⟨W, hW, hmem, hform⟩)
    (criticalSub_mono fun _ h ↦ h.1) (isLocal_morseStepSlope k)

end CobordismGeneral.Generation
