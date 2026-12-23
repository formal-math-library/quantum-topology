import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseCentre
import Canon.CobordismGeneral.Generation.Proofs.Forms.MorseCentreData
import Canon.CobordismGeneral.Generation.Proofs.Steps.MorseAttached

/-!
# The step of Morse points has one new point in each member

In a family with a Morse form of index `k` the centres form a continuous section and their data are
not old, so the bordisms which are one allowed part of the step of index `k` have one new point in
each member.

## Main results

* `CobordismGeneral.Generation.isCentredStep_morseStep`.
-/

open Canon Canon.Bordism CobordismLow

noncomputable section

namespace CobordismGeneral.Generation

variable {n k : ℕ}

/-- **The step of Morse points of index `k` has one new point in each member.** -/
theorem isCentredStep_morseStep (hk : k ≤ n + 1) :
    IsCentredStep (isPointProperty_isCriticalIn (isOpenCondition_isInFiltration (n := n) k))
      (morseStepSub (isPartProperty_morseStep (n := n) (k := k))) :=
  isCentredStep_morseStepSub _ (fun _ hF e s he ↦ exists_centre_morseFormPart hk hF e s he)
    fun σ hF p hp h₀ ↦ by
      obtain ⟨c, hc, hcrit⟩ := (isCentre_iff_exists_frameChart σ p).1 hp
      exact not_isInFiltration_morseFormPart hk hF p c hc hcrit (h₀ c hc hcrit)

end CobordismGeneral.Generation
