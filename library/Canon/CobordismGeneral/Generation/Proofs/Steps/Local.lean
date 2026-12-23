import Canon.CobordismGeneral.Generation.Proofs.Steps.StepParts
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Step

/-!
# The locality of a step, in every dimension

At a step let every point whose data are not old have, at one parameter, a neighbourhood with the
form.  Then the bordisms which are one allowed part include locally in those with data in the
new condition, hence in every class in which these include locally.

## Main results

* `CobordismGeneral.Generation.isLocal_singleSub_stepPart`: the inclusions of a step.
* `CobordismGeneral.Generation.isCriticalIn_and_not_of_not`: the data at a point which is not old.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (value)

namespace CobordismGeneral.Generation

open CobordismLow
open Local (Sub IsLocal)

variable {n : ℕ} {Q Q₀ Q' : CriticalData (n + 1) → Prop}

/-- At a point whose data are not old there is a critical frame chart, and no critical frame chart
has old data when these read the cubic term only on the kernel. -/
theorem isCriticalIn_and_not_of_not (hker : IsKernelDetermined Q₀) {m : ℕ}
    {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a} {p : σ.family.total}
    (hQ : IsCriticalIn Q σ p) (h₀ : ¬ IsCriticalIn Q₀ σ p) :
    (∃ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c ∧
        fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) ∧
      IsCriticalIn (fun J ↦ Q J ∧ ¬ Q₀ J) σ p := by
  simp only [IsCriticalIn, not_forall] at h₀
  obtain ⟨c, hc, hcrit, hnot⟩ := h₀
  obtain ⟨X, c₀, -, hpX, -, -, -, hind⟩ := exists_frameCharts σ p
  refine ⟨⟨c, hc, hcrit⟩, fun c' hc' hcrit' ↦ ⟨hQ c' hc' hcrit', fun h ↦ ?_⟩⟩
  exact (hind ⟨p, hpX⟩ c' hc' hcrit' hker.not).2
    (fun h₁ ↦ hnot ((hind ⟨p, hpX⟩ c hc hcrit hker).2 h₁)) h

variable {Φ : Tower.PartProperty (labelType (n + 1))} (hQ : IsOpenCondition Q)
  (hQ₀ : IsOpenCondition Q₀) (hG : Tower.IsPartProperty (stepPart Q Q₀ Φ))
  (hforms : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ}
    (y : StructuredFamily (fieldStructure (labelType (n + 1))) m k ⦋0⦌),
    (∀ p, IsCriticalIn Q y p) →
    ∀ (e : Bordism.Ambient (n + 1)) (he : (e, stdSimplex.vertex 0) ∈ y.family.total),
      ¬ IsCriticalIn Q₀ y ⟨_, he⟩ →
        ∃ W : Set (Point (n + 1) 0), IsOpen W ∧ (e, stdSimplex.vertex 0) ∈ W ∧ Φ y W)

include hQ hQ₀ hforms in
/-- **The inclusions of a step.** Let each point whose data are not old have a neighbourhood with
the form and let the bordisms with data in `Q` include locally in those with data in `Q'`. Then
those which are one allowed part include locally in the latter. -/
theorem isLocal_singleSub_stepPart (hle : criticalSub Q ≤ criticalSub Q')
    (hslope : IsLocal (Sub.homOfLE hle)) :
    IsLocal (Sub.homOfLE ((singleSub_le_criticalSub hG).trans hle)) := by
  suffices ∀ h : Tower.singleSub hG ≤ criticalSub Q, IsLocal (Sub.homOfLE h) from
    (this (singleSub_le_criticalSub hG)).homOfLE_trans hslope
  rw [criticalSub_eq_pointSub hQ]
  intro h
  exact (Tower.isLocal_singleSub_le_narrowSub hG).homOfLE_trans
    (Tower.isLocal_narrowSub_pointSub hG (isPointProperty_isCriticalIn hQ)
      (fun σ W hW h p hp ↦ isCriticalIn_of_stepPart σ W hW h p hp)
      fun y hy e he ↦ exists_stepPart_nhds hQ₀ hforms y hy e he)

end CobordismGeneral.Generation
