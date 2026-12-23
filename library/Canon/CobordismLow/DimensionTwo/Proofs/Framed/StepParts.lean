import Canon.CobordismLow.DimensionTwo.Proofs.Framed.CriticalOpen
import Canon.CobordismLow.DimensionTwo.Proofs.Small.Gamma
import Canon.CobordismLow.DimensionTwo.Proofs.Small.SiteParts

/-!
# Parts allowed at a step of the filtration

At a step new critical data are allowed on top of old ones.  A part of a labelled bordism is then
allowed when its critical data are in the new class and they are all old or the part has the new
form.  So the bordisms with old data only are single allowed parts, these have their data in the
new class, and a point has an allowed neighbourhood when it is old or has one with the form.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.stepPart Q Q₀ Φ`: the allowed parts.

## Main results

* `CobordismLow.DimensionTwo.Framed.isPartProperty_stepPart`.
* `CobordismLow.DimensionTwo.Framed.criticalSub_le_singleSub`, `singleSub_le_criticalSub`.
* `CobordismLow.DimensionTwo.Framed.isCriticalIn_of_stepPart`, `exists_stepPart_nhds`: the
  hypotheses of `Generation.isLocal_singleSub_le_criticalSub`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

open Opens (fieldBord)

/-- The parts allowed at a step: critical data in `Q`, and all in `Q₀` or the part has a form. -/
abbrev stepPart (Q Q₀ : CriticalData → Prop) (Φ : Tower.PartProperty labelType) :
    Tower.PartProperty labelType :=
  Tower.siteParts (IsCriticalIn Q) (IsCriticalIn Q₀) Φ

variable {Q Q₀ : CriticalData → Prop} {Φ : Tower.PartProperty labelType}
  (hQ : IsOpenCondition Q) (hQ₀ : IsOpenCondition Q₀) (hΦ : Tower.IsPartProperty Φ)
  (hΦmono : ∀ {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure labelType) m k a) (W W' : Set (Point 2 a.len)),
      IsOpen W' → W' ⊆ W → Φ σ W → Φ σ W')

include hQ hQ₀ hΦ hΦmono in
/-- The allowed parts form a property of parts. -/
theorem isPartProperty_stepPart : Tower.IsPartProperty (stepPart Q Q₀ Φ) :=
  Tower.IsPartProperty.siteParts (isPointProperty_isCriticalIn hQ)
    (isPointProperty_isCriticalIn hQ₀) hΦ hΦmono

/-- Bordisms with old data only are single allowed parts. -/
theorem criticalSub_le_singleSub (hG : Tower.IsPartProperty (stepPart Q Q₀ Φ))
    (hle : ∀ J, Q₀ J → Q J) : criticalSub Q₀ ≤ Tower.singleSub hG :=
  fun _ _ _ h ↦ ⟨IsLocallyConstant.const _, fun _ ↦ univ, fun _ ↦ isOpen_univ, fun _ ↦
    ⟨mem_univ _, fun p _ c hc hcrit ↦ hle _ (h p c hc hcrit), Or.inl fun p _ ↦ h p⟩⟩

/-- Single allowed parts have their data in the new class. -/
theorem singleSub_le_criticalSub (hG : Tower.IsPartProperty (stepPart Q Q₀ Φ)) :
    Tower.singleSub hG ≤ criticalSub Q := by
  rintro _ _ σ ⟨-, W, -, hW⟩ p
  exact (hW p).2.1 p (hW p).1

/-- The points of an allowed part have their data in the new class. -/
theorem isCriticalIn_of_stepPart {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure labelType) m k a) (W : Set (Point 2 a.len))
    (_ : IsOpen W) (h : stepPart Q Q₀ Φ σ W) (p : σ.family.total) (hp : p.1 ∈ W) :
    IsCriticalIn Q σ p :=
  h.1 p hp

include hQ₀ in
/-- When each point of a bordism at one parameter whose data are not old has a neighbourhood with
the form, each of its points has an allowed neighbourhood. -/
theorem exists_stepPart_nhds
    (hforms : ∀ {m : ℕ} {k : Fin 2 → ℕ}
      (y : StructuredFamily (fieldStructure labelType) m k ⦋0⦌), (∀ p, IsCriticalIn Q y p) →
      ∀ (e : Bordism.Ambient 2) (he : (e, stdSimplex.vertex 0) ∈ y.family.total),
        ¬ IsCriticalIn Q₀ y ⟨_, he⟩ →
          ∃ W : Set (Point 2 0), IsOpen W ∧ (e, stdSimplex.vertex 0) ∈ W ∧ Φ y W)
    {m : ℕ} {k : Fin 2 → ℕ} (y : StructuredFamily (fieldStructure labelType) m k ⦋0⦌)
    (hy : ∀ p, IsCriticalIn Q y p) (e : Bordism.Ambient 2)
    (he : (e, stdSimplex.vertex 0) ∈ y.family.total) :
    ∃ W : Set (Point 2 0), IsOpen W ∧ (e, stdSimplex.vertex 0) ∈ W ∧ stepPart Q Q₀ Φ y W :=
  Tower.exists_siteParts_nhds (isPointProperty_isCriticalIn hQ₀) y hy e he (hforms y hy e he)

end CobordismLow.DimensionTwo.Framed
