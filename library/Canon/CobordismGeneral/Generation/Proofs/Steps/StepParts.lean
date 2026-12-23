import Canon.CobordismGeneral.Generation.Proofs.Classes.CriticalOpen
import Canon.CobordismGeneral.Generation.Proofs.Classes.FrameChart
import Canon.CobordismGeneral.Generation.Proofs.Steps.Centred

/-!
# Parts allowed at a step of the filtration, in every dimension

At a step new critical data are allowed on top of old ones, and a part is allowed when all its
data are old or it has the new form. A point whose data are not old is a centre. So the bordisms
which are one allowed part have one new point in each member as soon as the form has one centre in
each member, continuously, with data there which are not old.

## Main definitions

* `CobordismGeneral.Generation.stepPart Q Q₀ Φ`: the allowed parts.

## Main results

* `CobordismGeneral.Generation.isPartProperty_stepPart`.
* `CobordismGeneral.Generation.singleSub_le_criticalSub`.
* `CobordismGeneral.Generation.isCriticalIn_of_stepPart`, `exists_stepPart_nhds`: the hypotheses
  of the locality of a step.
* `CobordismGeneral.Generation.isCentre_iff_exists_frameChart`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat

noncomputable section

namespace CobordismGeneral.Generation

open CobordismLow
open Opens (fieldBord value)

variable {n m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}

/-- The parts allowed at a step: critical data in `Q`, and all in `Q₀` or the part has a form. -/
abbrev stepPart (Q Q₀ : CriticalData (n + 1) → Prop)
    (Φ : Tower.PartProperty (labelType (n + 1))) : Tower.PartProperty (labelType (n + 1)) :=
  Tower.siteParts (IsCriticalIn Q) (IsCriticalIn Q₀) Φ

/-- A centre is a point with a critical frame chart. -/
theorem isCentre_iff_exists_frameChart
    (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a) (p : σ.family.total) :
    IsCentre σ p.1.1 p.1.2 ↔
      ∃ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c ∧
        fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, hcrit⟩ ↦
    ⟨p.2, fun hs ↦ (forall_frameChart_iff_surjects σ p).2 hs c hc hcrit⟩⟩
  by_contra! hne
  exact h.2 ((forall_frameChart_iff_surjects σ p).1 hne)

/-- A point whose data miss a condition is a centre. -/
theorem isCentre_of_not_isCriticalIn {Q : CriticalData (n + 1) → Prop}
    {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a} {p : σ.family.total}
    (h : ¬ IsCriticalIn Q σ p) : IsCentre σ p.1.1 p.1.2 := by
  simp only [IsCriticalIn, not_forall] at h
  obtain ⟨c, hc, hcrit, -⟩ := h
  exact (isCentre_iff_exists_frameChart σ p).2 ⟨c, hc, hcrit⟩

variable {Q Q₀ : CriticalData (n + 1) → Prop} {Φ : Tower.PartProperty (labelType (n + 1))}
  (hQ : IsOpenCondition Q) (hQ₀ : IsOpenCondition Q₀) (hΦ : Tower.IsPartProperty Φ)
  (hΦmono : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a)
    (W W' : Set (Point (n + 1) a.len)), IsOpen W' → W' ⊆ W → Φ σ W → Φ σ W')

include hQ hQ₀ hΦ hΦmono in
/-- The allowed parts form a property of parts. -/
theorem isPartProperty_stepPart : Tower.IsPartProperty (stepPart Q Q₀ Φ) :=
  Tower.IsPartProperty.siteParts (isPointProperty_isCriticalIn hQ)
    (isPointProperty_isCriticalIn hQ₀) hΦ hΦmono

/-- Single allowed parts have their data in the new class. -/
theorem singleSub_le_criticalSub (hG : Tower.IsPartProperty (stepPart Q Q₀ Φ)) :
    Tower.singleSub hG ≤ criticalSub Q := by
  rintro _ _ σ ⟨-, W, -, hW⟩ p
  exact (hW p).2.1 p (hW p).1

/-- The points of an allowed part have their data in the new class. -/
theorem isCriticalIn_of_stepPart (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a)
    (W : Set (Point (n + 1) a.len)) (_ : IsOpen W) (h : stepPart Q Q₀ Φ σ W) (p : σ.family.total)
    (hp : p.1 ∈ W) : IsCriticalIn Q σ p :=
  h.1 p hp

include hQ₀ in
/-- When each point of a bordism at one parameter whose data are not old has a neighbourhood with
the form, each of its points has an allowed neighbourhood. -/
theorem exists_stepPart_nhds
    (hforms : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ}
      (y : StructuredFamily (fieldStructure (labelType (n + 1))) m k ⦋0⦌),
      (∀ p, IsCriticalIn Q y p) →
      ∀ (e : Bordism.Ambient (n + 1)) (he : (e, stdSimplex.vertex 0) ∈ y.family.total),
        ¬ IsCriticalIn Q₀ y ⟨_, he⟩ →
          ∃ W : Set (Point (n + 1) 0), IsOpen W ∧ (e, stdSimplex.vertex 0) ∈ W ∧ Φ y W)
    {m : ℕ} {k : Fin (n + 1) → ℕ}
    (y : StructuredFamily (fieldStructure (labelType (n + 1))) m k ⦋0⦌)
    (hy : ∀ p, IsCriticalIn Q y p) (e : Bordism.Ambient (n + 1))
    (he : (e, stdSimplex.vertex 0) ∈ y.family.total) :
    ∃ W : Set (Point (n + 1) 0), IsOpen W ∧ (e, stdSimplex.vertex 0) ∈ W ∧
      stepPart Q Q₀ Φ y W :=
  Tower.exists_siteParts_nhds (isPointProperty_isCriticalIn hQ₀) y hy e he (hforms y hy e he)

end CobordismGeneral.Generation
