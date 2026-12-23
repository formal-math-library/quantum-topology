import Canon.CobordismSingularities.Proofs.Excision.Locality
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigSplit

/-!
# Adapted coordinates respect the linkage of structured configurations

Linked points of a structured configuration are copies of one point of a stratum, or a point on a
wall and the point of the stratum below it, so their adapted coordinates with squared radials are
equal and features which are functions of them respect the linkage.

## Main results

* `CobordismSingularities.Structured.Excision.IsConfig.respectsLinkage_coneLinkage`.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (squareCoord pointValue halfMember RespectsLinkage
  adapted_eq_of_foldedCoords)
open CobordismSingularities.Generic (adapted)
open scoped Simplicial

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k m : ℕ} {X : ConfigShape n k} {K : Fin n → ℕ}

/-- Linked points of a configuration have equal adapted coordinates with squared radials. -/
theorem IsConfig.adapted_eq_of_coneLinked {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (configType X)) m K a} (hσ : IsConfig σ) {d e : ℕ → ℝ}
    (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i) (hde : ∀ i ∈ Finset.Icc 1 k, d i ≤ e i)
    {p q : σ.family.total} (hR : (pointValue σ p, pointValue σ q) ∈ coneLinkage X) :
    adapted k d e (squareCoord n k p.1.1.1) = adapted k d e (squareCoord n k q.1.1.1) := by
  obtain ⟨j, i, hji, hpj, hqi, hwall, hcoord⟩ := hR
  obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 q.2
  exact adapted_eq_of_foldedCoords hd hde hji hwall hcoord
    (fun r hr ↦ (hσ β).support p hβ r (by rwa [(hσ β).tag hβ hpj]))
    (fun r hr ↦ (hσ γ).support q hγ r (by rwa [(hσ γ).tag hγ hqi]))

/-- **Features respect the linkage of configurations.** A feature of a configuration at a single
parameter which is decided by the time and the adapted coordinates takes one value at linked
points. -/
theorem IsConfig.respectsLinkage_coneLinkage
    {y : StructuredFamily (fieldStructure (configType X)) m K ⦋0⦌} (hy : IsConfig y)
    {E : Type*} {φ : Ambient n → E} {d e : ℕ → ℝ}
    (hd : ∀ i ∈ Finset.Icc 1 k, 0 < d i) (hde : ∀ i ∈ Finset.Icc 1 k, d i ≤ e i)
    (hφ : ∀ u ∈ halfMember y, ∀ u' ∈ halfMember y, u.2 = u'.2 →
      adapted k d e (squareCoord n k u.1) = adapted k d e (squareCoord n k u'.1) → φ u = φ u') :
    RespectsLinkage (coneLinkage X) y φ := fun u u' hu hu' ht hR ↦
  hφ u hu u' hu' ht (hy.adapted_eq_of_coneLinked hd hde (p := ⟨_, hu.1⟩) (q := ⟨_, hu'.1⟩) hR)

end CobordismSingularities.Structured.Excision
