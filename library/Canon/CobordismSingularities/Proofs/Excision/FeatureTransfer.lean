import Canon.CobordismSingularities.Proofs.Excision.LinkedClasses
import Canon.CobordismSingularities.Proofs.Excision.ThinNarrow

/-!
# Features of members and maps of values

What a feature of a member needs for linked thinness only involves its points and the linkage, so
passes to preimages along maps of values.  The coordinates of the feature may be as many as one
wishes.

## Main results

* `CobordismSingularities.Excision.RespectsLinkage.valuePreimage`.
* `CobordismSingularities.Excision.exists_isChartBound_ge`.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (value mapValue)
open CobordismLow.Generic (IsChartBound)
open CobordismLow.Tower (PartProperty)
open scoped Simplicial

noncomputable section

namespace CobordismSingularities.Excision

variable {n m : ℕ} {K : Fin n → ℕ} {D E : FieldType n}

/-- A feature respects the preimage of a linkage when on the member with mapped values it
respects the linkage. -/
theorem RespectsLinkage.valuePreimage {v : C(D.Value, E.Value)} {R : Linkage E}
    {y : StructuredFamily (fieldStructure D) m K ⦋0⦌} {F : Type*} {φ : Ambient n → F}
    {hv : ∀ p : y.family.total, E.IsAdmissible
      (verticalTangent y.family.total p.1) (v (value y p))}
    (h : RespectsLinkage R (mapValue v y hv) φ) :
    RespectsLinkage (linkagePreimage v R) y φ :=
  fun e e' he he' ht hR ↦ h e e' he he' ht hR

/-- As many coordinates as one wishes suffice for a family. -/
theorem exists_isChartBound_ge {a : SimplexCategory} (σ : BordismFamily n m K a.len) (N₀ : ℕ) :
    ∃ N, N₀ ≤ N ∧ IsChartBound σ N := by
  obtain ⟨N, hN⟩ := σ.isBordismFamily_total.exists_chart_le
  choose M hM using fun β ↦ (σ.isBordismFamily β).exists_chart_le
  have h : N ≤ N₀ + N + Finset.univ.sup M := by omega
  exact ⟨N₀ + N + Finset.univ.sup M, by omega, (hN _ h).1, fun β ↦
    ((hM β) _ ((Finset.le_sup (Finset.mem_univ β)).trans (Nat.le_add_left _ _))).2, (hN _ h).2⟩

end CobordismSingularities.Excision
