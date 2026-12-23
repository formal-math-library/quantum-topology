import Canon.CobordismProgram.Noncompact.Proofs.Positive.Smoothing
import Canon.CobordismProgram.Noncompact.Proofs.Positive.Turn
import Canon.CobordismProgram.Noncompact.Proofs.Positive.BirthStage

/-!
# Rising surfaces have minima, saddles and births of indices zero and one only

A rising family of labelled surfaces with such data over the boundary deforms through rising ones,
keeping such data there, to one with such data at all critical points.  So the bordisms with
these data include locally in the rising ones.

## Main results

* `CobordismProgram.Noncompact.exists_deformation_birth`.
* `CobordismProgram.Noncompact.isLocal_birthSub_risingSub`.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism HigherCat
open CobordismLow
open CobordismLow.DimensionTwo.Framed
open CobordismLow.Generic (atParam)
open CobordismLow.Opens (fieldBord)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Noncompact

variable {m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}

/-- Adapted labels give minima, saddles and births of indices zero and one. -/
theorem hasCriticalPointsIn_isBirthData {x : StructuredFamily (fieldStructure labelType) m k b}
    (h : HasCriticalPointsIn IsLabelled x) : HasCriticalPointsIn IsBirthData x := by
  intro p c hc hcr
  have hl := h p c hc hcr
  rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hl ⊢
  exact isBirthData_of_isLabelled (chartJet_fst_symm hc.contDiffAt_snd _) hl

/-- **The deformation.** A rising family with minima, saddles and births of indices zero and one
over the boundary deforms through rising families, keeping these data there, to one with such
data only. -/
theorem exists_deformation_birth (x : StructuredFamily (fieldStructure labelType) m k b)
    (hx : IsRising x.family)
    (hbd : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) →
      HasCriticalPointsIn IsBirthData (atParam x s)) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
      G.KeepsOver (fun z ↦ IsRising z.family) univ ∧
      G.KeepsOver (HasCriticalPointsIn IsBirthData) {s | ∃ i, s i = 0} ∧
      HasCriticalPointsIn IsBirthData y := by
  have hclosed : IsClosed {s : TopologicalSimplex b.len | ∃ i, s i = 0} :=
    isClosed_setOf_exists_eq_zero (ι := Fin (b.len + 1))
  obtain ⟨x₁, G₁, -, -, hfam₁, hb₁, hl₁⟩ := exists_adaptedLabels x hclosed hbd
  have hr₁ := keepsOver_isRising_of_family hx hfam₁
  have hx₁ : IsRising x₁.family :=
    (isRising_iff_atParam x₁).2 fun s ↦ atParam_of_keepsOver hr₁ (mem_univ s)
  obtain ⟨x₂, G₂, hfam₂, hb₂, N, hext⟩ := exists_labelledExtension x₁ hclosed hl₁
  have hr₂ := keepsOver_isRising_of_family hx₁ hfam₂
  obtain ⟨y, G₃, hr₃, hb₃, hy⟩ := exists_labelledDeformation
    ((isRising_iff_atParam x₂).2 fun s ↦ atParam_of_keepsOver hr₂ (mem_univ s)) hext
    fun s hs ↦ atParam_of_keepsOver hb₂ hs
  obtain ⟨K₁, hK₁⟩ := Tower.exists_concatenation G₁ G₂
  obtain ⟨K₂, hK₂⟩ := Tower.exists_concatenation K₁ G₃
  exact ⟨y, K₂, hK₂ _ _ (hK₁ _ _ hr₁ hr₂) hr₃,
    hK₂ _ _ (hK₁ _ _ hb₁ fun s hs r ↦ hasCriticalPointsIn_isBirthData (hb₂ s hs r))
      (fun s hs r ↦ hasCriticalPointsIn_isBirthData (hb₃ s hs r)),
    hasCriticalPointsIn_isBirthData hy⟩

/-- **Minima, saddles and births of indices zero and one are all that rising surfaces need.** -/
theorem isLocal_birthSub_risingSub : Local.IsLocal (Local.Sub.homOfLE birthSub_le_risingSub) :=
  isLocal_homOfLE_birthSub_risingSub_of_deformations exists_deformation_birth

end CobordismProgram.Noncompact
