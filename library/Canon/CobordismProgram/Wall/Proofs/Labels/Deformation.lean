import Canon.CobordismProgram.Wall.Proofs.Labels.Cells
import Canon.CobordismProgram.Wall.Proofs.Labels.Positioned
import Canon.CobordismProgram.Wall.Proofs.Labels.Selection
import Canon.CobordismProgram.Wall.Proofs.Labels.Thinning

/-!
# A family with a wall deforms until the labels of the wall are completed

The deformation of labelled families into completed ones is made on the wall and carried to the
family.  A family with a wall whose data over the boundary are completed deforms, through families
with a wall and keeping such data over the boundary, first to small clusters of critical points on
the wall, then to coordinates on the wall with the boundary in position, then by the Euclidean
core to adapted data on the wall, and last, by a change of labels alone, to completed ones.

## Main results

* `CobordismProgram.Wall.exists_deformation_completedWall`: the deformation.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismGeneral (labelType)
open CobordismGeneral.FramedFunctions (IsCompletedData PairLabel labelCovector
  labelCovector_covectorLabel isAdaptedData_ofJet_iff isClosed_setOf_exists_eq_zero
  isOpenCondition_isCompletedData Euclidean.core)
open CobordismLow.Generic (atParam)
open CobordismLow.Tower (Deformation)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Wall

variable {n m : ℕ} {k : Fin (n + 2) → ℕ} {b : SimplexCategory}

/-- **Completing the labels of a wall.** A family with a wall whose data over the boundary of the
simplex of parameters are completed deforms through families with a wall, keeping such data over
the boundary, to one with completed data on its wall. -/
theorem exists_deformation_completedWall
    {x : StructuredFamily (fieldStructure (labelType (n + 2) (PairLabel n))) m k b}
    (hx : IsWalled x)
    (hbd : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) →
      IsWallDataIn IsCompletedData (atParam x s)) :
    ∃ (y : StructuredFamily (fieldStructure (labelType (n + 2) (PairLabel n))) m k b)
      (G : Deformation x y), G.KeepsOver IsWalled univ ∧
        G.KeepsOver (IsWallDataIn IsCompletedData) {s | ∃ i, s i = 0} ∧
        IsWallDataIn IsCompletedData y := by
  obtain ⟨x₁, G₁, hx₁, hwall₁, hdata₁, hclus⟩ := exists_deformation_clusteredWall
    (fun z hz w hw hker ↦ left_ne_zero_of_mul
      (((isAdaptedData_ofJet_iff z).1 hz.isAdaptedData).2 w hw hker).ne') hx hbd
  obtain ⟨y₁, hy₁, G₂, N, W, ξ, hwall₂, hdata₂, hN, hξ, hpos, hsep⟩ :=
    exists_positioned_of_clustered labelCovector.continuous isOpenCondition_isCompletedData
      (fun z hz ↦ (isAdaptedData_ofJet_iff z).1 hz.isAdaptedData) hx₁
      (fun s hs ↦ G₁.member_one s ▸ hdata₁ s hs 1) hclus
  obtain ⟨y₂, hy₂, G₃, hfix₃, hwall₃, hadapted⟩ := exists_deformation_adapted
    (Euclidean.core (n + 1)) labelCovector_covectorLabel hy₁ hN hξ hpos hsep
  have hbd₁ : ∀ s : TopologicalSimplex b.len, (∃ i, s i = 0) →
      IsWallDataIn IsCompletedData (atParam y₁ s) := fun s hs ↦
    G₂.member_one s ▸ hdata₂ s hs 1
  obtain ⟨z, G₄, hfix₄, hwall₄, hz⟩ := exists_completedWall y₂ ⟨hy₂, hadapted⟩
    (isClosed_setOf_exists_eq_zero _) fun s hs ↦ by
      rw [hfix₃.atParam_eq hs]
      exact hbd₁ s hs
  obtain ⟨G₅, hG₅⟩ := CobordismLow.Tower.exists_concatenation G₃ G₄
  obtain ⟨G₆, hG₆⟩ := CobordismLow.Tower.exists_concatenation G₂ G₅
  obtain ⟨G, hG⟩ := CobordismLow.Tower.exists_concatenation G₁ G₆
  exact ⟨z, G, hG _ _ hwall₁ (hG₆ _ _ hwall₂ (hG₅ _ _ hwall₃ hwall₄)),
    hG _ _ hdata₁ (hG₆ _ _ hdata₂ (hG₅ _ _ (hfix₃.keepsOver hbd₁)
      (hfix₄.keepsOver fun s hs ↦ hfix₃.atParam_eq hs ▸ hbd₁ s hs))), hz⟩

end CobordismProgram.Wall

end
