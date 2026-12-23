import Canon.CobordismLow.DimensionTwo.Proofs.Framed.FixedDeformation
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Lifting
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.OpenClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.OrbitStage
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.SmoothingStep
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.TieStep
import Canon.CobordismLow.DimensionTwo.Proofs.LipsStage.Stage
import Canon.CobordismLow.DimensionTwo.Proofs.SheetStep.Stage
import Canon.Lemmas.CobordismLow.Generic.SimplexBoundary

/-!
# Families deform to families of framed functions

A family of labelled surfaces whose members over the boundary of the simplex have framed critical
points deforms, keeping them so, to one all of whose critical points are framed.  The frame is
first made smooth and tied to the tangent planes near the critical points; then the family is made
valid along the orbits of the second vector, the births are made positive, and the sheets of the
critical points are framed one box after another, all fixing the boundary.  So the labelled
surfaces with framed critical points present all framed surfaces.

## Main results

* `CobordismLow.DimensionTwo.Framed.exists_deformation_isOrbitValidOver_boundary`.
* `CobordismLow.DimensionTwo.Framed.exists_deformation_isFramed`.
* `CobordismLow.DimensionTwo.Framed.isLocal_framedSub_forgetLabels`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism
open CobordismLow.Generic (atParam)

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}

/-- **Position over the boundary.** A family with framed members over the boundary deforms,
keeping them framed, to one whose frame extends smoothly and is valid along orbits there. -/
theorem exists_deformation_isOrbitValidOver_boundary
    (x : StructuredFamily (fieldStructure labelType) m k b)
    (hx : ∀ s, (∃ i, s i = 0) → HasCriticalPointsIn CriticalData.IsFramed (atParam x s)) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
      G.KeepsOver (HasCriticalPointsIn CriticalData.IsFramed) {s | ∃ i, s i = 0} ∧
      ∃ N, IsOrbitValidOver y N {s | ∃ i, s i = 0} := by
  obtain ⟨x₁, G₁, hG₁, N, hN⟩ := exists_smoothing_step isOpenCondition_isFramed x
    isClosed_setOf_exists_eq_zero hx
  have hx₁ : ∀ s, (∃ i, s i = 0) → HasCriticalPointsIn CriticalData.IsFramed (atParam x₁ s) :=
    fun s hs ↦ G₁.member_one s ▸ hG₁ s hs 1
  obtain ⟨x₂, G₂, hG₂, hv⟩ := exists_tieStep hN isClosed_setOf_exists_eq_zero hx₁
  obtain ⟨G, hG⟩ := Tower.exists_concatenation G₁ G₂
  exact ⟨x₂, G, hG _ _ hG₁ (fun s hs ↦ hG₂ CriticalData.IsFramed s (hx₁ s hs)), N, hv⟩

/-- **Families deform to framed ones.** A family with framed members over the boundary deforms,
keeping them framed, to one with framed critical points. -/
theorem exists_deformation_isFramed
    (x : StructuredFamily (fieldStructure labelType) m k b)
    (hx : ∀ s, (∃ i, s i = 0) → HasCriticalPointsIn CriticalData.IsFramed (atParam x s)) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
      G.KeepsOver (HasCriticalPointsIn CriticalData.IsFramed) {s | ∃ i, s i = 0} ∧
      HasCriticalPointsIn CriticalData.IsFramed y := by
  obtain ⟨x₁, G₁, hG₁, N, hN⟩ := exists_deformation_isOrbitValidOver_boundary x hx
  have hx₁ : ∀ s, (∃ i, s i = 0) → HasCriticalPointsIn CriticalData.IsFramed (atParam x₁ s) :=
    fun s hs ↦ G₁.member_one s ▸ hG₁ s hs 1
  obtain ⟨x₂, G₂, hG₂, hN₂⟩ := exists_orbitStage x₁ hN
  obtain ⟨x₃, G₃, hG₃, N₃, hN₃, hzero⟩ :=
    exists_lipsStage hN₂ fun s hs ↦ hG₂.atParam_eq hs ▸ hx₁ s hs
  obtain ⟨H, hH⟩ := Tower.exists_concatenation_fixesOver G₂ G₃ hG₂ hG₃
  obtain ⟨y, G₄, hG₄, hy⟩ := exists_sheetStage hN₃ (fun s hs ↦ hH.atParam_eq hs ▸ hx₁ s hs) hzero
  obtain ⟨H', hH'⟩ := Tower.exists_concatenation_fixesOver H G₄ hH hG₄
  obtain ⟨G, hG⟩ := Tower.exists_concatenation G₁ H'
  exact ⟨y, G, hG _ _ hG₁ (hH'.keepsOver hx₁), hy⟩

/-- **Labelled surfaces with framed critical points present all framed surfaces.** Forgetting
their labels is a local equivalence. -/
theorem isLocal_framedSub_forgetLabels : Local.IsLocal (framedSub.ι ≫ forgetLabels) :=
  isLocal_criticalSub_forgetLabels fun {_ l} x hx ↦
    exists_deformation_isFramed (b := ⦋l⦌)
      (x : StructuredFamily (fieldStructure labelType) _ _ _) hx

end CobordismLow.DimensionTwo.Framed
