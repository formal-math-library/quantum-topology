import Canon.CobordismLow.DimensionTwo.Proofs.Framed.StepParts
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.StepSlope
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Step
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Normal.FoldNeighbourhood

/-!
# The class of the step of saddles

At the step of saddles the allowed parts have minima and saddles with a cone slope as critical
data, and have only minima or a concave fold form of sign one.  The bordisms which are one such
part contain those with minima and include locally in those with saddles.

## Main definitions

* `CobordismLow.Sites.saddleFormPart`: the parts with a concave fold form of sign one.
* `CobordismLow.Sites.saddleStepSub`: the bordisms which are one allowed part.

## Main results

* `CobordismLow.Sites.isPartProperty_saddleStep`.
* `CobordismLow.Sites.minimumSub_le_saddleStepSub`, `saddleStepSub_le_saddleSub`.
* `CobordismLow.Sites.isLocal_saddleStepSub`: the step of saddles.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed

noncomputable section

namespace CobordismLow.Sites

open Opens (fieldBord value)
open CobordismLow.DimensionTwo.Generation (minimumSub saddleSub)

/-- The parts with a concave fold form of sign one. -/
def saddleFormPart : Tower.PartProperty labelType :=
  fun _ _ _ σ W ↦ IsFoldForm 1 IsConcave σ.family.total W

/-- Concavity is the sign of the second derivative. -/
theorem isConcave_iff (f : ℝ → ℝ) : IsConcave f ↔ ∀ X, 0 < -1 * iteratedDeriv 2 f X :=
  forall_congr' fun X ↦ by rw [neg_one_mul, neg_pos]

/-- Having a concave fold form is a property of parts. -/
theorem isPartProperty_saddleFormPart : Tower.IsPartProperty saddleFormPart where
  piece hτ _ h := IsFoldForm.piece h hτ
  window hw _ _ h _ hK hKW :=
    IsFoldForm.exists_window (Or.inl rfl) isConcave_iff hw _ h hK hKW

/-- A concave fold form passes to smaller open sets. -/
theorem saddleFormPart_mono {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure labelType) m k a) (W W' : Set (Point 2 a.len))
    (hW' : IsOpen W') (hle : W' ⊆ W) (h : saddleFormPart σ W) : saddleFormPart σ W' :=
  IsFoldForm.restrict h hW' (inter_subset_left.trans hle)

/-- A concave fold form on a set containing the family is one on everything. -/
theorem saddleFormPart_univ {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure labelType) m k a) (W : Set (Point 2 a.len))
    (hW : σ.family.total ⊆ W) (h : saddleFormPart σ W) : saddleFormPart σ univ :=
  IsFoldForm.restrict h isOpen_univ (inter_subset_right.trans hW)

/-- The allowed parts at the step of saddles. -/
theorem isPartProperty_saddleStep :
    Tower.IsPartProperty (stepPart (fun J ↦ (J.IsMinimum ∨ J.IsSaddle) ∧ J.IsSaddleStepSlope)
      CriticalData.IsMinimum saddleFormPart) :=
  isPartProperty_stepPart isOpenCondition_saddleStep isOpenCondition_isMinimum
    isPartProperty_saddleFormPart saddleFormPart_mono

/-- The bordisms which are one allowed part at the step of saddles. -/
abbrev saddleStepSub : Local.Sub (fieldBord labelType) :=
  Tower.singleSub isPartProperty_saddleStep

/-- Bordisms with minima are one allowed part. -/
theorem minimumSub_le_saddleStepSub : minimumSub ≤ saddleStepSub :=
  criticalSub_le_singleSub _ fun _ h ↦
    ⟨Or.inl h, fun h' ↦ absurd (Or.inl h') (IsMinimum.not_saddle_or_birth h)⟩

/-- One allowed part has minima and saddles only. -/
theorem saddleStepSub_le_saddleSub : saddleStepSub ≤ saddleSub :=
  (singleSub_le_criticalSub _).trans (criticalSub_mono fun _ ↦ And.left)

/-- **The step of saddles.** Bordisms which are one allowed part include locally in those with
saddles. -/
theorem isLocal_saddleStepSub :
    Local.IsLocal (Local.Sub.homOfLE saddleStepSub_le_saddleSub) := by
  refine DimensionTwo.Generation.isLocal_singleSub_le_criticalSub _ isOpenCondition_saddleStep
    isCriticalIn_of_stepPart (fun y hy e he ↦ exists_stepPart_nhds isOpenCondition_isMinimum
      (fun y hy e he h₀ ↦ ?_) y hy e he) (criticalSub_mono fun _ ↦ And.left)
    isLocal_saddleStepSlope _
  simp only [IsCriticalIn, not_forall] at h₀
  obtain ⟨c, hc, hcrit, hnot⟩ := h₀
  have hmin : IsKernelDetermined CriticalData.IsMinimum :=
    isOpenCondition_isMinimum.isKernelDetermined
  obtain ⟨X, c₀, -, hpX, -, -, -, hind⟩ :=
    exists_frameCharts y ⟨(e, stdSimplex.vertex 0), he⟩
  have hsaddle : ∀ c', IsFrameChart (fibre y.family.total (stdSimplex.vertex 0)) e
      (value y ⟨_, he⟩).1 c' → fderiv ℝ (fun ξ ↦ (c' ξ).2 1) 0 = 0 →
        (criticalData c' (value y ⟨_, he⟩).2).det < 0 ∧
          0 < (criticalData c' (value y ⟨_, he⟩).2).slopeForm := fun c' hc' hcrit' ↦ by
    obtain ⟨hQ, hR⟩ := hy ⟨_, he⟩ c' hc' hcrit'
    have hnot₀ := fun h ↦ hnot ((hind ⟨_, hpX⟩ c hc hcrit hmin).2 h)
    have hsad := hQ.resolve_left ((hind ⟨_, hpX⟩ c' hc' hcrit' hmin.not).2 hnot₀)
    exact ⟨hsad.1, (hR hsad).1⟩
  obtain ⟨W, hW, heW, -, hform⟩ :=
    exists_isFoldForm_isConcave_nhds y ⟨_, he⟩ hc hcrit hsaddle isOpen_univ trivial
  exact ⟨W, hW, heW, hform⟩

end CobordismLow.Sites
