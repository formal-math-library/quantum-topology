import Canon.CobordismLow.DimensionTwo.Proofs.Framed.StepParts
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Filtration
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Data
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Window

/-!
# The classes of the two steps of births

At a step of births the allowed parts have the data of the step, with the slope asked at the new
births, and have only the earlier data or the form of such a birth.  The bordisms which are one
such part contain the earlier class and lie in the class of the step; a bordism with the form on
all of it is one such part.

## Main definitions

* `CobordismLow.Sites.birthStepSub`, `secondStepSub`: the bordisms which are one allowed part at
  the steps of births of indices zero and one, and one and two.

## Main results

* `CobordismLow.Sites.isPartProperty_birthStep`, `isPartProperty_secondStep`.
* `CobordismLow.Sites.saddleSub_le_birthStepSub`, `maximumSub_le_secondStepSub`.
* `CobordismLow.Sites.birthStepSub_le_birthSub`, `secondStepSub_le_framedSub`.
* `CobordismLow.Sites.IsBirthForm.stepPart_birth`, `stepPart_second`: forms are allowed.
-/

open CategoryTheory Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed

noncomputable section

namespace CobordismLow.Sites

open Opens (fieldBord)
open CobordismLow.DimensionTwo.Generation (saddleSub birthSub maximumSub)

/-- The form of a birth passes to smaller open sets. -/
theorem isBirthForm_mono {ε : ℝ} {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure labelType) m k a) (W W' : Set (Point 2 a.len))
    (hW' : IsOpen W') (hle : W' ⊆ W) (h : IsBirthForm ε σ W) : IsBirthForm ε σ W' :=
  h.mono hW' hle

/-- The form of a birth on a set containing the family is one on everything. -/
theorem isBirthForm_univ {ε : ℝ} {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure labelType) m k a) (W : Set (Point 2 a.len))
    (hW : σ.family.total ⊆ W) (h : IsBirthForm ε σ W) : IsBirthForm ε σ univ :=
  h.restrict isOpen_univ (inter_subset_right.trans hW)

/-- The allowed parts at the step of births of indices zero and one. -/
theorem isPartProperty_birthStep :
    Tower.IsPartProperty (stepPart
      (fun J ↦ (J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne) ∧ J.IsBirthStepSlope)
      (fun J ↦ J.IsMinimum ∨ J.IsSaddle) (IsBirthForm 1)) :=
  isPartProperty_stepPart isOpenCondition_birthStep isOpenCondition_minimum_saddle
    (isPartProperty_isBirthForm (Or.inl rfl)) isBirthForm_mono

/-- The bordisms which are one allowed part at the step of births of indices zero and one. -/
abbrev birthStepSub : Local.Sub (fieldBord labelType) :=
  Tower.singleSub isPartProperty_birthStep

/-- Bordisms with minima and saddles are one allowed part. -/
theorem saddleSub_le_birthStepSub : saddleSub ≤ birthStepSub :=
  criticalSub_le_singleSub _ fun _ h ↦ ⟨h.imp_right Or.inl, fun hb ↦ h.elim
    (fun h ↦ absurd hb.1 h.2.ne') fun h ↦ absurd hb.1 h.1.ne⟩

/-- One allowed part has minima, saddles and births of indices zero and one only. -/
theorem birthStepSub_le_birthSub : birthStepSub ≤ birthSub :=
  (singleSub_le_criticalSub _).trans (criticalSub_mono fun _ ↦ And.left)

/-- The allowed parts at the step of births of indices one and two. -/
theorem isPartProperty_secondStep :
    Tower.IsPartProperty (stepPart (fun J ↦ J.IsFramed ∧ J.IsSecondStepSlope)
      (fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne ∨ J.IsMaximum) (IsBirthForm (-1))) :=
  isPartProperty_stepPart isOpenCondition_secondStep isOpenCondition_maximum
    (isPartProperty_isBirthForm (Or.inr rfl)) isBirthForm_mono

/-- The bordisms which are one allowed part at the step of births of indices one and two. -/
abbrev secondStepSub : Local.Sub (fieldBord labelType) :=
  Tower.singleSub isPartProperty_secondStep

/-- The data before the last step are framed and ask nothing of the slope. -/
theorem isFramed_and_secondStepSlope {J : CriticalData}
    (h : J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne ∨ J.IsMaximum) :
    J.IsFramed ∧ J.IsSecondStepSlope := by
  rcases h with h | h | h | h
  · exact ⟨Or.inl h, fun hb ↦ absurd hb.1 h.2.ne'⟩
  · exact ⟨Or.inr (Or.inl h), fun hb ↦ absurd hb.1 h.1.ne⟩
  · refine ⟨Or.inr (Or.inr (Or.inr (Or.inl h))), fun hb ↦ ?_⟩
    rcases h.2 with h' | h'
    · exact absurd hb.2.1 h'.1.not_gt
    · exact absurd h'.1 hb.2.1.ne
  · exact ⟨Or.inr (Or.inr (Or.inl h)), fun hb ↦ absurd hb.1 h.2.1.ne'⟩

/-- Bordisms with the earlier critical points are one allowed part. -/
theorem maximumSub_le_secondStepSub : maximumSub ≤ secondStepSub :=
  criticalSub_le_singleSub _ fun _ ↦ isFramed_and_secondStepSlope

/-- One allowed part has framed critical points. -/
theorem secondStepSub_le_framedSub : secondStepSub ≤ framedSub :=
  (singleSub_le_criticalSub _).trans (criticalSub_mono fun _ ↦ And.left)

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k a} {W : Set (Point 2 a.len)}

/-- A part with the form of a birth of indices zero and one is allowed. -/
theorem IsBirthForm.stepPart_birth (h : IsBirthForm 1 σ W) :
    stepPart (fun J ↦ (J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne) ∧ J.IsBirthStepSlope)
      (fun J ↦ J.IsMinimum ∨ J.IsSaddle) (IsBirthForm 1) σ W :=
  ⟨fun _ hp ↦ h.isCriticalIn isOpenCondition_birthStep.isKernelDetermined
    (fun _ _ _ _ _ hA hκ hJ ↦ hJ.birthStep hA hκ) hp, Or.inr h⟩

/-- A part with the form of a birth of indices one and two is allowed. -/
theorem IsBirthForm.stepPart_second (h : IsBirthForm (-1) σ W) :
    stepPart (fun J ↦ J.IsFramed ∧ J.IsSecondStepSlope)
      (fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne ∨ J.IsMaximum) (IsBirthForm (-1))
      σ W :=
  ⟨fun _ hp ↦ h.isCriticalIn isOpenCondition_secondStep.isKernelDetermined
    (fun _ _ _ _ _ hA hκ hJ ↦ hJ.secondStep hA hκ) hp, Or.inr h⟩

end CobordismLow.Sites
