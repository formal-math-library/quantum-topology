import Canon.CobordismLow.DimensionTwo.Proofs.Framed.OpenClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.StepParts
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Filtration
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Step
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Normal.ExtremumPoint

/-!
# The classes of the steps of minima and maxima

At the step of minima the allowed parts are those without critical points and those with an
extremum form of sign one; at the step of maxima those with the earlier critical data and those
with an extremum form of sign minus one.  The bordisms which are one such part contain the earlier
class and include locally in the class of the step.

## Main definitions

* `CobordismLow.Sites.extremumFormPart ε`: the parts with an extremum form.
* `CobordismLow.Sites.minimumStepSub`, `maximumStepSub`: the bordisms which are one allowed part.

## Main results

* `CobordismLow.Sites.isPartProperty_extremumFormPart`.
* `CobordismLow.Sites.isLocal_minimumStepSub`, `isLocal_maximumStepSub`.
* `CobordismLow.Sites.mem_singleSub_stepPart_iff`: membership read on the whole family.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed

noncomputable section

namespace CobordismLow.Sites

open Opens (fieldBord value)
open CobordismLow.DimensionTwo.Generation (minimumSub maximumSub)

/-- The parts with an extremum form of a given sign. -/
def extremumFormPart (ε : ℝ) : Tower.PartProperty labelType :=
  fun _ _ _ σ W ↦ IsExtremumForm ε σ.family.total W

variable {m : ℕ} {k : Fin 2 → ℕ} {ε : ℝ}

/-- Having an extremum form is a property of parts. -/
theorem isPartProperty_extremumFormPart (ε : ℝ) :
    Tower.IsPartProperty (extremumFormPart ε) where
  piece hτ _ h := IsExtremumForm.piece h hτ
  window hw _ _ h _ hK hKW := IsExtremumForm.window hw h hK hKW

/-- An extremum form passes to smaller open sets. -/
theorem extremumFormPart_mono {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure labelType) m k a) (W W' : Set (Point 2 a.len))
    (hW' : IsOpen W') (hle : W' ⊆ W) (h : extremumFormPart ε σ W) :
    extremumFormPart ε σ W' :=
  IsExtremumForm.restrict h hW' (inter_subset_left.trans hle)

/-- For forms which only see the points of the family a bordism is one allowed part exactly when
it is allowed on all of its points. -/
theorem mem_singleSub_stepPart_iff {Q Q₀ : CriticalData → Prop}
    {Φ : Tower.PartProperty labelType}
    (hG : Tower.IsPartProperty (stepPart Q Q₀ Φ))
    (hres : ∀ {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure labelType) m k a) (W : Set (Point 2 a.len)),
        σ.family.total ⊆ W → Φ σ W → Φ σ univ)
    {d : Local.Index 2} {L : SimplexCategoryᵒᵖ} {σ : ((fieldBord labelType).obj d).obj L} :
    (Tower.singleSub hG).Mem σ ↔
      stepPart Q Q₀ Φ (σ : StructuredFamily (fieldStructure labelType) _ _ _) univ := by
  refine Tower.mem_singleSub_iff hG fun W _ hW h ↦ ?_
  refine ⟨fun p _ ↦ (h ⟨p.1, p.2⟩).1 p (hW p.2), ?_⟩
  rcases (StructuredFamily.family
      (σ : StructuredFamily (fieldStructure labelType) _ _ _)).total.eq_empty_or_nonempty
    with he | hne
  · exact Or.inl fun p _ ↦ (eq_empty_iff_forall_notMem.1 he p.1 p.2).elim
  · exact (h hne).2.imp (fun h' p _ ↦ h' p (hW p.2)) fun h' ↦ hres _ W hW h'

/-- An extremum form on a set containing the family is one on everything. -/
theorem extremumFormPart_univ {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure labelType) m k a) (W : Set (Point 2 a.len))
    (hW : σ.family.total ⊆ W) (h : extremumFormPart ε σ W) : extremumFormPart ε σ univ :=
  IsExtremumForm.restrict h isOpen_univ (inter_subset_right.trans hW)

/-- The allowed parts at the step of minima. -/
theorem isPartProperty_minimumStep :
    Tower.IsPartProperty
      (stepPart CriticalData.IsMinimum (fun _ ↦ False) (extremumFormPart 1)) :=
  isPartProperty_stepPart isOpenCondition_isMinimum isOpenCondition_false
    (isPartProperty_extremumFormPart 1) extremumFormPart_mono

/-- The bordisms which are one allowed part at the step of minima. -/
abbrev minimumStepSub : Local.Sub (fieldBord labelType) :=
  Tower.singleSub isPartProperty_minimumStep

/-- **The step of minima.** Bordisms which are one allowed part include locally in those with
minima. -/
theorem isLocal_minimumStepSub :
    Local.IsLocal (Local.Sub.homOfLE
      (singleSub_le_criticalSub isPartProperty_minimumStep : minimumStepSub ≤ minimumSub)) := by
  refine DimensionTwo.Generation.isLocal_singleSub_le_criticalSub _ isOpenCondition_isMinimum
    isCriticalIn_of_stepPart (fun y hy e he ↦ exists_stepPart_nhds isOpenCondition_false
      (fun y hy e he h₀ ↦ ?_) y hy e he) le_rfl ?_ _
  · simp only [IsCriticalIn, imp_false, not_forall] at h₀
    obtain ⟨c, hc, hcrit⟩ := h₀
    obtain ⟨W, hW, heW, -, hform⟩ := exists_isExtremumForm_of_isMinimum y ⟨_, he⟩ hc
      (not_not.1 hcrit) (hy ⟨_, he⟩ c hc (not_not.1 hcrit)) isOpen_univ trivial
    exact ⟨W, hW, heW, hform⟩
  · rw [show Local.Sub.homOfLE (le_refl (criticalSub _)) = 𝟙 _ from rfl]
    exact Local.isLocal_of_isIso _

/-- The allowed parts at the step of maxima. -/
theorem isPartProperty_maximumStep :
    Tower.IsPartProperty (stepPart
      (fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne ∨ J.IsMaximum)
      (fun J ↦ J.IsMinimum ∨ J.IsSaddle ∨ J.IsBirthZeroOne) (extremumFormPart (-1))) :=
  isPartProperty_stepPart isOpenCondition_maximum isOpenCondition_birthZeroOne
    (isPartProperty_extremumFormPart (-1)) extremumFormPart_mono

/-- The bordisms which are one allowed part at the step of maxima. -/
abbrev maximumStepSub : Local.Sub (fieldBord labelType) :=
  Tower.singleSub isPartProperty_maximumStep

/-- **The step of maxima.** Bordisms which are one allowed part include locally in those with
maxima. -/
theorem isLocal_maximumStepSub :
    Local.IsLocal (Local.Sub.homOfLE
      (singleSub_le_criticalSub isPartProperty_maximumStep : maximumStepSub ≤ maximumSub)) := by
  refine DimensionTwo.Generation.isLocal_singleSub_le_criticalSub _ isOpenCondition_maximum
    isCriticalIn_of_stepPart (fun y hy e he ↦ exists_stepPart_nhds isOpenCondition_birthZeroOne
      (fun y hy e he h₀ ↦ ?_) y hy e he) le_rfl ?_ _
  · simp only [IsCriticalIn, not_forall] at h₀
    obtain ⟨c, hc, hcrit, hnot⟩ := h₀
    have hmax : (criticalData c (value y ⟨_, he⟩).2).IsMaximum := by
      rcases hy ⟨_, he⟩ c hc hcrit with h | h | h | h
      · exact absurd (Or.inl h) hnot
      · exact absurd (Or.inr (Or.inl h)) hnot
      · exact absurd (Or.inr (Or.inr h)) hnot
      · exact h
    obtain ⟨W, hW, heW, -, hform⟩ :=
      exists_isExtremumForm_of_isMaximum y ⟨_, he⟩ hc hcrit hmax isOpen_univ trivial
    exact ⟨W, hW, heW, hform⟩
  · rw [show Local.Sub.homOfLE (le_refl (criticalSub _)) = 𝟙 _ from rfl]
    exact Local.isLocal_of_isIso _

end CobordismLow.Sites
