import Canon.CobordismLow.DimensionTwo.Proofs.Framed.StepSlope
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.Step
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Neighbourhood
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Normal.FoldNeighbourhood
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.Births

/-!
# The classes of the steps of births are local

A birth with the slope of its step has a neighbourhood with a fold form with positive third
derivative and so one with the form of the step.  So the bordisms which are one allowed part at a
step of births include locally in the class of the step.

## Main results

* `CobordismLow.Sites.isLocal_birthStepSub`, `isLocal_secondStepSub`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed

noncomputable section

namespace CobordismLow.Sites

open Opens (value)
open CobordismLow.DimensionTwo.Generation (birthSub)

variable {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k a} {p : σ.family.total}
  {c : ℝ × ℝ → Ambient 2}

/-- The data in a frame chart have a kernel vector along which births look at the cubic term. -/
theorem exists_kernel_of_frameChart
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hd : (criticalData c (value σ p).2).det = 0) :
    (∀ y, (criticalData c (value σ p).2).hessian
        (criticalData c (value σ p).2).normalVector y = 0) ∧
      ((criticalData c (value σ p).2).hessVV = 0 →
        ∀ y, (criticalData c (value σ p).2).hessian (0, 1) y = 0) := by
  have e := criticalData_eq_ofJet hc.contDiffAt_snd (value σ p).2
  rw [e] at hd ⊢
  have hsymm : ∀ v w, (chartJet c (value σ p).2).1 v w = (chartJet c (value σ p).2).1 w v :=
    fun v w ↦ (ContDiffAt.isSymmSndFDerivAt (contDiffAt_lastTime hc.contDiffAt_snd)
      (by norm_num)).eq v w
  exact ⟨fun y ↦ DFunLike.congr_fun (ofJet_kernel hsymm hd).1 y,
    fun hv y ↦ DFunLike.congr_fun ((ofJet_kernel hsymm hd).2 hv) y⟩

/-- A birth of indices zero and one with a cone slope has a neighbourhood with the form of such
a birth. -/
theorem exists_birthForm_nhds_zeroOne
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0)
    (hb : (criticalData c (value σ p).2).IsBirthZeroOne)
    (hs : (criticalData c (value σ p).2).IsConeSlope) :
    ∃ W : Set (Point 2 a.len), IsOpen W ∧ p.1 ∈ W ∧ IsBirthForm 1 σ W := by
  obtain ⟨W, -, hpW, -, N, dom, φ, μ, hφ, hμ, hR, ht⟩ :=
    exists_isFoldForm_hasPositiveThird_nhds σ p (Or.inl rfl) hc hcrit (fun c' hc' hcrit' ↦ by
      obtain ⟨hb', hs'⟩ := (criticalData_congr
        (isKernelDetermined_isBirthZeroOne.and isKernelDetermined_isConeSlope) p hc hc' hcrit).1
          ⟨hb, hs⟩
      obtain ⟨hu, hu'⟩ := exists_kernel_of_frameChart hc' hb'.1
      rw [criticalData_eq_ofJet hc'.contDiffAt_snd] at hb' hs' hu hu' ⊢
      obtain ⟨-, hq, h⟩ := birthZeroOne_kernel _ hb' hs'
      refine ⟨by rwa [one_mul], ?_⟩
      rcases h with ⟨-, h⟩ | ⟨hV, h⟩
      · exact ⟨_, hu, h⟩
      · exact ⟨_, hu' hV, h⟩) isOpen_univ (mem_univ p.1)
  exact exists_isBirthForm_of_birthZeroOne hφ hμ hR ht hpW hc hcrit hb hs

/-- A birth of indices one and two with a fold slope has a neighbourhood with the form of such
a birth. -/
theorem exists_birthForm_nhds_oneTwo
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0)
    (hb : (criticalData c (value σ p).2).IsBirthOneTwo)
    (hs : (criticalData c (value σ p).2).IsFoldSlope) :
    ∃ W : Set (Point 2 a.len), IsOpen W ∧ p.1 ∈ W ∧ IsBirthForm (-1) σ W := by
  obtain ⟨W, -, hpW, -, N, dom, φ, μ, hφ, hμ, hR, ht⟩ :=
    exists_isFoldForm_hasPositiveThird_nhds σ p (Or.inr rfl) hc hcrit (fun c' hc' hcrit' ↦ by
      obtain ⟨hb', hs'⟩ := (criticalData_congr
        (isKernelDetermined_isBirthOneTwo.and isKernelDetermined_isFoldSlope) p hc hc' hcrit).1
          ⟨hb, hs⟩
      obtain ⟨hu, -⟩ := exists_kernel_of_frameChart hc' hb'.1
      rw [criticalData_eq_ofJet hc'.contDiffAt_snd] at hb' hs' hu ⊢
      obtain ⟨-, hq, -, h⟩ := birthOneTwo_kernel _ hb' hs'
      exact ⟨by linarith, _, hu, h⟩) isOpen_univ (mem_univ p.1)
  exact exists_isBirthForm_of_birthOneTwo hφ hμ hR ht hpW hc hcrit hb hs

/-- **The step of births of indices zero and one.** Bordisms which are one allowed part include
locally in those with such births. -/
theorem isLocal_birthStepSub : Local.IsLocal (Local.Sub.homOfLE birthStepSub_le_birthSub) := by
  refine DimensionTwo.Generation.isLocal_singleSub_le_criticalSub _ isOpenCondition_birthStep
    isCriticalIn_of_stepPart (fun y hy e he ↦ exists_stepPart_nhds isOpenCondition_minimum_saddle
      (fun y hy e he h₀ ↦ ?_) y hy e he) (criticalSub_mono fun _ h ↦ h.1) isLocal_birthStepSlope _
  simp only [IsCriticalIn, not_forall] at h₀
  obtain ⟨c, hc, hcrit, hnot⟩ := h₀
  obtain ⟨hQ, hs⟩ := hy ⟨_, he⟩ c hc hcrit
  have hb : (criticalData c (value y ⟨_, he⟩).2).IsBirthZeroOne := by
    rcases hQ with h | h | h
    · exact absurd (Or.inl h) hnot
    · exact absurd (Or.inr h) hnot
    · exact h
  exact exists_birthForm_nhds_zeroOne hc hcrit hb (hs hb)

/-- **The step of births of indices one and two.** Bordisms which are one allowed part include
locally in all framed ones. -/
theorem isLocal_secondStepSub : Local.IsLocal (Local.Sub.homOfLE secondStepSub_le_framedSub) := by
  refine DimensionTwo.Generation.isLocal_singleSub_le_criticalSub _ isOpenCondition_secondStep
    isCriticalIn_of_stepPart (fun y hy e he ↦ exists_stepPart_nhds isOpenCondition_maximum
      (fun y hy e he h₀ ↦ ?_) y hy e he) (criticalSub_mono fun _ h ↦ h.1) isLocal_secondStepSlope _
  simp only [IsCriticalIn, not_forall] at h₀
  obtain ⟨c, hc, hcrit, hnot⟩ := h₀
  obtain ⟨hQ, hs⟩ := hy ⟨_, he⟩ c hc hcrit
  have hb : (criticalData c (value y ⟨_, he⟩).2).IsBirthOneTwo := by
    rcases hQ with h | h | h | h | h
    · exact absurd (Or.inl h) hnot
    · exact absurd (Or.inr (Or.inl h)) hnot
    · exact absurd (Or.inr (Or.inr (Or.inr h))) hnot
    · exact absurd (Or.inr (Or.inr (Or.inl h))) hnot
    · exact h
  exact exists_birthForm_nhds_oneTwo hc hcrit hb (hs hb)

end CobordismLow.Sites
