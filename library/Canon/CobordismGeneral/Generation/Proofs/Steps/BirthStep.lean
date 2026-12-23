import Canon.CobordismGeneral.Generation.Proofs.Classes.Disjoint
import Canon.CobordismGeneral.Generation.Proofs.Slopes.Steps
import Canon.CobordismGeneral.Generation.Proofs.Steps.Local

/-!
# The step of births

At the step of births of the indices `j` and `j + 1` the new points are the births, at which the
slope condition is asked; it holds by itself at the points of the middle of the step.  The bordisms
which are one allowed part for a form of births lie between the middle and the class after the
step and include locally in the latter when every birth with a slope has a neighbourhood with the
form.

## Main definitions

* `CobordismGeneral.Generation.birthStepSub j hΦ hΦmono`: the bordisms which are one allowed part.

## Main results

* `CobordismGeneral.Generation.isBirthSlope_of_isBeforeBirths`: the middle has the slope.
* `CobordismGeneral.Generation.beforeBirths_le_birthStepSub`, `birthStepSub_le_filtration`,
  `mem_birthStepSub_iff`, `isLocal_birthStepSub`: the step.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (value)

noncomputable section

namespace CobordismGeneral.Generation

open CobordismLow
open Local (Sub IsLocal)

variable {n j : ℕ}

open CriticalData

/-- At the points of the middle of the step the birth slope condition asks nothing. -/
theorem isBirthSlope_of_isBeforeBirths {J : CriticalData (n + 1)} (hJ : J.IsRegular)
    (h : J.IsBeforeBirths (j + 1)) : J.IsBirthSlope j :=
  fun _ _ _ _ hP hPv hv hker ↦
    absurd h ((exists_birth_splitting hJ h.isAllowed hP hPv hv hker).1.not_isBeforeBirths hJ le_rfl)

/-- The new points of the step are births of the indices `j` and `j + 1`. -/
theorem isBirth_of_not_isBeforeBirths {J : CriticalData (n + 1)} (h : J.IsAllowed (j + 1))
    (h₀ : ¬ J.IsBeforeBirths (j + 1)) : J.IsBirth j := by
  obtain ⟨i, hi, hm⟩ | ⟨i, hi, hb⟩ := h
  · exact absurd (Or.inl ⟨i, hi, hm⟩) h₀
  · obtain rfl | hlt := (Nat.lt_succ_iff.1 hi).eq_or_lt
    · exact hb
    · exact absurd (Or.inr ⟨i, Nat.succ_lt_succ hlt, hb⟩) h₀

variable {Φ : Tower.PartProperty (labelType (n + 1))} (j) (hΦ : Tower.IsPartProperty Φ)
  (hΦmono : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
    (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a)
    (W W' : Set (Point (n + 1) a.len)), IsOpen W' → W' ⊆ W → Φ σ W → Φ σ W')

include hΦ hΦmono in
/-- The allowed parts of the step of births form a property of parts. -/
theorem isPartProperty_birthStep : Tower.IsPartProperty
    (stepPart (fun J ↦ J.IsAllowed (j + 1) ∧ J.IsBirthSlope j) (fun J ↦ J.IsBeforeBirths (j + 1))
      Φ) :=
  isPartProperty_stepPart (isOpenCondition_birthStep j) (isOpenCondition_isBeforeBirths (j + 1))
    hΦ hΦmono

/-- The bordisms which are one allowed part of the step of births. -/
abbrev birthStepSub : Sub (Opens.fieldBord (labelType (n + 1))) :=
  Tower.singleSub (isPartProperty_birthStep j hΦ hΦmono)

include hΦ hΦmono in
/-- The middle of the step is one allowed part. -/
theorem beforeBirths_le_birthStepSub :
    criticalSub (fun J ↦ J.IsBeforeBirths (j + 1)) ≤ birthStepSub j hΦ hΦmono :=
  fun _ _ _ h ↦ ⟨IsLocallyConstant.const _, fun _ ↦ univ, fun _ ↦ isOpen_univ, fun _ ↦
    ⟨mem_univ _, fun p _ c hc hcrit ↦ ⟨(h p c hc hcrit).isAllowed,
      isBirthSlope_of_isBeforeBirths (isRegular_criticalData hc.contDiffAt_snd _) (h p c hc hcrit)⟩,
      Or.inl fun p _ ↦ h p⟩⟩

include hΦ hΦmono in
/-- A family is one allowed part exactly when it is in the middle or has allowed data with a
slope and the form as a whole. -/
theorem mem_birthStepSub_iff
    (hres : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k a)
      (W : Set (Point (n + 1) a.len)), σ.family.total ⊆ W → Φ σ W → Φ σ univ)
    {d : Local.Index (n + 1)} {L : SimplexCategoryᵒᵖ}
    {σ : ((Opens.fieldBord (labelType (n + 1))).obj d).obj L} :
    (birthStepSub j hΦ hΦmono).Mem σ ↔ (criticalSub fun J ↦ J.IsBeforeBirths (j + 1)).Mem σ ∨
      (criticalSub fun J ↦ J.IsAllowed (j + 1) ∧ J.IsBirthSlope j).Mem σ ∧
        Φ (σ : StructuredFamily (fieldStructure (labelType (n + 1))) _ _ _) univ := by
  rw [mem_singleSub_siteParts_iff (isPartProperty_birthStep j hΦ hΦmono) hres]
  refine ⟨fun h ↦ h.2.imp (fun h₀ p ↦ h₀ p trivial) fun hF ↦ ⟨fun p ↦ h.1 p trivial, hF⟩, ?_⟩
  rintro (h | ⟨h, hF⟩)
  · exact ⟨fun p _ c hc hcrit ↦ ⟨(h p c hc hcrit).isAllowed,
      isBirthSlope_of_isBeforeBirths (isRegular_criticalData hc.contDiffAt_snd _) (h p c hc hcrit)⟩,
      Or.inl fun p _ ↦ h p⟩
  · exact ⟨fun p _ ↦ h p, Or.inr hF⟩

include hΦ hΦmono in
/-- One allowed part lies in the class after the step. -/
theorem birthStepSub_le_filtration : birthStepSub j hΦ hΦmono ≤ filtration n (j + 2) :=
  (singleSub_le_criticalSub _).trans (criticalSub_mono fun J h ↦ J.isInFiltration_succ.2 h.1)

include hΦ hΦmono in
/-- **One allowed part of the step of births includes locally in the class after it** when each
birth with a slope has a neighbourhood with the form. -/
theorem isLocal_birthStepSub
    (hforms : ∀ {m : ℕ} {k : Fin (n + 1) → ℕ}
      (y : StructuredFamily (fieldStructure (labelType (n + 1))) m k ⦋0⦌) (p : y.family.total),
      (∃ c, IsFrameChart (fibre y.family.total p.1.2) p.1.1 (value y p).1 c ∧
        fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) →
      IsCriticalIn (fun J ↦ J.IsBirth j ∧ J.IsBirthSlope j) y p →
      ∃ W : Set (Point (n + 1) 0), IsOpen W ∧ p.1 ∈ W ∧ Φ y W) :
    IsLocal (Sub.homOfLE (birthStepSub_le_filtration j hΦ hΦmono)) := by
  refine isLocal_singleSub_stepPart (isOpenCondition_birthStep j)
    (isOpenCondition_isBeforeBirths (j + 1)) _
    (fun y hy e he h₀ ↦ ?_) (criticalSub_mono fun J h ↦ J.isInFiltration_succ.2 h.1) ?_
  · obtain ⟨hc, hdata⟩ := isCriticalIn_and_not_of_not
      (isOpenCondition_isBeforeBirths (j + 1)).isKernelDetermined (hy ⟨_, he⟩) h₀
    exact hforms y ⟨_, he⟩ hc fun c h₁ h₂ ↦
      ⟨isBirth_of_not_isBeforeBirths (hdata c h₁ h₂).1.1 (hdata c h₁ h₂).2,
        (hdata c h₁ h₂).1.2⟩
  · suffices ∀ A : Sub (Opens.fieldBord (labelType (n + 1))),
        A = criticalSub (fun J ↦ J.IsAllowed (j + 1)) → ∀ h : criticalSub
          (fun J ↦ J.IsAllowed (j + 1) ∧ J.IsBirthSlope j) ≤ A, IsLocal (Sub.homOfLE h) from
      this _ (le_antisymm (criticalSub_mono fun J h ↦ J.isInFiltration_succ.1 h)
        (criticalSub_mono fun J h ↦ J.isInFiltration_succ.2 h)) _
    rintro _ rfl _
    exact isLocal_birthStepSlope j

end CobordismGeneral.Generation
