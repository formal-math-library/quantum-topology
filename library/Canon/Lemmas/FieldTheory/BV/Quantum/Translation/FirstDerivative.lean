/-
Translation invariant functionals have smooth first derivatives.
-/
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.SmoothSections
import Canon.Lemmas.FieldTheory.BV.IntegralExchange
import Canon.Lemmas.FieldTheory.BV.Quantum.Translation.Functional
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Translation invariant functionals

A functional of fields over `ℝⁿ` that no translation changes has a smooth first derivative: instead
of an array with a point mass in the first place one takes an average of its translates, which is
smooth.

## Main results

* `BVTheory.isSmoothPositiveDensity_volume`: Lebesgue measure is a smooth positive density.
* `BVTheory.exists_isFirstDerivative_of_forall_translateFunctional`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}

/-- Lebesgue measure is a smooth positive density. -/
theorem isSmoothPositiveDensity_volume (n : ℕ) :
    IsSmoothPositiveDensity n (volume : Measure (EuclideanSpace ℝ (Fin n))) := fun x =>
  ⟨fun _ => 1, contDiffOn_const, fun _ _ => one_pos, by simp [chartAt_self_eq]⟩

/-- **A functional that no translation changes has a smooth first derivative.** -/
theorem exists_isFirstDerivative_of_forall_translateFunctional {F : Functional E (1 + k)}
    (hF : IsDistribution F) (ht : ∀ x, translateFunctional x F = F) :
    ∃ δ, IsFirstDerivative volume F δ := by
  have hμ := isSmoothPositiveDensity_volume n
  refine exists_isFirstDerivative_of_forall_firstTensor hμ hF fun w hw c => ?_
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := default
  obtain ⟨ρ, hρ, hρc, hρ1⟩ : ∃ ρ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ρ ∧
      HasCompactSupport ρ ∧ ∫ x, ρ x = 1 :=
    ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, b.integral_normed⟩
  let σ : EuclideanSpace ℝ (Fin n) → Kernel E (1 + k) := fun x y =>
    ρ (x - y (Fin.castAdd k 0)) • firstTensor 1 c w fun j => y j + (x - y (Fin.castAdd k 0))
  have hσ : ContMDiff ((𝓡 n).prod (powModel n (1 + k)))
      𝓘(ℝ, (Fin (1 + k) → Fin E.size) → ℝ) ∞ fun p : EuclideanSpace ℝ (Fin n) ×
        (Fin (1 + k) → EuclideanSpace ℝ (Fin n)) => σ p.1 p.2 := by
    have h1 := isSmoothKernel_iff_contDiff.1
      (isSmoothKernel_firstTensor (f := 1) contMDiff_const c hw.1)
    exact contMDiff_family_iff_contDiff.2 ((hρ.comp (by fun_prop)).smul (h1.comp (by fun_prop)))
  have hσc : ∀ K, IsCompact K → ∃ D, IsCompact D ∧ ∀ x ∈ K, tsupport (σ x) ⊆ D := fun K hK => by
    have hc : Continuous fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        (Fin k → EuclideanSpace ℝ (Fin n)) =>
      ((fun _ => p.1 - p.2.1, fun i => p.2.2 i - p.2.1) :
        (Fin 1 → EuclideanSpace ℝ (Fin n)) × (Fin k → EuclideanSpace ℝ (Fin n))) := by fun_prop
    have hD := (hK.prod (hρc.prod hw.2)).image ((contMDiff_append (n := n)).continuous.comp hc)
    refine ⟨_, hD, fun x hx => closure_minimal (fun y hy => ?_) hD.isClosed⟩
    refine ⟨(x, x - y (Fin.castAdd k 0), fun i => y (Fin.natAdd 1 i) + (x - y (Fin.castAdd k 0))),
      ⟨hx, subset_tsupport _ fun h => hy ?_, subset_tsupport _ fun h => hy ?_⟩, ?_⟩
    · simp [σ, h]
    · funext α
      simp [σ, firstTensor, Function.comp_def, h]
    · refine funext fun j => Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp [Subsingleton.elim i 0]
      · simp
  refine ⟨fun x => F (σ x), (hF.contDiff_family n σ hσ fun t₀ => ?_).contMDiff, fun f hf hfc => ?_⟩
  · obtain ⟨D, hD, h⟩ := hσc _ (isCompact_closedBall t₀ 1)
    exact ⟨_, Metric.closedBall_mem_nhds t₀ one_pos, D, hD, fun t ht =>
      inter_subset_left.trans (h t ht)⟩
  · obtain ⟨D, hD, h⟩ := hσc _ hfc
    rw [← hF.apply_integral_family hμ c hσ hf hfc hD h]
    have hs := isTestKernel_firstTensor hf hfc c hw
    have hT := (hρc.prod hs.2).image (f := fun p : EuclideanSpace ℝ (Fin n) ×
      (Fin (1 + k) → EuclideanSpace ℝ (Fin n)) => fun j => p.2 j - p.1) (by fun_prop)
    have h2 := hF.apply_integral_family hμ c (H := fun z => shiftKernel z (firstTensor f c w))
      (contMDiff_family_iff_contDiff.2 ((isSmoothKernel_iff_contDiff.1 hs.1).comp (by fun_prop)))
      hρ.contMDiff hρc hT fun z hz y hy => ⟨(z, fun j => y j + z), ⟨hz, by
        rwa [tsupport_shiftKernel] at hy⟩, by simp⟩
    have h3 : ∀ z, F (shiftKernel z (firstTensor f c w)) = F (firstTensor f c w) := fun z =>
      congrFun (ht z) _
    simp only [h3, integral_mul_const, hρ1, one_mul] at h2
    rw [← h2]
    refine congrArg F (funext fun y => funext fun α => ?_)
    rw [← integral_add_right_eq_self (fun x => f x * σ x y α) (y (Fin.castAdd k 0))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hα : α (Fin.castAdd k 0) = c
    · simp [σ, shiftKernel, firstTensor, hα, Function.comp_def, add_comm x]
      ring
    · simp [σ, shiftKernel, firstTensor, hα]

end BVTheory
