/-
Cut-off functions at points of a wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideStrip
import Canon.Lemmas.SeibergWitten.DiscSurface.PointCutoffs

/-!
# Cut-off functions at points of a wide strip

Finitely many points of a wide strip have cut-off functions that cost little: their derivatives are
small in mean square against all functions `a` with bounded means of `‖a‖²` and `‖D a‖²`, where `D`
is the operator on the strip.

## Main result

* `FloerAnalysis.exists_cutoff_forall_wideOperator_le`
-/

open Complex MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ContDiff
open FurtherProofs.InstantonKnot (wallField)

noncomputable section

namespace FloerAnalysis

/-- **Points of a wide strip have small cut-off functions** `θ`, for all functions on the strip and
all operators with a term of order zero that is at most `C` near the points. -/
theorem exists_cutoff_forall_wideOperator_le {d : ℕ} {Q : Set ℂ} (hQ : Q.Finite) {s η : ℝ}
    (hs : 0 < s) (hη : 0 < η) (C : ℝ) :
    ∃ θ : ℂ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ z, θ z ∈ Icc 0 1) ∧ (∀ q ∈ Q, ∀ᶠ z in 𝓝 q, θ z = 0) ∧
      (∀ z ∉ thickening s Q, θ z = 1) ∧
      ∀ (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))
        (m c : Fin d → ℝ × ℝ →ᵇ ℝ), (∀ z ∈ thickening s Q, ‖wideField S m c z‖ ≤ C) →
        ∀ a : ℂ → EuclideanSpace ℂ (Fin d), ContDiff ℝ ∞ a →
          ∫ z, (‖fderiv ℝ θ z‖ ^ 2 + (1 - θ z) ^ 2) * ‖a z‖ ^ 2 ≤
            η * ∫ z in thickening s Q, (‖a z‖ ^ 2 + ‖wideOperator S m c a z‖ ^ 2) := by
  obtain ⟨θ, h1, h2, h3, h4, h5⟩ := SeibergWitten.DiscSurface.exists_cutoff_forall_integral_le
    (d := d) hQ hs (η := η / (2 + 2 * C ^ 2)) (by positivity)
  refine ⟨θ, h1, h2, h3, h4, fun S m c hC a ha => (h5 a ha).trans ?_⟩
  have ha' := ha.continuous
  have hd (v : ℂ) : Continuous fun z => fderiv ℝ a z v :=
    (ha.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn f (thickening s Q) :=
    (hf.continuousOn.integrableOn_compact hQ.isBounded.thickening.isCompact_closure).mono_set
      subset_closure
  have hE : Continuous fun z => fderiv ℝ a z I - I • fderiv ℝ a z 1 :=
    (hd I).sub ((hd 1).const_smul I)
  have hw : AEStronglyMeasurable (fun z => wideField S m c z (a z)) := by
    have h6 : StronglyMeasurable fun z : ℂ => wideField S m c z := by
      refine .add (.indicator ?_ (measurableSet_Icc.preimage measurable_re)) ?_ <;>
        exact Continuous.stronglyMeasurable (by fun_prop)
    exact (ContinuousLinearMap.id ℝ
      (EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))).aestronglyMeasurable_comp₂
        h6.aestronglyMeasurable ha'.aestronglyMeasurable
  have h6 (z : ℂ) (hz : z ∈ thickening s Q) :
      ‖wideField S m c z (a z)‖ ^ 2 ≤ C ^ 2 * ‖a z‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((wideField S m c z).le_of_opNorm_le (hC z hz) (a z)) 2
  have hsq (x y : EuclideanSpace ℂ (Fin d)) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2, sq_nonneg (‖x‖ - ‖y‖)]
  have h7 : IntegrableOn (fun z => ‖wideOperator S m c a z‖ ^ 2) (thickening s Q) := by
    refine Integrable.mono' (g := fun z => 2 * ‖fderiv ℝ a z I - I • fderiv ℝ a z 1‖ ^ 2 +
      2 * (C ^ 2 * ‖a z‖ ^ 2)) (hi (by fun_prop))
      ((hE.aestronglyMeasurable.add hw).norm.pow 2).restrict ?_
    filter_upwards [ae_restrict_mem isOpen_thickening.measurableSet] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hsq _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left (h6 z hz) zero_le_two) _)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc, ← integral_mul_const]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (hi (by fun_prop))
    (((hi (by fun_prop)).add h7).mul_const _) isOpen_thickening.measurableSet fun z hz => ?_) hη.le
  have h8 := hsq (wideOperator S m c a z) (-wideField S m c z (a z))
  rw [wideOperator, add_neg_cancel_right, norm_neg] at h8
  change _ ≤ (‖a z‖ ^ 2 + ‖fderiv ℝ a z I - I • fderiv ℝ a z 1 + wideField S m c z (a z)‖ ^ 2) * _
  nlinarith [h6 z hz, mul_nonneg (sq_nonneg C)
    (sq_nonneg ‖fderiv ℝ a z I - I • fderiv ℝ a z 1 + wideField S m c z (a z)‖), sq_nonneg ‖a z‖]

end FloerAnalysis
