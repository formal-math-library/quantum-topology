/-
The propagators between the scales of a flat gauge fixing and their regularised kernels.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.KernelProperties
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Limit

/-!
# Propagators and regularised kernels of the scales

Let `C` be the coevaluation of a theory with a flat gauge fixing `∑ L_i ∂_i`.  The propagator
between the scales of radii `r` and `s` is the kernel `∑ L_i C ∂_i f (x - y)`, with `f` the kernel
of the difference of the potentials, and the kernel of the BV Laplacian at the scale of radius `r`
is `ρ_r (x - y) C`, with `ρ_r` the kernel of the mean.

## Main results

* `BVTheory.GaugeFixing.IsFlat.isPropagatorDifference_scale`
* `BVTheory.GaugeFixing.IsFlat.isRegularisedKernel_scale`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Metric FurtherTheory.BVExamples

noncomputable section

namespace BVTheory.GaugeFixing.IsFlat

variable {n : ℕ} {T : ClassicalTheory n (Rn n)} {G : GaugeFixing T} (h : G.IsFlat)
include h

/-- **The kernel of the BV Laplacian of a scale.** -/
theorem isRegularisedKernel_scale {r : ℝ} (hr : 0 < r) : IsRegularisedKernel (h.scale hr)
    fun x α => ballMeanKernel r (x 0 - x 1) * T.coevaluation 0 (α 0) (α 1) := by
  have hμ := T.isSmoothPositiveDensity
  obtain ⟨hk, hkt⟩ := h.opForm_ballMean r hr
  set K : Kernel T.bundle 2 := fun x α =>
    ballMeanKernel r (x 0 - x 1) * T.coevaluation 0 (α 0) (α 1) with hK
  refine ⟨hk, fun t ht => ?_⟩
  have hD := G.isFieldOperator_laplacian
  have hsym : reindex (Equiv.swap (0 : Fin 2) 1) K = K := by
    funext x α
    rw [reindex_swap_apply]
    by_cases hα : T.bundle.degree (α 0) + T.bundle.degree (α 1) = 1
    · have he : Even (T.bundle.degree (α 0) * T.bundle.degree (α 1)) := by
        rcases Int.even_or_odd (T.bundle.degree (α 0)) with h0 | h0
        · exact h0.mul_right _
        · exact (show T.bundle.degree (α 1) = 1 - T.bundle.degree (α 0) by omega) ▸
            (odd_one.sub_odd h0).mul_left _
      rw [he.neg_one_zpow, one_mul]
      simp only [hK, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [T.toPairedBundle.coevaluation_swap 0 (α 1), ← neg_sub, ballMeanKernel_neg]
    · simp [hK, T.toPairedBundle.coevaluation_eq_zero 0 hα,
        T.toPairedBundle.coevaluation_eq_zero 0 (a := α 1) (b := α 0) (by omega)]
  have e := sum_propagator_applyAt (h.scale hr) (k := (-1 : ℝ) • K) (fun t ht => by
    rw [h.scale_apply hr (hD.2.isTestKernel_applyAt 0 0 ht), h.opForm_potential_laplacian r ht,
      hkt ht, kernelIntegral_smul_left]
    ring) ht
  rw [kernelIntegral_smul_left, kernelIntegral_smul_left, ← kernelIntegral_reindex hμ hk ht,
    hsym] at e
  refine (congrArg (diagonalIntegral T.density T.coevaluation t - ·) e).trans ?_
  ring

/-- **The propagator between two scales.** -/
theorem isPropagatorDifference_scale {L : Fin n → (Fin T.bundle.size → ℝ) →L[ℝ]
      Fin T.bundle.size → ℝ}
    (hL : ∀ u, ContDiff ℝ ∞ u → G.op u = firstOrder L (.id ℝ _) u) {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) : IsPropagatorDifference (h.scale hr) (h.scale hs)
      fun x α => ∑ i, partialDeriv i (ballPotentialKernel r s) (x 0 - x 1) *
        L i (fun b => T.coevaluation 0 b (α 1)) (α 0) := by
  have hμ := T.isSmoothPositiveDensity
  have hk : IsSmoothKernel (fun x α => ∑ i, partialDeriv i (ballPotentialKernel r s) (x 0 - x 1) *
      L i (fun b => T.coevaluation 0 b (α 1)) (α 0) : Kernel T.bundle 2) :=
    isSmoothKernel_iff_contDiff.2 (contDiff_pi.2 fun α => ContDiff.sum fun i _ =>
      ((contDiff_partialDeriv (contDiff_ballPotentialKernel hr hs) i).comp
        ((contDiff_apply ℝ (Rn n) 0).sub (contDiff_apply ℝ (Rn n) 1))).mul contDiff_const)
  refine ⟨hk, fun t ht => ?_⟩
  have hC := isProperFieldMap_coevaluationMap (T := T)
  have hA := fun r => G.isFieldOperator.isProperFieldMap.comp (h.isTransposePair_potential r).left
  rw [h.propagator_scale hr ht, h.propagator_scale hs ht, sub_eq_add_neg, ← neg_one_mul,
    ← opForm_smul hμ (hA r) _ ht, ← opForm_add hμ (hA s) ((hA r).const_smul _) ht]
  refine opForm_eq_kernelIntegral hμ h.proj_eq ((hA s).add ((hA r).const_smul _)) hk
    (fun v hv hvc x a => ?_) ht
  have hCv := contMDiff_iff_contDiff.1 (hC.contMDiff_apply hv)
  have hi : ∀ i, Integrable (fun y => partialDeriv i (ballPotentialKernel r s) (x - y) •
      coevaluationMap T v y) volume := fun i =>
    (((contDiff_partialDeriv (contDiff_ballPotentialKernel hr hs) i).continuous.comp
      (continuous_const.sub continuous_id)).smul hCv.continuous).integrable_of_hasCompactSupport
        (hC.hasCompactSupport_apply hv hvc).smul_left
  have hcol : ∀ y, coevaluationMap T v y = ∑ b, v y b • fun a => T.coevaluation 0 a b := fun y => by
    funext a
    simp [coevaluationMap, h.coevaluation_eq y, mul_comm]
  calc _ = ∑ i, L i (partialDeriv i (ballPotential s (coevaluationMap T v)) x -
        partialDeriv i (ballPotential r (coevaluationMap T v)) x) a := by
        simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
          hL _ (contDiff_ballPotential hCv _), firstOrder_apply _ _ (contDiff_ballPotential hCv _),
          Finset.sum_apply, map_sub, Pi.sub_apply, Finset.sum_sub_distrib]
        simp [sub_eq_add_neg]
    _ = ∑ i, ∫ y, partialDeriv i (ballPotentialKernel r s) (x - y) *
          L i (coevaluationMap T v y) a := Finset.sum_congr rfl fun i _ => by
        rw [partialDeriv_ballPotential_sub_eq_integral hr hs hCv, ← (L i).integral_comp_comm (hi i),
          eval_integral fun a => ((L i).integrable_comp (hi i)).eval a]
        simp
    _ = _ := by
        rw [← integral_finsetSum _ fun i _ => by
          simpa using ((L i).integrable_comp (hi i)).eval a, h.density_eq]
        refine integral_congr_ae (.of_forall fun y => ?_)
        simp only [hcol, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.mul_sum, Finset.sum_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring

end BVTheory.GaugeFixing.IsFlat
