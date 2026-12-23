/-
Sums of inverse radii in the tube about a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Period
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.FrameVolumeImageBound
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Inverse radii in a tube

The second derivatives in narrow tubes are of the size of the inverse of the radius, up to this
radius.  The integral of their square over the three-manifold is bounded.

## Main results

* `EmbeddedContact.Flat.IsContactTube.exists_weight`: the bound for the integral.
-/

open MeasureTheory Set Manifold
open scoped ContDiff Manifold ENNReal

noncomputable section

namespace EmbeddedContact.Flat

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {T ρ : ℝ} {Ψ : ℝ × ℂ → M} {H : ℝ × ℂ → ℝ}

/-- **The square of a sum of inverse radii** in a tube has a bounded integral. -/
theorem IsContactTube.exists_weight (h : IsContactTube α T ρ Ψ H) (hT : 0 < T)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {r : ℝ} (hr : r < ρ) (C : ℝ) :
    ∃ K, ∀ R : Finset ℝ, R.card ≤ C → (∀ s ∈ R, 0 < s) → ∃ g : M → ℝ, (∀ x, 0 ≤ g x) ∧
      MemLp g 2 (frameVolume e) ∧ ∫ x, g x ^ 2 ∂frameVolume e ≤ K ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ ≤ r → ∑ s ∈ R with ‖p.2‖ ≤ 2 * s, s⁻¹ ≤ g (Ψ p) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hopen : IsOpen {q : ℝ × ℂ | ‖q.2‖ < ρ} := isOpen_lt (by fun_prop) continuous_const
  let B (s : ℝ) : Set (ℝ × ℂ) := Icc 0 T ×ˢ Metric.closedBall 0 (min (2 * s) r)
  have hB (s : ℝ) : IsCompact (B s) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hK : IsCompact (Icc 0 T ×ˢ Metric.closedBall (0 : ℂ) r) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  have hsub : Icc 0 T ×ˢ Metric.closedBall (0 : ℂ) r ⊆ {q : ℝ × ℂ | ‖q.2‖ < ρ} := fun q hq =>
    (mem_closedBall_zero_iff.1 hq.2).trans_lt hr
  obtain ⟨D, hD, hDB⟩ := exists_frameVolume_image_le he
    ((volume : Measure ℝ).prod (volume : Measure ℂ))
    (ContinuousLinearEquiv.ofFinrankEq (by simp)) hK fun p hp =>
      h.contMDiffOn.contMDiffAt (hopen.mem_nhds (hsub hp))
  have hm (s : ℝ) : IsCompact (Ψ '' B s) := (hB s).image_of_continuousOn
    (h.contMDiffOn.continuousOn.mono fun q hq => (mem_closedBall_zero_iff.1 hq.2).trans_lt
      ((min_le_right _ _).trans_lt hr))
  have hv (s : ℝ) (hs : 0 < s) :
      (frameVolume e).real (Ψ '' B s) * s⁻¹ ^ 2 ≤ D.toReal * (T * (4 * Real.pi)) := by
    have h1 : frameVolume e (Ψ '' B s) ≤
        D * (ENNReal.ofReal T * (ENNReal.ofReal (2 * s) ^ 2 * NNReal.pi)) := by
      refine (hDB (B s) (prod_mono subset_rfl (Metric.closedBall_subset_closedBall
        (min_le_right _ _))) (hB s)).trans ?_
      rw [Measure.prod_prod, Real.volume_Icc, sub_zero, Complex.volume_closedBall]
      gcongr
      exact min_le_left _ _
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hD (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top))) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hT.le, ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal,
      NNReal.coe_real_pi] at h2
    refine (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans_eq ?_
    field_simp
    ring
  refine ⟨C ^ 2 * (D.toReal * (T * (4 * Real.pi))), fun R hR hR0 =>
    ⟨fun x => ∑ s ∈ R, (Ψ '' B s).indicator (fun _ => s⁻¹) x, fun x => ?_, ?_, ?_, fun p hp => ?_⟩⟩
  · exact Finset.sum_nonneg fun s hs => indicator_nonneg (fun _ _ => (inv_pos.2 (hR0 s hs)).le) x
  · exact memLp_finsetSum R fun s _ => memLp_indicator_const 2 (hm s).measurableSet s⁻¹
      (Or.inr (hm s).measure_lt_top.ne)
  · have h1 (s : ℝ) (x : M) : (Ψ '' B s).indicator (fun _ => s⁻¹) x ^ 2 =
        (Ψ '' B s).indicator (fun _ => s⁻¹ ^ 2) x := by
      by_cases hx : x ∈ Ψ '' B s <;> simp [hx]
    have h2 (s : ℝ) : Integrable ((Ψ '' B s).indicator fun _ => s⁻¹ ^ 2) (frameVolume e) :=
      (integrable_const _).indicator (hm s).measurableSet
    calc _ ≤ ∫ x, R.card * ∑ s ∈ R, (Ψ '' B s).indicator (fun _ => s⁻¹ ^ 2) x ∂frameVolume e := by
          refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _)
            ((integrable_finsetSum R fun s _ => h2 s).const_mul _) (.of_forall fun x => ?_)
          simp only [← h1]
          exact sq_sum_le_card_mul_sum_sq
      _ = R.card * ∑ s ∈ R, (frameVolume e).real (Ψ '' B s) * s⁻¹ ^ 2 := by
          rw [integral_const_mul, integral_finsetSum R fun s _ => h2 s]
          simp only [integral_indicator_const _ (hm _).measurableSet, smul_eq_mul]
      _ ≤ R.card * (R.card * (D.toReal * (T * (4 * Real.pi)))) := by
          gcongr
          exact (Finset.sum_le_card_nsmul R _ _ fun s hs => hv s (hR0 s hs)).trans_eq
            (nsmul_eq_mul _ _)
      _ ≤ _ := by
          rw [← mul_assoc, ← sq]
          gcongr
  · rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun s hs => ?_
    split_ifs with hps
    · obtain ⟨t, ht, h1⟩ := h.exists_mem_Ioc hT (hp.trans_lt hr)
      rw [indicator_of_mem]
      exact ⟨(t, p.2), ⟨Ioc_subset_Icc_self ht, mem_closedBall_zero_iff.2 (le_min hps hp)⟩, h1⟩
    · exact indicator_nonneg (fun _ _ => (inv_pos.2 (hR0 s hs)).le) _

end EmbeddedContact.Flat
