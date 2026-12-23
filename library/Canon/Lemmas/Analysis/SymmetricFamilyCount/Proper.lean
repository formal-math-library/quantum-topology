/-
Local compactness of the zeros of a semi-Fredholm map.
-/
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Zeros of a semi-Fredholm map are locally compact

If a vector is bounded by its image under the derivative of a map at a point and under a compact
operator, the zeros in a small closed ball around the point form a compact set.

## Main results

* `SymmetricFamilyCount.exists_isCompact_zeros`: the zeros in a small closed ball are compact.
-/

open Set Filter Topology Metric

namespace SymmetricFamilyCount

variable {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Local compactness of zeros.**  If `‖p‖ ≤ C (‖L p‖ + ‖Q p‖)` for the strict derivative `L`
of `Ψ` at `p₀` and a compact `Q`, then near `p₀` the zeros in a small closed ball are compact;
the ball may be taken inside any given neighbourhood. -/
theorem exists_isCompact_zeros {Ψ : E → Y} {L : E →L[ℝ] Y} {Q : E →L[ℝ] Z} {p₀ : E}
    (hΨ : HasStrictFDerivAt Ψ L p₀) (hQ : IsCompactOperator Q) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ p, ‖p‖ ≤ C * (‖L p‖ + ‖Q p‖)) {U : Set E} (hU : U ∈ 𝓝 p₀)
    (hcont : ContinuousOn Ψ U) :
    ∃ r > 0, closedBall p₀ r ⊆ U ∧ IsCompact (closedBall p₀ r ∩ Ψ ⁻¹' {0}) := by
  have hε : (0 : ℝ) < (2 * (C + 1))⁻¹ := by positivity
  have hcmp : ∀ᶠ q in 𝓝 (p₀, p₀), ‖Ψ q.1 - Ψ q.2 - L (q.1 - q.2)‖ ≤
      (2 * (C + 1))⁻¹ * ‖q.1 - q.2‖ := hΨ.isLittleO.def hε
  obtain ⟨O₁, hO₁, O₂, hO₂, hsub⟩ := mem_nhds_prod_iff.1 hcmp
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (inter_mem hO₁ hO₂) hU)
  refine ⟨r, hr, hrsub.trans inter_subset_right, IsSeqCompact.isCompact fun u hu => ?_⟩
  obtain ⟨S, hS, hQS⟩ := hQ.image_closedBall_subset_compact (‖p₀‖ + r)
  obtain ⟨y, -, φ, hφ, hy⟩ := hS.tendsto_subseq (x := fun n => Q (u n)) fun n => hQS ⟨u n, by
    rw [mem_closedBall_zero_iff]
    have := mem_closedBall.1 (hu n).1
    rw [dist_eq_norm] at this
    linarith [norm_le_insert' (u n) p₀], rfl⟩
  have hlow : ∀ m n, dist (u m) (u n) ≤ 2 * C * dist (Q (u m)) (Q (u n)) := by
    intro m n
    have he : ‖Ψ (u m) - Ψ (u n) - L (u m - u n)‖ ≤ (2 * (C + 1))⁻¹ * ‖u m - u n‖ :=
      @hsub (u m, u n) ⟨(hrsub (hu m).1).1.1, (hrsub (hu n).1).1.2⟩
    rw [show Ψ (u m) = 0 from (hu m).2, show Ψ (u n) = 0 from (hu n).2, sub_zero, zero_sub,
      norm_neg] at he
    have hb := h (u m - u n)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    have hhalf : C * ((2 * (C + 1))⁻¹ * ‖u m - u n‖) ≤ ‖u m - u n‖ / 2 := by
      rw [← mul_assoc, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      field_simp
      linarith
    nlinarith [mul_le_mul_of_nonneg_left he hC]
  have hc : CauchySeq fun n => u (φ n) := by
    have hcy := hy.cauchySeq
    rw [Metric.cauchySeq_iff] at hcy ⊢
    intro ε hεpos
    obtain ⟨N, hN⟩ := hcy (ε / (2 * C + 1)) (by positivity)
    refine ⟨N, fun m hm n hn => (hlow _ _).trans_lt ?_⟩
    have := hN m hm n hn
    simp only [Function.comp_apply] at this
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [dist_nonneg (x := Q (u (φ m))) (y := Q (u (φ n)))]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  have hamem : a ∈ closedBall p₀ r :=
    isClosed_closedBall.mem_of_tendsto ha (Eventually.of_forall fun n => (hu (φ n)).1)
  refine ⟨a, ⟨hamem, ?_⟩, φ, hφ, ha⟩
  have hlim := ((hcont.mono (hrsub.trans inter_subset_right)) a hamem).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall fun n => (hu (φ n)).1⟩)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => ((hu (φ n)).2).symm)

end SymmetricFamilyCount
