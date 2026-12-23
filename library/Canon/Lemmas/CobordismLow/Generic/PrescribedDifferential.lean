import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Small functions with prescribed differentials at finitely many points

At finitely many points of a finite-dimensional space the differential of a smooth function may be
prescribed, with the function as small as wanted and supported near the points.

## Main results

* `CobordismLow.Generic.exists_fderiv_eq_of_injective`.
-/

open Set Filter Function
open scoped ContDiff Topology

namespace CobordismLow.Generic

/-- A smooth function supported near given distinct points, bounded by a given positive number,
with prescribed differentials at the points. -/
theorem exists_fderiv_eq_of_injective {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] {z : ι → E} (hz : Injective z) (Λ : ι → E →L[ℝ] ℝ)
    {U : ι → Set E} (hU : ∀ i, U i ∈ 𝓝 (z i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h : E → ℝ, ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ ⋃ i, U i ∧
      (∀ y, |h y| ≤ ε) ∧ ∀ i, fderiv ℝ h (z i) = Λ i := by
  classical
  set δ : ℝ := ε / (Fintype.card ι + 1) with hδ
  have hδ₀ : 0 < δ := by positivity
  have hball : ∀ i, ∃ r > 0, ∀ y ∈ Metric.closedBall (z i) r,
      y ∈ U i ∧ |Λ i (y - z i)| < δ ∧ ∀ j, j ≠ i → y ≠ z j := fun i ↦ by
    refine Metric.nhds_basis_closedBall.eventually_iff.1 ((eventually_mem_set.2 (hU i)).and
      ((((Λ i).continuous.comp (continuous_id.sub continuous_const)).abs.continuousAt
        |>.eventually_lt continuousAt_const (by simp [hδ₀])).and (eventually_all.2 fun j ↦ ?_)))
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h ↦ absurd hj h
    · filter_upwards [eventually_ne_nhds (hz.ne (Ne.symm hj))] with y hy _ using hy
  choose r hr hball using hball
  let χ : ∀ i, ContDiffBump (z i) := fun i ↦
    ⟨r i / 2, r i, half_pos (hr i), half_lt_self (hr i)⟩
  let h : E → ℝ := fun y ↦ ∑ i, χ i y * Λ i (y - z i)
  have hχ : ∀ i y, y ∉ Metric.closedBall (z i) (r i) → χ i y = 0 := fun i y hy ↦
    (χ i).zero_of_le_dist (le_of_lt (not_le.1 hy))
  let K : Set E := ⋃ i, Metric.closedBall (z i) (r i)
  have hK : IsCompact K := isCompact_iUnion fun i ↦ isCompact_closedBall _ _
  have hsupp : ∀ y, y ∉ K → h y = 0 := fun y hy ↦ Finset.sum_eq_zero fun i _ ↦ by
    rw [hχ i y fun h' ↦ hy (mem_iUnion.2 ⟨i, h'⟩), zero_mul]
  have htsupp : tsupport h ⊆ K :=
    closure_minimal (fun y hy ↦ by_contra fun h' ↦ hy (hsupp y h')) hK.isClosed
  refine ⟨h, ContDiff.sum fun i _ ↦
      (χ i).contDiff.mul ((Λ i).contDiff.comp (contDiff_id.sub contDiff_const)),
    HasCompactSupport.intro hK hsupp,
    htsupp.trans (iUnion_mono fun i y hy ↦ (hball i y hy).1), fun y ↦ ?_, fun i ↦ ?_⟩
  · refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ δ fun i _ ↦ ?_).trans ?_)
    · by_cases hy : y ∈ Metric.closedBall (z i) (r i)
      · rw [abs_mul, abs_of_nonneg (χ i).nonneg]
        exact (mul_le_of_le_one_left (abs_nonneg _) (χ i).le_one).trans (hball i y hy).2.1.le
      · simp [hχ i y hy, hδ₀.le]
    · rw [nsmul_eq_mul, Finset.card_univ, hδ, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
  · have he : h =ᶠ[𝓝 (z i)] fun y ↦ Λ i y - Λ i (z i) := by
      have hfar : ∀ᶠ y in 𝓝 (z i), ∀ j, j ≠ i → χ j y = 0 := eventually_all.2 fun j ↦ by
        by_cases hj : j = i
        · exact Eventually.of_forall fun _ h ↦ absurd hj h
        · have hmem : z i ∉ Metric.closedBall (z j) (r j) := fun h' ↦
            (hball j _ h').2.2 i (Ne.symm hj) rfl
          filter_upwards [Metric.isClosed_closedBall.isOpen_compl.eventually_mem hmem]
            with y hy _ using hχ j y hy
      filter_upwards [hfar, (χ i).eventuallyEq_one] with y hy hy₁
      show ∑ j, χ j y * Λ j (y - z j) = _
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [hy j hj, zero_mul])
        fun h ↦ absurd (Finset.mem_univ i) h, hy₁, Pi.one_apply, one_mul, map_sub]
    rw [he.fderiv_eq]
    exact ((Λ i).hasFDerivAt.sub_const _).fderiv

end CobordismLow.Generic
