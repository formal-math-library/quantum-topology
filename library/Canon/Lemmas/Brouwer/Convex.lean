import Canon.Lemmas.Brouwer.FixedPoint

/-!
# Brouwer's fixed point theorem for convex sets

A continuous map of a nonempty compact convex set of a finite-dimensional space into itself has a
fixed point: the set is a retract of a ball, by the nearest point.

## Main results

* `KashaevVolumeConjecture.exists_retraction_of_convex`
* `KashaevVolumeConjecture.exists_fixedPoint_of_convex`
* `KashaevVolumeConjecture.exists_mem_Icc_forall_sign`: the sides of a box and a vector field.
-/

open Set Metric
open scoped RealInnerProductSpace

namespace KashaevVolumeConjecture

/-- The nearest point of a complete convex set depends continuously on the point. -/
theorem exists_retraction_of_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} (hK : Convex ℝ K) (hc : IsComplete K) (hne : K.Nonempty) :
    ∃ P : E → E, Continuous P ∧ (∀ x, P x ∈ K) ∧ ∀ x ∈ K, P x = x := by
  choose P hP hP' using exists_norm_eq_iInf_of_complete_convex hne hc hK
  have h (u : E) := (norm_eq_iInf_iff_real_inner_le_zero hK (hP u)).1 (hP' u)
  refine ⟨P, (LipschitzWith.of_dist_le_mul (K := 1) fun u v => ?_).continuous, hP, fun x hx => ?_⟩
  · have h3 : ‖P u - P v‖ ^ 2 ≤ ⟪u - v, P u - P v⟫ := by
      have h1 := h u _ (hP v)
      have h2 := h v _ (hP u)
      rw [← neg_sub (P u) (P v), inner_neg_right] at h1
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left] at h1 h2 ⊢
      linarith
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
    nlinarith [real_inner_le_norm (u - v) (P u - P v), norm_nonneg (P u - P v), norm_nonneg (u - v)]
  · have h1 := h x x hx
    rw [real_inner_self_eq_norm_sq, sq_nonpos_iff, norm_eq_zero, sub_eq_zero] at h1
    exact h1.symm

/-- **Brouwer's fixed point theorem** for compact convex sets. -/
theorem exists_fixedPoint_of_convex {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [T2Space E] [Module ℝ E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : Convex ℝ K) (hc : IsCompact K) (hne : K.Nonempty) {F : E → E}
    (hF : ContinuousOn F K) (hm : MapsTo F K K) : ∃ x ∈ K, F x = x := by
  let L := toEuclidean (E := E)
  have hc' : IsCompact (L '' K) := hc.image L.continuous
  obtain ⟨P, hP, hPK, hPx⟩ := exists_retraction_of_convex (hK.linear_image L.toLinearMap)
    hc'.isComplete (hne.image L)
  obtain ⟨R, hR⟩ := hc'.isBounded.exists_norm_le
  have hR' : 0 < max R 1 := by positivity
  have hPL (x) : L.symm (P x) ∈ K := by
    obtain ⟨y, hy, h⟩ := hPK x
    rw [← h]
    simpa using hy
  have hFc : Continuous fun x => F (L.symm (P (max R 1 • x))) :=
    hF.comp_continuous (by fun_prop) fun _ => hPL _
  obtain ⟨x, -, hx⟩ := Brouwer.exists_fixedPoint_closedBall
    (f := fun x => (max R 1)⁻¹ • L (F (L.symm (P (max R 1 • x)))))
    ((continuous_const_smul _).comp (L.continuous.comp hFc)).continuousOn fun x _ => by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR'.le,
        inv_mul_le_one₀ hR']
      exact (hR _ (mem_image_of_mem L (hm (hPL _)))).trans (le_max_left _ _)
  have h1 : L (F (L.symm (P (max R 1 • x)))) = max R 1 • x := by
    conv_rhs => rw [← hx]
    exact (smul_inv_smul₀ hR'.ne' _).symm
  have h2 : P (max R 1 • x) = max R 1 • x :=
    hPx _ (h1 ▸ mem_image_of_mem L (hm (hPL _)))
  exact ⟨_, hPL _, L.injective (by rw [h1, ContinuousLinearEquiv.apply_symm_apply, h2])⟩

/-- A continuous vector field on a box has a zero, or it points outwards at a point of the boundary:
**Brouwer's theorem for a variational inequality.** -/
theorem exists_mem_Icc_forall_sign {ι : Type*} [Fintype ι] {a b : ι → ℝ} (h : a ≤ b)
    {G : (ι → ℝ) → ι → ℝ} (hG : Continuous G) :
    ∃ x ∈ Icc a b, ∀ i, (x i < b i → 0 ≤ G x i) ∧ (a i < x i → G x i ≤ 0) := by
  obtain ⟨x, hx, hF⟩ := exists_fixedPoint_of_convex (convex_Icc a b) isCompact_Icc
    (nonempty_Icc.2 h) (F := fun x i => max (a i) (min (b i) (x i - G x i)))
    (by fun_prop) fun x _ => ⟨fun i => le_max_left _ _, fun i => max_le (h i) (min_le_left _ _)⟩
  refine ⟨x, hx, fun i => ?_⟩
  have h1 : max (a i) (min (b i) (x i - G x i)) = x i := congrFun hF i
  refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · by_contra! h3
    exact ((lt_min h2 (by linarith)).trans_le (le_max_right (a i) _)).ne' h1
  · by_contra! h3
    exact (max_lt h2 ((min_le_right (b i) _).trans_lt (by linarith))).ne h1

end KashaevVolumeConjecture
