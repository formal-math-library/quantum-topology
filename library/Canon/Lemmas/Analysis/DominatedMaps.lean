/-
Linear maps into Hilbert spaces that bound each other.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Linear maps that bound each other

If a linear map `P` is bounded by a linear map `D` into a Hilbert space, then `P` is the composite
of `D` with a bounded operator. In particular, families of vectors in two Hilbert spaces with the
same inner products belong to each other under a partial isometry.

## Main results

* `LinearMap.exists_clm_apply_eq`: the bounded operator.
* `exists_clm_of_inner_eq`: the partial isometry.
-/

open ContinuousLinearMap
open scoped RealInnerProductSpace

noncomputable section

variable {E H H' : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup H']

/-- **A linear map that is bounded by another one** is the composite with a bounded operator. -/
theorem LinearMap.exists_clm_apply_eq [NormedSpace ℝ H'] [CompleteSpace H'] (D : E →ₗ[ℝ] H)
    (P : E →ₗ[ℝ] H') {C : ℝ} (hC : 0 ≤ C) (h : ∀ a, ‖P a‖ ≤ C * ‖D a‖) :
    ∃ N : H →L[ℝ] H', (∀ x, ‖N x‖ ≤ C * ‖x‖) ∧ ∀ a, N (D a) = P a := by
  let K : Submodule ℝ H := D.range.topologicalClosure
  have hK : CompleteSpace K := D.range.isClosed_topologicalClosure.completeSpace_coe
  let e : E →ₗ[ℝ] K := D.codRestrict K fun a => D.range.le_topologicalClosure ⟨a, rfl⟩
  have he : DenseRange e := by
    refine Subtype.dense_iff.2 fun u hu => ?_
    rwa [← Set.range_comp]
  refine ⟨(P.extendOfNorm e).comp K.orthogonalProjectionOnto, fun x => ?_, fun a => ?_⟩
  · exact (norm_extendOfNorm_apply_le he C h _).trans
      (mul_le_mul_of_nonneg_left (K.norm_orthogonalProjectionOnto_apply_le x) hC)
  · have h1 : K.orthogonalProjectionOnto (D a) = e a :=
      K.orthogonalProjectionOnto_mem_subspace_eq_self (e a)
    rw [ContinuousLinearMap.comp_apply, h1, extendOfNorm_eq he ⟨C, h⟩]

/-- **Vectors with the same inner products** belong to each other under a partial isometry. -/
theorem exists_clm_of_inner_eq [InnerProductSpace ℝ H'] [CompleteSpace H'] {ι : Type*} (v : ι → H)
    (w : ι → H') (h : ∀ i j, ⟪w i, w j⟫ = ⟪v i, v j⟫) : ∃ J : H →L[ℝ] H', (∀ x, ‖J x‖ ≤ ‖x‖) ∧
      (∀ i, J (v i) = w i) ∧ ∀ i x, ⟪w i, J x⟫ = ⟪v i, x⟫ := by
  let D := Finsupp.linearCombination ℝ v
  let P := Finsupp.linearCombination ℝ w
  have h1 (a : ι →₀ ℝ) : ‖P a‖ ≤ 1 * ‖D a‖ := by
    rw [one_mul]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (le_of_eq ?_)
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [D, P, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, h]
  obtain ⟨J, hJ, hJv⟩ := D.exists_clm_apply_eq P zero_le_one h1
  have h2 (i : ι) : J (v i) = w i := by
    simpa [D, P] using hJv (Finsupp.single i 1)
  refine ⟨J, fun x => (hJ x).trans_eq (one_mul _), h2, fun i x => ?_⟩
  have h3 : ‖J.adjoint (w i)‖ ≤ ‖w i‖ := by
    refine (J.adjoint.le_of_opNorm_le (c := 1) ?_ _).trans_eq (one_mul _)
    rw [LinearIsometryEquiv.norm_map]
    exact J.opNorm_le_bound zero_le_one hJ
  have h4 : ‖v i‖ = ‖w i‖ := by
    rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, h]
  have h5 : J.adjoint (w i) = v i := by
    refine sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_
      (sq_nonneg _))))
    rw [norm_sub_sq_real, adjoint_inner_left, h2, real_inner_self_eq_norm_sq, h4]
    nlinarith [norm_nonneg (J.adjoint (w i))]
  rw [← h5, adjoint_inner_left]
