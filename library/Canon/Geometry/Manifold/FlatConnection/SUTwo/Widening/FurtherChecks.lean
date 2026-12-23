import Canon.Geometry.Manifold.FlatConnection.SUTwo
import Canon.Geometry.Manifold.FlatConnection.SUTwo.Sanity

noncomputable section

namespace FlatConnection.SUTwoFurtherChecks

open Quaternion FlatConnection.Sanity

/-- The Lie algebra `G` of `SU(2)` is the real span of `i, j, k`:
`pureImaginary = span ℝ {i, j, k}`.
Catalogue: qt-not-su-2-as-unit-quaternions. -/
theorem pureImaginary_eq_span : pureImaginary = Submodule.span ℝ {qi, qj, qk} := by
  have hk : qk.re = 0 ∧ qk.imI = 0 ∧ qk.imJ = 0 ∧ qk.imK = 1 := ⟨rfl, rfl, rfl, rfl⟩
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · have hx' : x.re = 0 := hx
    have hx_eq : x = x.imI • qi + x.imJ • qj + x.imK • qk := by
      ext <;> simp only [Quaternion.re_add, Quaternion.re_smul, Quaternion.imI_add,
        Quaternion.imI_smul, Quaternion.imJ_add, Quaternion.imJ_smul, Quaternion.imK_add,
        Quaternion.imK_smul, qi_re, qi_imI, qi_imJ, qi_imK, qj_re, qj_imI, qj_imJ, qj_imK,
        hk.1, hk.2.1, hk.2.2.1, hk.2.2.2, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add, hx']
    rw [hx_eq]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_ <;>
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  · rintro y (rfl | rfl | rfl)
    · exact pureImaginary_ijk.1
    · exact pureImaginary_ijk.2.1
    · exact pureImaginary_ijk.2.2.1

/-- The quaternions `i, j, k` are linearly independent over `ℝ`.
Catalogue: qt-not-su-2-as-unit-quaternions. -/
theorem linearIndependent_qi_qj_qk : LinearIndependent ℝ ![qi, qj, qk] := by
  have hk : qk.imI = 0 ∧ qk.imJ = 0 ∧ qk.imK = 1 := ⟨rfl, rfl, rfl⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have h1 := congrArg (fun q : ℍ[ℝ] => q.imI) hg
  have h2 := congrArg (fun q : ℍ[ℝ] => q.imJ) hg
  have h3 := congrArg (fun q : ℍ[ℝ] => q.imK) hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Quaternion.imI_add, Quaternion.imI_smul, Quaternion.imJ_add,
    Quaternion.imJ_smul, Quaternion.imK_add, Quaternion.imK_smul, qi_imI, qi_imJ, qi_imK, qj_imI,
    qj_imJ, qj_imK, hk.1, hk.2.1, hk.2.2, Quaternion.imI_zero, Quaternion.imJ_zero,
    Quaternion.imK_zero, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add] at h1 h2 h3
  intro i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

end FlatConnection.SUTwoFurtherChecks
