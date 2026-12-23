/-
Scalar matrices lie on several maximal tori of the general linear group of rank two.
-/
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoFrobenius

/-!
# The maximal tori of `GL₂` through the scalar matrices

A scalar matrix lies on every conjugate of the diagonal torus of `GL₂`, for example on the torus of
the upper triangular matrices with `x₀₁ = x₁₁ - x₀₀`.  So it is not regular.

## Main results

* `ComplementaryLemmas.GLTwoFrobenius.minimal_isTorus_conj`: the conjugate torus is a maximal torus.
* `ComplementaryLemmas.GLTwoFrobenius.exists_minimal_isTorus_ne_diag`: it contains the scalar matrices.
-/

noncomputable section

open scoped TensorProduct
open HopfAlgebra HopfPoint HopfAlgebra.IsOppositeBorelPair

namespace ComplementaryLemmas.GLTwoFrobenius

variable (k : Type) [Field k]

/-- The entries of the generic matrix conjugated by a unitriangular matrix. -/
def conjEntry (i j : Fin 2) : GLTwo k :=
  !![GLTwo.x 0 0 - GLTwo.x 1 0, GLTwo.x 0 0 + GLTwo.x 0 1 - GLTwo.x 1 0 - GLTwo.x 1 1;
    GLTwo.x 1 0, GLTwo.x 1 0 + GLTwo.x 1 1] i j

/-- The conjugated entries are the entries of `GL₂` in other coordinates. -/
theorem exists_bialgEquiv_conjEntry :
    ∃ e : GLTwo k ≃ₐc[k] k ⊗[k] GLTwo k, ∀ i j, e (conjEntry k i j) = 1 ⊗ₜ GLTwo.x i j := by
  refine GLTwoTorus.exists_bialgEquiv (fun i j => ?_) (fun i j => ?_) ?_ (fun v hv => ?_)
    fun f hf => GLTwo.algHom_ext fun i j => ?_
  · fin_cases i <;> fin_cases j <;>
      simp [conjEntry, GLTwo.comul_x, Fin.sum_univ_two, TensorProduct.add_tmul,
        TensorProduct.tmul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub] <;> abel
  · fin_cases i <;> fin_cases j <;> simp [conjEntry, GLTwo.counit_x]
  · refine IsUnit.of_mul_eq_one GLTwo.dinv ?_
    rw [← GLTwo.det_mul_dinv (k := k)]
    simp only [conjEntry, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · refine ⟨GLTwo.lift (fun i j => !![v 0 0 + v 1 0, v 0 1 + v 1 1 - v 0 0 - v 1 0;
      v 1 0, v 1 1 - v 1 0] i j) ?_, fun i j => ?_⟩
    · convert hv using 1
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    · fin_cases i <;> fin_cases j <;> simp [conjEntry]
  · have h00 := hf 0 0
    have h01 := hf 0 1
    have h10 := hf 1 0
    have h11 := hf 1 1
    simp only [conjEntry, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add, map_sub] at h00 h01 h10 h11
    change f (GLTwo.x i j) = GLTwo.x i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · linear_combination h00 + h10
    · linear_combination h01 - h00 + h11 - h10
    · exact h10
    · linear_combination h11 - h10

/-- The diagonal torus, conjugated by a unitriangular matrix, is a maximal torus. -/
theorem minimal_isTorus_conj [IsAlgClosed k] : Minimal (IsTorus k) (Ideal.span
    {GLTwo.x 0 0 + GLTwo.x 0 1 - GLTwo.x 1 0 - GLTwo.x 1 1, (GLTwo.x 1 0 : GLTwo k)}) := by
  obtain ⟨e, he⟩ := exists_bialgEquiv_conjEntry k
  simpa [conjEntry] using GLTwoTorus.minimal_isTorus_diag e he

/-- **The scalar matrices lie on a maximal torus other than the diagonal one.** -/
theorem exists_minimal_isTorus_ne_diag [IsAlgClosed k] : ∃ T : Ideal (GLTwo k),
    Minimal (IsTorus k) T ∧ T ≠ Ideal.span {GLTwo.x 0 1, GLTwo.x 1 0} ∧
      ∀ g : GLTwo k →ₐ[k] k, g (GLTwo.x 0 1) = 0 → g (GLTwo.x 1 0) = 0 →
        g (GLTwo.x 0 0) = g (GLTwo.x 1 1) → ∀ a ∈ T, g a = 0 := by
  refine ⟨_, minimal_isTorus_conj k, fun h => ?_, fun g h01 h10 h => forall_mem_span_iff.2 ?_⟩
  · obtain ⟨c, hc⟩ := (Set.toFinite ({0, 1} : Set k)).exists_notMem
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
    let g : GLTwo k →ₐ[k] k := GLTwo.lift (fun i j => !![1, 0; 0, c] i j) (by simpa using hc.1)
    have hg : ∀ a ∈ Ideal.span {(GLTwo.x 0 1 : GLTwo k), GLTwo.x 1 0}, g a = 0 :=
      forall_mem_span_iff.2 (by rintro _ (rfl | rfl) <;> simp [g])
    have h' := hg _ (h ▸ Ideal.subset_span (Set.mem_insert _ _))
    simp [g, sub_eq_zero] at h'
    exact hc.2 h'.symm
  · rintro _ (rfl | rfl)
    · simp [h01, h10, h]
    · exact h10

end ComplementaryLemmas.GLTwoFrobenius
