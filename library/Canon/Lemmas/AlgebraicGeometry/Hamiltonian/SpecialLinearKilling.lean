/-
The Killing form of the Lie algebra of `SL_n`.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearPrincipal
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Trace

/-!
# The Killing form of `𝔰𝔩_n`

The adjoint action of a traceless matrix on all matrices kills the scalars and preserves the
traceless ones, so the Killing form is the trace of its square on all matrices, `2 n` times the
trace form, and it is nondegenerate.

## Main results

* `ComplexAlgebraicGroup.SpecialLinearLie.killingForm_apply`: the Killing form is `2 n` times the
  trace form.
* `ComplexAlgebraicGroup.SpecialLinearLie.isSemisimple`: `𝔰𝔩_n` is semisimple.
-/

noncomputable section

open HopfAlgebra Matrix Module

namespace ComplexAlgebraicGroup.SpecialLinearLie

variable {n : ℕ}

/-- The commutators with two matrices compose to an operator of trace
`2 n tr (x y) - 2 tr x tr y`. -/
theorem trace_commutator_comp (x y : Matrix (Fin n) (Fin n) ℂ) :
    LinearMap.trace ℂ _ ((LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x) ∘ₗ
      (LinearMap.mulLeft ℂ y - LinearMap.mulRight ℂ y)) =
        2 * n * (x * y).trace - 2 * x.trace * y.trace := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Matrix.stdBasis ℂ (Fin n) (Fin n)), Matrix.trace]
  have key : ∀ i j : Fin n,
      ((LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x) ∘ₗ
        (LinearMap.mulLeft ℂ y - LinearMap.mulRight ℂ y)) (Matrix.single i j 1) i j =
          (x * y) i i + (y * x) j j - x i i * y j j - y i i * x j j := fun i j ↦ by
    simp [Matrix.mul_apply, Matrix.single, Finset.sum_ite_eq, ite_and,
      mul_sub, sub_mul]
    ring
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_prod_type,
    Matrix.stdBasis_eq_single]
  simp only [show ∀ (M : Matrix (Fin n) (Fin n) ℂ) i j,
    (Matrix.stdBasis ℂ (Fin n) (Fin n)).repr M (i, j) = M i j from
      fun M i j ↦ by simp [Matrix.stdBasis], key, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.sum_mul]
  have hxy : (y * x).trace = (x * y).trace := Matrix.trace_mul_comm y x
  simp only [Matrix.trace, Matrix.diag_apply] at hxy ⊢
  linear_combination (n : ℂ) * hxy

/-- The Killing form of `𝔰𝔩_n` is `2 n` times the trace form. -/
theorem killingForm_apply (ξ η : Lie n) :
    killingForm ℂ (Lie n) ξ η = 2 * n * (mat ξ * mat η).trace := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : Subsingleton (Lie 0) := mat_injective.subsingleton
    have h0 : ξ = 0 := Subsingleton.elim _ _
    simp [h0]
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  let R : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.id - ((n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ).smulRight 1
  have hR : ∀ M, R M = M - ((n : ℂ)⁻¹ * M.trace) • 1 := fun M ↦ rfl
  let P : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Lie n :=
    (matEquiv (n := n)).symm.toLinearMap.comp (R.codRestrict _ fun M ↦ by
      refine LinearMap.mem_ker.2 ?_
      rw [Matrix.traceLinearMap_apply, hR, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul]
      field_simp
      ring)
  have hmP : ∀ M, mat (P M) = R M := fun M ↦ mat_matEquiv_symm _
  have hP : ∀ v, P (mat v) = v := fun v ↦ mat_injective (by
    rw [hmP, hR, trace_mat, mul_zero, zero_smul, sub_zero])
  let D : Lie n → Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ := fun v ↦
    LinearMap.mulLeft ℂ (mat v) - LinearMap.mulRight ℂ (mat v)
  have h : LieAlgebra.ad ℂ (Lie n) ξ ∘ₗ LieAlgebra.ad ℂ (Lie n) η = P ∘ₗ (D ξ ∘ₗ D η ∘ₗ mat) := by
    refine LinearMap.ext fun v ↦ ?_
    have hv : D ξ (D η (mat v)) = mat ⁅ξ, ⁅η, v⁆⁆ := by simp [D, mat_lie]
    simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, hv, hP]
  have hDP : (D ξ ∘ₗ D η ∘ₗ mat) ∘ₗ P = D ξ ∘ₗ D η := LinearMap.ext fun M ↦ congrArg (D ξ) (by
    simp [D, hmP, hR, mul_sub, sub_mul])
  rw [killingForm_apply_apply, h, LinearMap.trace_comp_comm', hDP, trace_commutator_comp,
    trace_mat, trace_mat]
  ring

/-- The trace form of `𝔰𝔩_n` reads the Killing form as `2 n` times the matrix. -/
theorem killingForm_eq_traceDual (ξ : Lie n) :
    killingForm ℂ (Lie n) ξ = traceDual ((2 * n : ℂ) • mat ξ) := by
  refine LinearMap.ext fun η ↦ ?_
  rw [killingForm_apply]
  change _ = (((2 * n : ℂ) • mat ξ) * mat η).trace
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

/-- The Killing form of `𝔰𝔩_n` is nondegenerate. -/
theorem isKilling : LieAlgebra.IsKilling ℂ (Lie n) := by
  refine ⟨(LieSubmodule.eq_bot_iff _).2 fun ξ hξ ↦ mat_injective ?_⟩
  rw [LieIdeal.mem_killingCompl] at hξ
  ext i j
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact i.elim0
  have hn' : (2 * n : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hn.ne')
  obtain ⟨η, hη⟩ := exists_mat_eq (n := n)
    (M := Matrix.single j i 1 - ((if i = j then (1 : ℂ) else 0) * (n : ℂ)⁻¹) • 1) (by
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
        mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), mul_one]
      rcases eq_or_ne i j with rfl | hij
      · simp
      · rw [if_neg hij, Matrix.trace_single_eq_of_ne _ _ _ hij.symm, sub_zero])
  have h := hξ η trivial
  rw [LieModule.traceForm_comm] at h
  have h' : killingForm ℂ (Lie n) ξ η = 0 := h
  rw [killingForm_apply, hη, mul_sub, Matrix.trace_sub, Matrix.mul_smul, mul_one,
    Matrix.trace_smul, trace_mat, smul_zero, sub_zero, Matrix.trace_mul_single] at h'
  simpa using (mul_eq_zero.1 h').resolve_left hn'

/-- The Lie algebra of `SL_n` is semisimple. -/
theorem isSemisimple (n : ℕ) :
    LieAlgebra.IsSemisimple ℂ (HopfAlgebra.PointDerivation ℂ (specialLinear n).functions) := by
  have := isKilling (n := n)
  exact LieAlgebra.IsKilling.instSemisimple ℂ (Lie n)

end ComplexAlgebraicGroup.SpecialLinearLie

end
