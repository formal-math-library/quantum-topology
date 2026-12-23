/-
The Lie algebra and the smoothness of the special linear groups.
-/
import Canon.RingTheory.HopfAlgebra.PointDerivation
import Canon.RingTheory.HopfAlgebra.SpecialLinearGroup
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Smooth.Basic

/-!
# Tangent vectors of the special linear group as traceless matrices

A tangent vector of `SL_n` at the unit is determined by its values at the entries, these values
form a matrix of trace zero, every such matrix occurs, and the bracket is the commutator.  Over a
noetherian ring `SL_n` is smooth: a matrix of determinant one modulo a square-zero ideal lifts,
as the determinant of any lift is a unit that can be divided out of one row.

## Main results

* `HopfAlgebra.SpecialLinearFunctions.exists_tangent`: traceless matrices are tangent vectors.
* `HopfAlgebra.SpecialLinearFunctions.tangentMatrix_lie`: the bracket is the commutator.
* `HopfAlgebra.SpecialLinearFunctions.smooth`: `SL_n` is smooth.
-/

noncomputable section

open Coalgebra TensorProduct Matrix

namespace HopfAlgebra

namespace SpecialLinearFunctions

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The matrix of the values of a tangent vector at the entries. -/
def tangentMatrix :
    PointDerivation k (SpecialLinearFunctions k n) →ₗ[k] Matrix (Fin n) (Fin n) k where
  toFun ξ := Matrix.of fun i j ↦ PointDerivation.toForm k _ ξ (entry k n i j)
  map_add' ξ η := by ext i j; simp
  map_smul' c ξ := by ext i j; simp

/-- An entry of the matrix of a tangent vector. -/
theorem tangentMatrix_apply (ξ : PointDerivation k (SpecialLinearFunctions k n)) (i j : Fin n) :
    tangentMatrix ξ i j = PointDerivation.toForm k _ ξ (entry k n i j) :=
  rfl

/-- A tangent vector is determined by its matrix. -/
theorem tangentMatrix_injective : Function.Injective (tangentMatrix (k := k) (n := n)) := by
  intro ξ η h
  refine PointDerivation.ext fun a ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ a
  change PointDerivation.toForm k _ ξ (mk k n p) = PointDerivation.toForm k _ η (mk k n p)
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul,
      map_smul, PointDerivation.toForm_one, PointDerivation.toForm_one]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p ij hp =>
    rw [map_mul, PointDerivation.toForm_mul, PointDerivation.toForm_mul, hp]
    exact congrArg₂ (· + ·) (congrArg _ (congrFun (congrFun h ij.1) ij.2)) rfl

/-- The bracket of tangent vectors is the commutator of their matrices. -/
theorem tangentMatrix_lie (ξ η : PointDerivation k (SpecialLinearFunctions k n)) :
    tangentMatrix ⁅ξ, η⁆ =
      tangentMatrix ξ * tangentMatrix η - tangentMatrix η * tangentMatrix ξ := by
  ext i j
  have hc : comul (R := k) (entry k n i j) = ∑ l, entry k n i l ⊗ₜ[k] entry k n l j :=
    comulAlg_entry k n i j
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [tangentMatrix_apply]
  rw [PointDerivation.toForm_lie, LinearMap.convMul_apply, LinearMap.convMul_apply, hc]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]

/-- The matrix `1 + ε M` over the dual numbers. -/
def dualMatrix (M : Matrix (Fin n) (Fin n) k) : Matrix (Fin n) (Fin n) (DualNumber k) :=
  1 + (DualNumber.eps : DualNumber k) • M.map (algebraMap k (DualNumber k))

/-- The determinant of `1 + ε M` is `1 + ε tr M`. -/
theorem det_dualMatrix (M : Matrix (Fin n) (Fin n) k) :
    (dualMatrix M).det = 1 + (DualNumber.eps : DualNumber k) * algebraMap k (DualNumber k) M.trace := by
  rw [dualMatrix, Matrix.det_one_add_smul, sq, DualNumber.eps_mul_eps, mul_zero, add_zero,
    mul_comm]
  congr 2
  simp [Matrix.trace, map_sum]

/-- The point of `SL_n` with values in the dual numbers of a tangent vector. -/
theorem exists_dualPoint (ξ : PointDerivation k (SpecialLinearFunctions k n)) :
    ∃ F : SpecialLinearFunctions k n →ₐ[k] DualNumber k,
      ∀ a, F a = TrivSqZeroExt.inl (counit a) +
        TrivSqZeroExt.inr (PointDerivation.toForm k _ ξ a) := by
  refine ⟨AlgHom.ofLinearMap
    ((TrivSqZeroExt.inlAlgHom k k k).toLinearMap ∘ₗ counit +
      (TrivSqZeroExt.inrHom k k) ∘ₗ PointDerivation.toForm k _ ξ) ?_ ?_, fun a ↦ rfl⟩
  · ext <;> simp [PointDerivation.toForm_one]
  · intro a b
    ext
    · simp
    · simp [PointDerivation.toForm_mul, mul_comm]

/-- The matrix of a tangent vector is traceless. -/
theorem trace_tangentMatrix (ξ : PointDerivation k (SpecialLinearFunctions k n)) :
    (tangentMatrix ξ).trace = 0 := by
  obtain ⟨F, hF⟩ := exists_dualPoint ξ
  have hN : F.mapMatrix (generic k n) = dualMatrix (tangentMatrix ξ) := by
    ext i j
    · rcases eq_or_ne i j with rfl | h <;>
        simp [dualMatrix, generic, tangentMatrix_apply, TrivSqZeroExt.algebraMap_eq_inl,
          show ∀ i j, counit (R := k) (entry k n i j) = _ from counitAlg_entry k n, *]
    · rcases eq_or_ne i j with rfl | h <;>
        simp [dualMatrix, generic, tangentMatrix_apply, TrivSqZeroExt.algebraMap_eq_inl, *]
  have h := congrArg TrivSqZeroExt.snd (det_dualMatrix (tangentMatrix ξ))
  rw [← hN, ← AlgHom.map_det, det_generic, map_one] at h
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using h.symm

/-- Every traceless matrix is the matrix of a tangent vector. -/
theorem exists_tangent {M : Matrix (Fin n) (Fin n) k} (hM : M.trace = 0) :
    ∃ ξ : PointDerivation k (SpecialLinearFunctions k n), tangentMatrix ξ = M := by
  have hN : (dualMatrix M).det = 1 := by rw [det_dualMatrix, hM, map_zero, mul_zero, add_zero]
  let F := lift (k := k) (dualMatrix M) hN
  have hfst : (TrivSqZeroExt.fstHom k k k).comp F =
      Bialgebra.counitAlgHom k (SpecialLinearFunctions k n) :=
    algHom_ext fun i j ↦ by
      change TrivSqZeroExt.fst (F _) = counitAlg k n _
      rw [counitAlg_entry, lift_entry]
      rcases eq_or_ne i j with rfl | h <;>
        simp [dualMatrix, TrivSqZeroExt.algebraMap_eq_inl, *]
  refine ⟨PointDerivation.mk ((TrivSqZeroExt.sndHom k k) ∘ₗ F.toLinearMap) fun a b ↦ ?_, ?_⟩
  · have ha : ∀ x, (F x).fst = counit (R := k) x := fun x ↦ DFunLike.congr_fun hfst x
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_mul, ha, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  · ext i j
    rw [tangentMatrix_apply, PointDerivation.toForm_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, TrivSqZeroExt.sndHom_apply, lift_entry]
    rcases eq_or_ne i j with rfl | h <;> simp [dualMatrix, TrivSqZeroExt.algebraMap_eq_inl, *]

/-- The special linear group over a noetherian ring is smooth. -/
theorem smooth [IsNoetherianRing k] : Algebra.Smooth k (SpecialLinearFunctions k n) where
  finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  formallySmooth := by
    refine Algebra.FormallySmooth.of_comp_surjective fun B _ _ J hJ f ↦ ?_
    choose N hN using fun i j ↦ Ideal.Quotient.mkₐ_surjective k J (f (entry k n i j))
    suffices h : ∃ N' : Matrix (Fin n) (Fin n) B, N'.det = 1 ∧
        ∀ i j, Ideal.Quotient.mkₐ k J (N' i j) = f (entry k n i j) by
      obtain ⟨N', hdet, hN'⟩ := h
      exact ⟨lift N' hdet, algHom_ext fun i j ↦ by simp only [AlgHom.comp_apply, lift_entry, hN']⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨Matrix.of N, Matrix.det_isEmpty, fun i ↦ i.elim0⟩
    have hdet : Ideal.Quotient.mkₐ k J (Matrix.of N).det = 1 := by
      rw [AlgHom.map_det]
      have : (Ideal.Quotient.mkₐ k J).mapMatrix (Matrix.of N) = f.mapMatrix (generic k n) := by
        ext i j; simp [generic, ← hN i j]
      rw [this, ← AlgHom.map_det, det_generic, map_one]
    have hmem : (Matrix.of N).det - 1 ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      change Ideal.Quotient.mkₐ k J ((Matrix.of N).det - 1) = 0
      rw [map_sub, map_one, hdet, sub_self]
    have hsq : ((Matrix.of N).det - 1) ^ 2 = 0 := by
      have := Ideal.pow_mem_pow hmem 2
      rwa [hJ, Ideal.mem_bot] at this
    refine ⟨(Matrix.of N).updateRow ⟨0, hn⟩
      ((2 - (Matrix.of N).det) • (Matrix.of N) ⟨0, hn⟩), ?_, fun i j ↦ ?_⟩
    · rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      linear_combination -hsq
    · rcases eq_or_ne i ⟨0, hn⟩ with rfl | hi
      · rw [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul, map_mul, map_sub, hdet,
          show (2 : B) = 1 + 1 from one_add_one_eq_two.symm, map_add, map_one, add_sub_cancel_right,
          one_mul]
        exact hN _ _
      · rw [Matrix.updateRow_ne hi]
        exact hN _ _

end SpecialLinearFunctions

end HopfAlgebra
