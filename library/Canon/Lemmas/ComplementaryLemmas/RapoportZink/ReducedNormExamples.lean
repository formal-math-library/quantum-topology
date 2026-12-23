/-
Reduced norm forms of matrices and of quaternions.
-/
import Canon.AlgebraicGeometry.RapoportZink.ReducedNorm
import Mathlib.Algebra.QuaternionBasis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.Tactic.FieldSimp

/-!
# Reduced norm forms of matrices and of quaternions

The reduced norm form of matrices `A_1, …, A_m` is the determinant of `∑ X_i A_i`, and that of
quaternions `q_1, …, q_m` is the norm of the quaternion `∑ X_i q_i`.

## Main statements

* `ComplementaryLemmas.isReducedNormForm_matrix`, `ComplementaryLemmas.isReducedNormForm_quaternion`.
-/

open TensorProduct

namespace ComplementaryLemmas

variable {O : Type*} [CommRing O] [IsDomain O] {n m : ℕ}

/-- The extension of a homomorphism `D → M_n(K)` over `O` to `K ⊗ D`. -/
noncomputable def extendToMatrix {O K D : Type*} [CommRing O] [Field K] [Algebra O K] [Ring D]
    [Algebra O D] {n : ℕ} (φ : D →ₐ[O] Matrix (Fin n) (Fin n) K) :
    K ⊗[O] D →ₐ[K] Matrix (Fin n) (Fin n) K :=
  Algebra.TensorProduct.lift (Algebra.ofId K _) φ fun a x => by
    rw [Algebra.ofId_apply]
    exact Algebra.commute_algebraMap_left a (φ x)

theorem extendToMatrix_tmul {O K D : Type*} [CommRing O] [Field K] [Algebra O K] [Ring D]
    [Algebra O D] {n : ℕ} (φ : D →ₐ[O] Matrix (Fin n) (Fin n) K) (a : K) (x : D) :
    extendToMatrix φ (a ⊗ₜ x) = a • φ x := by
  rw [extendToMatrix, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Algebra.smul_def]

/-- The reduced norm form can be read off from a homomorphism to a matrix algebra whose extension
to the algebraic closure is bijective. -/
theorem isReducedNormForm_of_bijective {D : Type*} [Ring D] [Algebra O D]
    (φ : D →ₐ[O] Matrix (Fin n) (Fin n) (AlgebraicClosure (FractionRing O)))
    (hφ : Function.Bijective (extendToMatrix φ)) (b : Fin m → D) (P : MvPolynomial (Fin m) O)
    (h : P.map (algebraMap O (AlgebraicClosure (FractionRing O))) =
      (∑ i, (MvPolynomial.X i : MvPolynomial (Fin m) (AlgebraicClosure (FractionRing O))) •
        (φ (b i)).map MvPolynomial.C).det) :
    IsReducedNormForm O n b P :=
  ⟨AlgEquiv.ofBijective _ hφ, by simp [h, extendToMatrix_tmul]⟩

/-- The reduced norm form of matrices is their determinant form. -/
theorem isReducedNormForm_matrix (A : Fin m → Matrix (Fin n) (Fin n) O) :
    IsReducedNormForm O n A
      (∑ i, (MvPolynomial.X i : MvPolynomial (Fin m) O) • (A i).map MvPolynomial.C).det := by
  refine isReducedNormForm_of_bijective (Algebra.ofId O _).mapMatrix ?_ A _ ?_
  · convert (matrixEquivTensor (Fin n) O (AlgebraicClosure (FractionRing O))).symm.bijective using 1
    refine funext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a M =>
      rw [extendToMatrix_tmul]
      simp [Algebra.ofId_apply, Matrix.map]
    | add x y hx hy => rw [map_add, hx, hy, map_add]
  · rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.sum_apply]

/-- A quaternion basis of `M₂(K)` made from a square root `s` of `a`. -/
def quaternionToMatrix {O K : Type*} [CommRing O] [Field K] [Algebra O K] {a b : O} {s : K}
    (hs : s ^ 2 = algebraMap O K a) :
    QuaternionAlgebra.Basis (Matrix (Fin 2) (Fin 2) K) a 0 b where
  i := !![s, 0; 0, -s]
  j := !![0, algebraMap O K b; 1, 0]
  k := !![0, s * algebraMap O K b; -s, 0]
  i_mul_i := by
    rw [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, Matrix.algebraMap_eq_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [← hs, pow_two]
  j_mul_j := by
    rw [← Algebra.algebraMap_eq_smul_one, Matrix.algebraMap_eq_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.smul_def]
  i_mul_j := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  j_mul_i := by
    rw [zero_smul, zero_sub]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Algebra.smul_def, mul_comm]

open Quaternion in
/-- The matrix of a quaternion. -/
theorem quaternionToMatrix_liftHom {O K : Type*} [CommRing O] [Field K] [Algebra O K] {a b : O}
    {s : K} (hs : s ^ 2 = algebraMap O K a) (q : ℍ[O,a,b]) :
    (quaternionToMatrix (b := b) hs).liftHom q =
      !![algebraMap O K q.re + s * algebraMap O K q.imI,
          algebraMap O K b * (algebraMap O K q.imJ + s * algebraMap O K q.imK);
        algebraMap O K q.imJ - s * algebraMap O K q.imK,
          algebraMap O K q.re - s * algebraMap O K q.imI] := by
  have e : (quaternionToMatrix (b := b) hs).liftHom q = algebraMap O _ q.re +
      q.imI • (quaternionToMatrix (b := b) hs).i + q.imJ • (quaternionToMatrix (b := b) hs).j +
        q.imK • (quaternionToMatrix (b := b) hs).k := rfl
  rw [e, Matrix.algebraMap_eq_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionToMatrix] <;> simp [Algebra.smul_def] <;> ring

open Quaternion in
/-- The extension of the matrices of quaternions to the algebra over `K` is bijective. -/
theorem bijective_quaternionToMatrix {O K : Type*} [CommRing O] [Field K] [Algebra O K] {a b : O}
    {s : K} (hs : s ^ 2 = algebraMap O K a) (h : algebraMap O K (2 * a * b) ≠ 0) :
    Function.Bijective (extendToMatrix (quaternionToMatrix (b := b) hs).liftHom) := by
  have : Nontrivial O := (algebraMap O K).domain_nontrivial
  have hsurj : Function.Surjective (extendToMatrix (quaternionToMatrix (b := b) hs).liftHom) := by
    intro M
    have h2 : (2 : K) ≠ 0 := fun h0 => h (by rw [map_mul, map_mul, map_ofNat, h0]; simp)
    have hb : algebraMap O K b ≠ 0 := fun h0 => h (by simp [h0])
    have h0 : s ≠ 0 := fun h0 => h (by simp [← hs, h0])
    refine ⟨((M 0 0 + M 1 1) / 2) ⊗ₜ ⟨1, 0, 0, 0⟩ + ((M 0 0 - M 1 1) / (2 * s)) ⊗ₜ ⟨0, 1, 0, 0⟩ +
      ((M 0 1 / algebraMap O K b + M 1 0) / 2) ⊗ₜ ⟨0, 0, 1, 0⟩ +
      ((M 0 1 / algebraMap O K b - M 1 0) / (2 * s)) ⊗ₜ ⟨0, 0, 0, 1⟩, ?_⟩
    simp only [map_add, extendToMatrix_tmul, quaternionToMatrix_liftHom]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  refine ⟨?_, hsurj⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f :=
    (extendToMatrix (quaternionToMatrix (b := b) hs).liftHom).toLinearMap) ?_).2 hsurj
  rw [Module.finrank_baseChange, QuaternionAlgebra.finrank_eq_four, Module.finrank_matrix]
  simp

open Quaternion in
/-- The reduced norm form of quaternions. -/
theorem isReducedNormForm_quaternion {a b : O} (h : 2 * a * b ≠ 0) (q : Fin m → ℍ[O,a,b]) :
    IsReducedNormForm O 2 q
      ((∑ i, .C (q i).re * .X i) ^ 2 - .C a * (∑ i, .C (q i).imI * .X i) ^ 2 -
        .C b * (∑ i, .C (q i).imJ * .X i) ^ 2 + .C (a * b) * (∑ i, .C (q i).imK * .X i) ^ 2) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap O (AlgebraicClosure (FractionRing O)) a) two_pos
  refine isReducedNormForm_of_bijective (quaternionToMatrix hs).liftHom
    (bijective_quaternionToMatrix hs ?_) q _ ?_
  · rw [IsScalarTower.algebraMap_apply O (FractionRing O) (AlgebraicClosure (FractionRing O)),
      ne_eq, map_eq_zero, IsFractionRing.to_map_eq_zero_iff]
    exact h
  · simp only [quaternionToMatrix_liftHom]
    rw [Matrix.det_fin_two]
    simp only [Matrix.sum_apply, map_sub, map_add, map_mul, map_pow, map_sum, MvPolynomial.map_C,
      MvPolynomial.map_X, ← hs, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul]
    have e1 (f g h : Fin m → MvPolynomial (Fin m) (AlgebraicClosure (FractionRing O))) (c) :
        ∑ i, f i * (g i + c * h i) = ∑ i, g i * f i + c * ∑ i, h i * f i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 (f g h : Fin m → MvPolynomial (Fin m) (AlgebraicClosure (FractionRing O))) (c) :
        ∑ i, f i * (g i - c * h i) = ∑ i, g i * f i - c * ∑ i, h i * f i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [mul_left_comm _ (MvPolynomial.C (algebraMap O _ b)), ← Finset.mul_sum, e1, e2]
    ring

end ComplementaryLemmas
