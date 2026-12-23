/-
The contractions of a weighted algebra on its tensor product with an exterior algebra.
-/
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Double
import Canon.Lemmas.FieldTheory.WeightedAlgebra.GaugeFixing
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Contractions of the tensor product with an exterior algebra

Contractions `κ i` of a weighted algebra give the contractions `κ i ⊗ 1` of its tensor product with
the exterior algebra on `θ` and `ξ`, hence a gauge fixing of the theory of the tensor product.

## Main definitions

* `BVTheory.WeightedAlgebra.doubleMatrix`: the matrix of `L ⊗ 1`.
* `BVTheory.WeightedAlgebra.Contractions.double`: the contractions `κ i ⊗ 1`.
-/

noncomputable section

open scoped Kronecker

namespace BVTheory.WeightedAlgebra

variable {n : ℕ} (A : WeightedAlgebra n)

/-- The matrix of `L ⊗ 1` on the tensor product. -/
def doubleMatrix : Matrix (Fin A.size) (Fin A.size) ℝ →+*
    Matrix (Fin A.double.size) (Fin A.double.size) ℝ :=
  (Matrix.reindexRingEquiv ℝ (finProdFinEquiv (m := A.size) (n := 4))).toRingHom.comp
    { toFun := (· ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℝ))
      map_one' := Matrix.one_kronecker_one
      map_mul' := fun L M => by rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      map_zero' := Matrix.zero_kronecker _
      map_add' := fun L M => Matrix.add_kronecker _ _ _ }

theorem doubleMatrix_apply (L : Matrix (Fin A.size) (Fin A.size) ℝ) (a b : Fin A.double.size) :
    A.doubleMatrix L a b = L (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 *
      if (finProdFinEquiv.symm a).2 = (finProdFinEquiv.symm b).2 then 1 else 0 :=
  congrArg (L (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 * ·)
    (Matrix.one_apply (i := (finProdFinEquiv.symm a).2) (j := (finProdFinEquiv.symm b).2))

/-- The multiplication with an element of degree one on the tensor product. -/
theorem genMatrix_double (i : Fin n) :
    A.double.genMatrix i = A.doubleMatrix (A.genMatrix i) := by
  ext a b
  refine Eq.trans ?_ (A.doubleMatrix_apply _ _ _).symm
  refine (A.sum_adjoin fun g => A.adjoinGen i.castSucc g *
    A.adjoinMul g (finProdFinEquiv.symm b) (finProdFinEquiv.symm a)).trans ?_
  refine (A.sum_adjoinGen_castSucc i _ _).trans (congrArg _ ?_)
  simp only [eq_comm]

/-- The sign of a basis element of the tensor product. -/
theorem parity_double (b : Fin A.double.size) : A.double.parity b =
    A.parity (finProdFinEquiv.symm b).1 * (-1) ^ extDegree (finProdFinEquiv.symm b).2 :=
  zpow_add₀ (by norm_num) _ _

/-- The pairing on the tensor product. -/
theorem pairingConst_double (b c : Fin A.double.size) : A.double.pairingConst b c =
    (-1) ^ (extDegree (finProdFinEquiv.symm b).2 * (1 + A.degree (finProdFinEquiv.symm c).1)) *
      A.pairingConst (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm c).1 *
        extMul (finProdFinEquiv.symm b).2 (finProdFinEquiv.symm c).2 3 := by
  have h : ∑ e, A.double.mul b c e * A.double.counit e = _ :=
    (finProdFinEquiv.symm.sum_comp fun e => A.adjoinMul (finProdFinEquiv.symm b)
      (finProdFinEquiv.symm c) e * A.adjoinElement A.counit 3 e).trans
        ((Fintype.sum_prod_type _).trans (A.sum_adjoinMul_mul_counit _ _))
  rw [pairingConst, h, parity_double, pairingConst, mul_add, mul_one, zpow_add₀ (by norm_num)]
  ring

variable {A}

/-- **The contractions `κ i ⊗ 1`** of the tensor product. -/
def Contractions.double (K : A.Contractions) : A.double.Contractions where
  matrix i := A.doubleMatrix (K.matrix i)
  degree_matrix i a b h := by
    rw [doubleMatrix_apply] at h
    have h1 := K.degree_matrix i _ _ (left_ne_zero_of_mul h)
    have h2 := by_contra fun h' => right_ne_zero_of_mul h (if_neg h')
    show A.degree _ + extDegree _ + 1 = A.degree _ + extDegree _
    rw [← h1, h2]
    ring
  matrix_anticomm i j := by
    rw [← map_mul, ← map_mul, ← map_add, K.matrix_anticomm, map_zero]
  genMatrix_anticomm i j := by
    rw [genMatrix_double, genMatrix_double]
    simp only [← map_mul, ← map_add, K.genMatrix_anticomm]
    split_ifs
    · exact map_ofNat _ 2
    · exact map_zero _
  transpose_mul_pairing i := by
    ext b c
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply, pairingConst_double, parity_double]
    refine (Finset.sum_congr rfl fun a _ => congrArg (· * _) (A.doubleMatrix_apply _ a b)).trans
      (Eq.trans ?_ (congrArg _ (Finset.sum_congr rfl fun a _ =>
        congrArg (_ * ·) (A.doubleMatrix_apply _ a c))).symm)
    generalize finProdFinEquiv.symm b = b
    generalize finProdFinEquiv.symm c = c
    have h := congrFun (congrFun (K.transpose_mul_pairing i) b.1) c.1
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply, Matrix.mul_apply] at h
    simp only [Matrix.transpose_apply, Matrix.of_apply] at h
    have e (a : Fin A.size) : (-1 : ℝ) ^ extDegree b.2 * (-1) ^ (extDegree b.2 * (1 + A.degree a)) *
        K.matrix i a c.1 = (-1) ^ (extDegree b.2 * (1 + A.degree c.1)) * K.matrix i a c.1 := by
      by_cases h0 : K.matrix i a c.1 = 0
      · rw [h0, mul_zero, mul_zero]
      · rw [← K.degree_matrix i a c.1 h0, ← zpow_add₀ (by norm_num)]
        refine congrArg (· * _) ?_
        ring_nf
    refine (A.sum_adjoin fun a => K.matrix i a.1 b.1 * (if a.2 = b.2 then 1 else 0) *
      ((-1) ^ (extDegree a.2 * (1 + A.degree c.1)) * A.pairingConst a.1 c.1 *
        extMul a.2 c.2 3)).trans ?_
    refine Eq.trans ?_ (congrArg _ (A.sum_adjoin fun a =>
      ((-1) ^ (extDegree b.2 * (1 + A.degree a.1)) * A.pairingConst b.1 a.1 * extMul b.2 a.2 3) *
        (K.matrix i a.1 c.1 * if a.2 = c.2 then 1 else 0))).symm
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    have h' := congrArg ((-1 : ℝ) ^ (extDegree b.2 * (1 + A.degree c.1)) * extMul b.2 c.2 3 * ·) h
    simp only [Finset.mul_sum] at h' ⊢
    refine (Finset.sum_congr rfl fun a _ => ?_).trans
      (h'.trans (Finset.sum_congr rfl fun a _ => ?_))
    · ring
    · linear_combination -(A.parity b.1 * A.pairingConst b.1 a * extMul b.2 c.2 3) * e a

end BVTheory.WeightedAlgebra
