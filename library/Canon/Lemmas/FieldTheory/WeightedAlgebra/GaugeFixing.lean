/-
Gauge fixings of the theory of a weighted algebra.
-/
import Canon.FieldTheory.BV.Parametrix
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Theory
import Canon.Lemmas.FurtherNotions.ClassicalObservables.Equivalence
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Gauge fixings of the theory of a weighted algebra

Let `κ_i`, one for each coordinate, be linear maps of degree minus one of a weighted algebra that
anticommute and are skew for the counit of the product, such that `δ_ij` is the symmetric part of
`e_i κ_j + κ_j e_i`.  Then `-∑ κ_i ∂_i` is a gauge fixing operator of the theory of the algebra,
with the Laplacian `-∑ ∂_i²`.

## Main definitions

* `BVTheory.WeightedAlgebra.Contractions`: such linear maps.
* `BVTheory.WeightedAlgebra.Contractions.gaugeFixing`: the gauge fixing.

## Main results

* `BVTheory.WeightedAlgebra.Contractions.laplacian_gaugeFixing`: the Laplacian.
-/

open scoped Manifold ContDiff
open FurtherTheory.BVExamples MeasureTheory FurtherNotions.ClassicalObservables

noncomputable section

namespace BVTheory

section FirstOrder

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {u v : Rn n → V}

/-- Second derivatives are symmetric, so that only the symmetric part of their coefficients
counts. -/
theorem sum_partialDeriv_comm (F : Fin n → Fin n → V → V) (hu : ContDiff ℝ ∞ u) (x : Rn n) :
    ∑ i, ∑ j, F i j (partialDeriv i (partialDeriv j u) x) =
      ∑ i, ∑ j, F j i (partialDeriv i (partialDeriv j u) x) := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [partialDeriv_comm hu]

/-- The composite of two operators with constant coefficients. -/
theorem firstOrder_firstOrder (L L' : Fin n → V →L[ℝ] V) (hu : ContDiff ℝ ∞ u) (x : Rn n) :
    firstOrder L (.id ℝ V) (firstOrder L' (.id ℝ V) u) x =
      ∑ i, ∑ j, L i (L' j (partialDeriv i (partialDeriv j u) x)) := by
  have hL (j : Fin n) : ContDiff ℝ ∞ fun y => L' j (partialDeriv j u y) :=
    (L' j).contDiff.comp (contDiff_partialDeriv hu j)
  have e : firstOrder L' (.id ℝ V) u = fun y => ∑ j, L' j (partialDeriv j u y) :=
    funext fun y => firstOrder_apply _ _ hu y
  rw [e, firstOrder_apply _ _ (ContDiff.sum fun j _ => hL j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.id_apply, partialDeriv, fderiv_fun_sum fun j _ =>
    (hL j).differentiable (by simp) x, sum_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => congrArg _
    (congrFun (partialDeriv_comp (L' j) (contDiff_partialDeriv hu j) i) x)

/-- **Integration by parts** for an operator with constant coefficients. -/
theorem integral_firstOrder (B : V →L[ℝ] V →L[ℝ] ℝ) (L : Fin n → V →L[ℝ] V)
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (hv : ContDiff ℝ ∞ v) :
    ∫ x, B (firstOrder L (.id ℝ V) u x) (v x) =
      -∫ x, ∑ i, B (L i (u x)) (partialDeriv i v x) := by
  have hi {w w' : Rn n → V} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
      (hw' : ContDiff ℝ ∞ w') (i : Fin n) : Integrable fun x => B (L i (w x)) (w' x) :=
    ((B.comp (L i)).isBoundedBilinearMap.contDiff.comp (hw.prodMk hw')).continuous
      |>.integrable_of_hasCompactSupport (hwc.mono fun x hx h => hx (by simp [h]))
  have hd (i : Fin n) : HasCompactSupport (partialDeriv i u) :=
    (huc.fderiv ℝ).mono fun x hx h => hx (by simp [partialDeriv, h])
  simp only [firstOrder_apply _ _ hu, ContinuousLinearMap.id_apply, map_sum, sum_apply]
  rw [integral_finsetSum _ fun i _ => hi (contDiff_partialDeriv hu i) (hd i) hv i,
    integral_finsetSum _ fun i _ => hi hu huc (contDiff_partialDeriv hv i) i,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => neg_eq_iff_eq_neg.1 ?_
  exact (integral_bilinear_fderiv_right_eq_neg_left_of_integrable (B := B.comp (L i))
    (hi (contDiff_partialDeriv hu i) (hd i) hv i) (hi hu huc (contDiff_partialDeriv hv i) i)
    (hi hu huc hv i) (fun x _ => hu.differentiable (by simp) x)
    fun x _ => hv.differentiable (by simp) x).symm

end FirstOrder

namespace WeightedAlgebra

/-- The matrix of the multiplication with `e_i`. -/
def genMatrix {n : ℕ} (A : WeightedAlgebra n) (i : Fin n) : Matrix (Fin A.size) (Fin A.size) ℝ :=
  .of fun a b => A.linearConst i b a

/-- The pairing of two values of fields, as a bilinear form. -/
def pairingForm {n : ℕ} (A : WeightedAlgebra n) :
    (Fin A.size → ℝ) →L[ℝ] (Fin A.size → ℝ) →L[ℝ] ℝ :=
  (Matrix.toLinearMap₂' ℝ (.of A.pairingConst)).toContinuousBilinearMap

theorem pairingForm_apply {n : ℕ} (A : WeightedAlgebra n) (v w : Fin A.size → ℝ) :
    A.pairingForm v w = ∑ a, ∑ b, v a * A.pairingConst a b * w b := by
  refine (Matrix.toLinearMap₂'_apply _ v w).trans (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_)
  simp only [smul_eq_mul, Matrix.of_apply]
  ring

/-- Linear maps `κ_i` of degree minus one that anticommute and are skew for the counit of the
product, such that `δ_ij` is the symmetric part of `e_i κ_j + κ_j e_i`. -/
structure Contractions {n : ℕ} (A : WeightedAlgebra n) where
  /-- The matrix of `κ_i`. -/
  matrix : Fin n → Matrix (Fin A.size) (Fin A.size) ℝ
  degree_matrix : ∀ i a b, matrix i a b ≠ 0 → A.degree a + 1 = A.degree b
  matrix_anticomm : ∀ i j, matrix i * matrix j + matrix j * matrix i = 0
  genMatrix_anticomm : ∀ i j, A.genMatrix i * matrix j + matrix j * A.genMatrix i +
    (A.genMatrix j * matrix i + matrix i * A.genMatrix j) = if i = j then 2 else 0
  transpose_mul_pairing : ∀ i, (matrix i).transpose * .of A.pairingConst =
    .diagonal A.parity * .of A.pairingConst * matrix i

namespace Contractions

section

variable {n : ℕ} {A : WeightedAlgebra n} (K : A.Contractions)

/-- The linear map `κ_i`. -/
def toCLM (i : Fin n) : (Fin A.size → ℝ) →L[ℝ] Fin A.size → ℝ :=
  (K.matrix i).mulVecLin.toContinuousLinearMap

theorem toCLM_apply (i : Fin n) (v : Fin A.size → ℝ) : K.toCLM i v = (K.matrix i).mulVec v := rfl

theorem toCLM_anticomm (i j : Fin n) (v : Fin A.size → ℝ) :
    K.toCLM i (K.toCLM j v) + K.toCLM j (K.toCLM i v) = 0 := by
  simp only [toCLM_apply, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, K.matrix_anticomm,
    Matrix.zero_mulVec]

theorem genMul_anticomm (i j : Fin n) (v : Fin A.size → ℝ) :
    A.genMul i (K.toCLM j v) + K.toCLM j (A.genMul i v) +
      (A.genMul j (K.toCLM i v) + K.toCLM i (A.genMul j v)) = if i = j then (2 : ℝ) • v else 0 := by
  have e (i : Fin n) (v : Fin A.size → ℝ) : A.genMul i v = (A.genMatrix i).mulVec v := rfl
  simp only [e, toCLM_apply, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, K.genMatrix_anticomm]
  split_ifs
  · rw [← one_add_one_eq_two, Matrix.add_mulVec, Matrix.one_mulVec, two_smul]
  · exact Matrix.zero_mulVec v

/-- The contractions are self adjoint or skew for the pairing, according to the degree. -/
theorem pairingForm_toCLM {p : ℤ} {v : Fin A.size → ℝ} (hv : ∀ b, A.degree b - 1 ≠ p → v b = 0)
    (i : Fin n) (w : Fin A.size → ℝ) :
    A.pairingForm (K.toCLM i v) w = -(-1) ^ p * A.pairingForm v (K.toCLM i w) := by
  have e (v w : Fin A.size → ℝ) : A.pairingForm v w = v ⬝ᵥ (Matrix.of A.pairingConst).mulVec w :=
    Matrix.toLinearMap₂'_apply' _ v w
  have h : Matrix.vecMul v (.diagonal A.parity) = (-(-1) ^ p : ℝ) • v := funext fun b => by
    rw [Matrix.vecMul_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hb : A.degree b - 1 = p
    · rw [parity, show A.degree b = p + 1 by omega, zpow_add₀ (by norm_num)]
      ring
    · rw [hv b hb]
      ring
  rw [e, e, toCLM_apply, toCLM_apply, Matrix.mulVec_mulVec, ← smul_eq_mul, ← smul_dotProduct, ← h,
    ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, K.transpose_mul_pairing, Matrix.mul_assoc]

end

variable {n : ℕ} {A : WeightedAlgebra (n + 1)} (K : A.Contractions)
  {u : Rn (n + 1) → Fin A.size → ℝ}

/-- The operator `-∑ κ_i ∂_i`. -/
def gaugeOp : FieldOp A.fields := firstOrder (fun i => -K.toCLM i) (.id ℝ _)

theorem gaugeOp_apply (hu : ContDiff ℝ ∞ u) (x : Rn (n + 1)) :
    K.gaugeOp u x = -∑ i, K.toCLM i (partialDeriv i u x) := by
  rw [gaugeOp, firstOrder_apply _ _ hu, ← Finset.sum_neg_distrib]
  rfl

theorem isFieldOperator_gaugeOp : IsFieldOperator (-1) K.gaugeOp where
  isDiffOp := ⟨1, isDiffOpOfOrder_firstOrder _ _⟩
  apply_projectField u _ := by rw [projectField_euclideanBundle]
  projectField_apply u _ := projectField_euclideanBundle _ _
  apply_eq_zero u hu a x h := by
    have hu' := contMDiff_iff_contDiff.mp hu
    rw [K.gaugeOp_apply hu', Pi.neg_apply, Finset.sum_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    show ∑ b, K.matrix i a b * partialDeriv i u x b = 0
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : K.matrix i a b = 0
    · rw [hb, zero_mul]
    · have h1 := K.degree_matrix i a b hb
      have h2 : partialDeriv i u x b = partialDeriv i (fun y => u y b) x :=
        (congrFun (partialDeriv_comp (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin A.size => ℝ) b) hu' i) x).symm
      rw [h2, show (fun y => u y b) = fun _ => (0 : ℝ) from funext fun y => h y b (by
        show A.degree b - 1 + -1 = A.degree a - 1
        omega), partialDeriv_const]
      exact mul_zero _

theorem gaugeOp_gaugeOp (hu : ContDiff ℝ ∞ u) : K.gaugeOp (K.gaugeOp u) = 0 := by
  funext x
  refine (firstOrder_firstOrder _ _ hu x).trans (self_eq_neg.1 ?_)
  refine (sum_partialDeriv_comm (fun i j v => -K.toCLM i (-K.toCLM j v)) hu x).trans ?_
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    eq_neg_of_add_eq_zero_left ?_
  simpa using K.toCLM_anticomm j i (partialDeriv i (partialDeriv j u) x)

/-- **The Laplacian.** -/
theorem bracket_gaugeOp (hu : ContDiff ℝ ∞ u) :
    (A.bracket 1).toFieldOp (K.gaugeOp u) + K.gaugeOp ((A.bracket 1).toFieldOp u) =
      -∑ i, partialDeriv i (partialDeriv i u) := by
  funext x
  rw [toFieldOp_bracket, Pi.add_apply, Pi.neg_apply, Finset.sum_apply, gaugeOp]
  have h1 := firstOrder_firstOrder A.genMul (fun i => -K.toCLM i) hu x
  have h2 := (firstOrder_firstOrder (fun i => -K.toCLM i) A.genMul hu x).trans
    (sum_partialDeriv_comm (fun i j v => -K.toCLM i (A.genMul j v)) hu x)
  have h3 := sum_partialDeriv_comm
    (fun i j v => A.genMul i (K.toCLM j v) + K.toCLM j (A.genMul i v)) hu x
  have h4 : ∑ i, ∑ j, (A.genMul i (K.toCLM j (partialDeriv i (partialDeriv j u) x)) +
      K.toCLM j (A.genMul i (partialDeriv i (partialDeriv j u) x))) +
        ∑ i, ∑ j, (A.genMul j (K.toCLM i (partialDeriv i (partialDeriv j u) x)) +
          K.toCLM i (A.genMul j (partialDeriv i (partialDeriv j u) x))) =
            (2 : ℝ) • ∑ i, partialDeriv i (partialDeriv i u) x := by
    simp only [← Finset.sum_add_distrib, K.genMul_anticomm, Finset.smul_sum]
    simp
  rw [← h3, ← two_smul ℝ, smul_right_inj two_ne_zero] at h4
  rw [h1, h2, ← h4]
  simp [Finset.sum_add_distrib, add_comm]

/-- **The gauge fixing** `-∑ κ_i ∂_i` of the theory of a weighted algebra. -/
def gaugeFixing : GaugeFixing (toClassicalTheory A.theory) where
  op := K.gaugeOp
  isFieldOperator := K.isFieldOperator_gaugeOp
  op_op u hu := K.gaugeOp_gaugeOp (contMDiff_iff_contDiff.mp hu)
  pairing_op p u v hu huc hv hvc h := by
    have hu' := contMDiff_iff_contDiff.mp hu
    have hv' := contMDiff_iff_contDiff.mp hv
    have e (u v : Rn (n + 1) → Fin A.size → ℝ) :
        pairingIntegral volume A.pairedFields.pairing u v = ∫ x, A.pairingForm (u x) (v x) :=
      integral_congr_ae (.of_forall fun x => (A.pairingForm_apply _ _).symm)
    refine (e _ _).trans (((integral_firstOrder _ _ hu' huc hv').trans ?_).trans
      (congrArg _ (e _ _)).symm)
    rw [← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [K.gaugeOp_apply hv', map_neg, map_sum, neg_apply, ← Finset.sum_neg_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [K.pairingForm_toCLM (h x)]; ring
  isGeneralisedLaplacian := isGeneralisedLaplacian_congr
    (isGeneralisedLaplacian_diagLaplace (a := fun _ _ => 1) (fun _ => contDiff_const)
      fun _ _ => one_pos)
    (fun u hu => by
      refine Eq.trans ?_ (K.bracket_gaugeOp (contMDiff_iff_contDiff.mp hu)).symm
      funext x
      simp [diagLaplace])
    fun u _ => by rw [projectField_euclideanBundle]

/-- **The Laplacian** of this gauge fixing is that of the Euclidean metric. -/
theorem laplacian_gaugeFixing (hu : ContDiff ℝ ∞ u) :
    K.gaugeFixing.laplacian u = -∑ i, partialDeriv i (partialDeriv i u) :=
  K.bracket_gaugeOp hu

end Contractions

end WeightedAlgebra

end BVTheory
