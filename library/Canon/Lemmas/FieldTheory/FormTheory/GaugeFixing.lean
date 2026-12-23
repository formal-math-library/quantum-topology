/-
Gauge fixings of free theories of forms.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Free.Quantisation
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Flat
import Canon.Lemmas.FieldTheory.FormTheory.Contraction

/-!
# Gauge fixings of free theories of forms

The codifferential of the Euclidean metric is a gauge fixing operator of a free theory of forms on
`ℝⁿ`.  Its commutator with the de Rham differential is the Laplacian `-∑ ∂_i²`.

## Main definitions

* `BVTheory.PairedForms.codifferential`: the codifferential.
* `BVTheory.PairedForms.gaugeFixing`: the gauge fixing.
* `BVTheory.PairedForms.quantisation`: the quantisation of the free theory.

## Main results

* `BVTheory.PairedForms.isFlat_gaugeFixing`: the gauge fixing is flat.
-/

open scoped Manifold ContDiff Matrix
open FurtherTheory.BVExamples MeasureTheory FurtherNotions.ClassicalObservables

noncomputable section

namespace BVTheory.PairedForms

variable {n N : ℕ} (X : PairedForms n (Fin N)) {u : Rn n → Fin N → ℝ}

/-- The contraction with a coordinate vector field. -/
def contractCLM (i : Fin n) : (Fin N → ℝ) →L[ℝ] Fin N → ℝ :=
  (X.contract i).mulVecLin.toContinuousLinearMap

theorem contractCLM_apply (i : Fin n) (v : Fin N → ℝ) : X.contractCLM i v = X.contract i *ᵥ v := rfl

/-- The codifferential of the Euclidean metric. -/
def codifferential : FieldOp X.fields := firstOrder (fun i => -X.contractCLM i) (.id ℝ _)

theorem codifferential_apply (hu : ContDiff ℝ ∞ u) (x : Rn n) :
    X.codifferential u x = -∑ i, X.contractCLM i (partialDeriv i u x) := by
  rw [codifferential, firstOrder_apply _ _ hu, ← Finset.sum_neg_distrib]
  rfl

theorem isFieldOperator_codifferential : IsFieldOperator (-1) X.codifferential where
  isDiffOp := ⟨1, isDiffOpOfOrder_firstOrder _ _⟩
  apply_projectField u _ := by rw [projectField_euclideanBundle]
  projectField_apply u _ := projectField_euclideanBundle _ _
  apply_eq_zero u hu a x h := by
    have hu' := contMDiff_iff_contDiff.mp hu
    rw [X.codifferential_apply hu', Pi.neg_apply, Finset.sum_apply, neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    show ∑ b, X.contract i a b * partialDeriv i u x b = 0
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : X.contract i a b = 0
    · rw [hb, zero_mul]
    · have h1 := X.degree_contract i a b hb
      have h2 : partialDeriv i u x b = partialDeriv i (fun y => u y b) x :=
        (congrFun (partialDeriv_comp (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin N => ℝ) b) hu' i) x).symm
      rw [h2, show (fun y => u y b) = fun _ => (0 : ℝ) from funext fun y => h y b (by
        show X.degree b + -1 = X.degree a
        omega), partialDeriv_const]
      exact mul_zero _

theorem codifferential_codifferential (hu : ContDiff ℝ ∞ u) :
    X.codifferential (X.codifferential u) = 0 := by
  funext x
  refine (firstOrder_firstOrder _ _ hu x).trans (self_eq_neg.1 ?_)
  refine (sum_partialDeriv_comm (fun i j v => -X.contractCLM i (-X.contractCLM j v)) hu x).trans ?_
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    eq_neg_of_add_eq_zero_left ?_
  simp only [map_neg, neg_neg, contractCLM_apply, neg_apply, Matrix.mulVec_mulVec,
    ← Matrix.add_mulVec, X.contract_anticomm, Matrix.zero_mulVec]

/-- **The Laplacian.** -/
theorem deRham_codifferential_add (hu : ContDiff ℝ ∞ u) :
    X.deRham (X.codifferential u) + X.codifferential (X.deRham u) =
      -∑ i, partialDeriv i (partialDeriv i u) := by
  funext x
  rw [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, codifferential, deRham,
    firstOrder_firstOrder X.wedgeMap (fun i => -X.contractCLM i) hu,
    (firstOrder_firstOrder (fun i => -X.contractCLM i) X.wedgeMap hu x).trans
      (sum_partialDeriv_comm (fun i j v => -X.contractCLM i (X.wedgeMap j v)) hu x)]
  simp only [← Finset.sum_add_distrib, map_neg, neg_apply, ← neg_add, Finset.sum_neg_distrib,
    contractCLM_apply, wedgeMap_apply, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, X.wedge_contract]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h.symm]) (by simp)]
  simp

/-- The contractions are skew for the pairing. -/
theorem pairingForm_contractCLM {p : ℤ} {v : Fin N → ℝ} (hv : ∀ a, X.degree a ≠ p → v a = 0)
    (i : Fin n) (w : Fin N → ℝ) :
    X.pairingForm (X.contractCLM i v) w = -((-1) ^ p * X.pairingForm v (X.contractCLM i w)) := by
  have h : Matrix.vecMul v (.diagonal fun a => (-1) ^ X.degree a) = (-1 : ℝ) ^ p • v :=
    funext fun a => by
      rw [Matrix.vecMul_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases ha : X.degree a = p
      · rw [ha, mul_comm]
      · rw [hv a ha, zero_mul, mul_zero]
  rw [pairingForm_apply, pairingForm_apply, contractCLM_apply, contractCLM_apply,
    Matrix.mulVec_mulVec, ← smul_eq_mul, ← smul_dotProduct, ← h, ← Matrix.vecMul_transpose,
    ← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, X.contract_pairing, Matrix.mul_assoc, Matrix.neg_mulVec, dotProduct_neg]

/-- **The gauge fixing** by the codifferential. -/
def gaugeFixing : GaugeFixing X.theory where
  op := X.codifferential
  isFieldOperator := X.isFieldOperator_codifferential
  op_op u hu := X.codifferential_codifferential (contMDiff_iff_contDiff.mp hu)
  pairing_op p u v hu huc hv hvc h := by
    have hu' := contMDiff_iff_contDiff.mp hu
    have hv' := contMDiff_iff_contDiff.mp hv
    refine (X.pairingIntegral_eq _ _).trans (((integral_firstOrder _ _ hu' huc hv').trans ?_).trans
      (congrArg _ (X.pairingIntegral_eq _ _)).symm)
    rw [← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [X.codifferential_apply hv', map_neg, map_sum, neg_apply, ← Finset.sum_neg_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [X.pairingForm_contractCLM (h x)]; ring
  isGeneralisedLaplacian := isGeneralisedLaplacian_congr
    (isGeneralisedLaplacian_diagLaplace (a := fun _ _ => 1) (fun _ => contDiff_const)
      fun _ _ => one_pos)
    (fun u hu => by
      refine Eq.trans ?_ (X.deRham_codifferential_add (contMDiff_iff_contDiff.mp hu)).symm
      funext x
      simp [diagLaplace])
    fun u _ => by rw [projectField_euclideanBundle]

/-- **The gauge fixing is flat.** -/
theorem isFlat_gaugeFixing : X.gaugeFixing.IsFlat where
  density_eq := rfl
  proj_eq _ := rfl
  coevaluation_eq _ := rfl
  exists_differential_eq := ⟨X.wedgeMap, fun _ _ => rfl⟩
  exists_op_eq := ⟨_, fun _ _ => rfl⟩
  laplacian_eq _ hu := X.deRham_codifferential_add hu

/-- **The quantisation of the free theory.** -/
def quantisation : Quantisation X.gaugeFixing := X.gaugeFixing.freeQuantisation rfl

end BVTheory.PairedForms
