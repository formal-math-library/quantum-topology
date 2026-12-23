/-
Free topological theories of forms on Euclidean space.
-/
import Canon.Lemmas.FieldTheory.BV.ConstantElliptic
import Canon.Lemmas.FieldTheory.FormTheory.Pairing
import Canon.Lemmas.FieldTheory.WeightedAlgebra.GaugeFixing

/-!
# Free theories of forms

The forms on `ℝⁿ` with values in a graded vector space, with the de Rham differential and an
invariant pairing, are a free classical theory.

## Main definitions

* `BVTheory.PairedForms.deRham`: the de Rham differential.
* `BVTheory.PairedForms.theory`: the free theory.
-/

open scoped Manifold ContDiff Matrix
open FurtherTheory.BVExamples MeasureTheory FurtherNotions.ClassicalObservables

noncomputable section

namespace BVTheory.PairedForms

variable {n N : ℕ} (X : PairedForms n (Fin N))

/-- The fields: forms with coefficients that are functions on `ℝⁿ`. -/
abbrev fields : FieldBundle n (Rn n) := euclideanBundle n X.degree

/-- The exterior multiplication with a coordinate one-form. -/
def wedgeMap (i : Fin n) : (Fin N → ℝ) →L[ℝ] Fin N → ℝ :=
  (X.wedge i).mulVecLin.toContinuousLinearMap

theorem wedgeMap_apply (i : Fin n) (v : Fin N → ℝ) : X.wedgeMap i v = X.wedge i *ᵥ v := rfl

/-- The de Rham differential. -/
def deRham : FieldOp X.fields := firstOrder X.wedgeMap (.id ℝ (Fin N → ℝ))

/-- The principal symbol of the de Rham differential has a contraction. -/
theorem sum_wedge_mul_sum_contract (ξ : Fin n → ℝ) :
    (∑ i, ξ i • X.wedge i) * (∑ j, ξ j • X.contract j) +
      (∑ j, ξ j • X.contract j) * (∑ i, ξ i • X.wedge i) = (∑ i, ξ i * ξ i) • 1 := by
  simp only [Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm (f := fun j i => (ξ j * ξ i) • (X.contract j * X.wedge i)), Finset.sum_smul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [← Finset.sum_add_distrib, mul_comm (ξ _) (ξ i), ← smul_add, X.wedge_contract]
  simp

/-- The de Rham complex is elliptic. -/
theorem isEllipticComplex_deRham : IsEllipticComplex X.deRham := by
  refine isEllipticComplex_firstOrder (E := X.fields) (fun _ => rfl) (fun i v a h => ?_)
    (fun i j v => ?_) fun ξ hξ => ?_
  · show ∑ b, X.wedge i a b * v b = 0
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : X.wedge i a b = 0
    · exact mul_eq_zero_of_left hb _
    · exact mul_eq_zero_of_right _ (h b (X.degree_wedge i a b hb).symm)
  · simp only [wedgeMap_apply, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, X.wedge_anticomm,
      Matrix.zero_mulVec]
  · have h0 : ∑ i, ξ i * ξ i ≠ 0 := fun h => hξ (funext fun i => mul_self_eq_zero.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h i (Finset.mem_univ i)))
    refine ⟨fun v => (∑ i, ξ i * ξ i)⁻¹ • (∑ j, ξ j • X.contract j) *ᵥ v, by simp, fun v => ?_⟩
    have e (w : Fin N → ℝ) : ∑ i, ξ i • X.wedgeMap i w = (∑ i, ξ i • X.wedge i) *ᵥ w := by
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, wedgeMap_apply]
    beta_reduce
    rw [e, e, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← smul_add,
      ← Matrix.add_mulVec, X.sum_wedge_mul_sum_contract, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul, inv_mul_cancel₀ h0, one_smul]

/-- The fields with the pairing. -/
abbrev pairedFields : PairedBundle n (Rn n) where
  bundle := X.fields
  density := volume
  isSmoothPositiveDensity x := by
    refine ⟨fun _ => 1, contDiffOn_const, fun _ _ => one_pos, ?_⟩
    simp [chartAt_self_eq]
  pairing _ := X.pairing
  coevaluation _ := .of fun a b => (-1) ^ X.degree a * X.pairing b a
  contMDiff_pairing _ _ := contMDiff_const
  contMDiff_coevaluation _ _ := contMDiff_const
  pairing_eq _ := by simp [fields]
  coevaluation_eq _ := by simp [fields]
  pairing_eq_zero _ a b h := by_contra fun h0 => h (X.degree_pairing a b h0)
  pairing_swap _ a b := by
    have h : X.pairing b a = -X.pairing a b := congrFun (congrFun X.transpose_pairing a) b
    show X.pairing b a = -((-1) ^ (X.degree a * X.degree b) * X.pairing a b)
    by_cases h0 : X.pairing a b = 0
    · rw [h, h0, mul_zero]
    · have := X.degree_pairing a b h0
      rw [h, Even.neg_one_zpow (by rw [Int.even_mul, Int.even_iff, Int.even_iff]; omega), one_mul]
  coevaluation_pairing _ a c := by
    refine (Finset.sum_congr rfl fun b _ => ?_).trans
      (congrFun (congrFun X.transpose_mul_pairing a) c)
    show (-1 : ℝ) ^ X.degree a * ((-1) ^ X.degree a * X.pairing b a) * X.pairing b c = _
    rw [← mul_assoc, ← zpow_add₀ (by norm_num), Even.neg_one_zpow ⟨_, rfl⟩, one_mul]
    rfl

/-- The pairing of two values of fields, as a bilinear form. -/
def pairingForm : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) →L[ℝ] ℝ :=
  (Matrix.toLinearMap₂' ℝ X.pairing).toContinuousBilinearMap

theorem pairingForm_apply (v w : Fin N → ℝ) : X.pairingForm v w = v ⬝ᵥ X.pairing *ᵥ w :=
  Matrix.toLinearMap₂'_apply' _ v w

theorem pairingIntegral_eq (u v : Rn n → Fin N → ℝ) :
    pairingIntegral volume X.pairedFields.pairing u v = ∫ x, X.pairingForm (u x) (v x) := by
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [pairingForm_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- The exterior multiplications are skew for the pairing. -/
theorem pairingForm_wedgeMap {p : ℤ} {v : Fin N → ℝ} (hv : ∀ a, X.degree a ≠ p → v a = 0)
    (i : Fin n) (w : Fin N → ℝ) :
    X.pairingForm (X.wedgeMap i v) w = (-1) ^ p * X.pairingForm v (X.wedgeMap i w) := by
  have h : Matrix.vecMul v (.diagonal fun a => (-1) ^ X.degree a) = (-1 : ℝ) ^ p • v :=
    funext fun a => by
      rw [Matrix.vecMul_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases ha : X.degree a = p
      · rw [ha, mul_comm]
      · rw [hv a ha, zero_mul, mul_zero]
  rw [pairingForm_apply, pairingForm_apply, wedgeMap_apply, wedgeMap_apply, Matrix.mulVec_mulVec,
    ← smul_eq_mul, ← smul_dotProduct, ← h, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, X.wedge_pairing,
    Matrix.mul_assoc]

/-- **The free theory** of the forms. -/
@[reducible]
def theory : ClassicalTheory n (Rn n) where
  toPairedBundle := X.pairedFields
  differential := X.deRham
  isEllipticComplex := X.isEllipticComplex_deRham
  pairing_differential p u v hu huc hv hvc h := by
    have hu' := contMDiff_iff_contDiff.mp hu
    have hv' := contMDiff_iff_contDiff.mp hv
    refine (X.pairingIntegral_eq _ _).trans (((integral_firstOrder _ _ hu' huc hv').trans ?_).trans
      (congrArg (fun r => -((-1) ^ p * r)) (X.pairingIntegral_eq _ _)).symm)
    rw [← integral_const_mul]
    refine congrArg _ (integral_congr_ae (.of_forall fun x => ?_))
    simp only [deRham, firstOrder_apply _ _ hv', ContinuousLinearMap.id_apply, map_sum,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => X.pairingForm_wedgeMap (h x) i _
  interaction := 0
  interaction_eq_zero _ _ := rfl
  isDistribution_interaction k := (observableTerms X.fields k Set.univ 0).zero_mem.1
  isSymmetric_interaction _ _ _ _ := rfl
  isOfDegree_interaction _ _ _ _ := rfl
  isLocalFunctional_interaction _ := isLocalFunctional_zero
  master_equation m w _ := by simp [opDerivation, bracketId, crossId, castFunctional]

end BVTheory.PairedForms
