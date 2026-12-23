/-
Contractions of forms with vector fields.
-/
import Canon.Lemmas.FieldTheory.FormTheory.Theory
import Canon.Lemmas.FurtherNotions.BV.PolyDifferentialForm

/-!
# Contractions of forms with vector fields

The contraction with a vector field is an operator of degree minus one on the fields of a free
theory of forms.  Its commutator with the de Rham differential is the Lie derivative.

## Main definitions

* `BVTheory.PairedForms.contraction`: the contraction with a vector field.
* `BVTheory.PairedForms.lieDeriv`: the Lie derivative.

## Main results

* `BVTheory.PairedForms.contraction_deRham_add`: Cartan's formula.
-/

open scoped Manifold ContDiff Matrix
open FurtherTheory.BVExamples FurtherNotions.PolyDifferential

noncomputable section

namespace BVTheory.PairedForms

variable {n N : ℕ} (X : PairedForms n (Fin N)) {u : Rn n → Fin N → ℝ} {v : Rn n → Rn n}

/-- The contraction of the value of a form with a vector. -/
def contractMap : Rn n →L[ℝ] (Fin N → ℝ) →L[ℝ] Fin N → ℝ :=
  ∑ i, (EuclideanSpace.proj i : Rn n →L[ℝ] ℝ).smulRight
    (X.contract i).mulVecLin.toContinuousLinearMap

theorem contractMap_apply (a : Rn n) (w : Fin N → ℝ) :
    X.contractMap a w = ∑ i, a i • X.contract i *ᵥ w := by
  simp [contractMap]

theorem wedgeMap_contractMap (j : Fin n) (a : Rn n) (w : Fin N → ℝ) :
    X.wedgeMap j (X.contractMap a w) + X.contractMap a (X.wedgeMap j w) = a j • w := by
  simp only [contractMap_apply, wedgeMap_apply, Matrix.mulVec_sum, Matrix.mulVec_smul,
    Matrix.mulVec_mulVec, ← Finset.sum_add_distrib, ← smul_add, ← Matrix.add_mulVec,
    X.wedge_contract]
  rw [Finset.sum_eq_single j (fun i _ h => by simp [h.symm]) (by simp)]
  simp

theorem contractMap_anticomm (a b : Rn n) (w : Fin N → ℝ) :
    X.contractMap a (X.contractMap b w) + X.contractMap b (X.contractMap a w) = 0 := by
  simp only [contractMap_apply, Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Finset.smul_sum, smul_comm (b _) (a _)]
  rw [Finset.sum_comm (f := fun j i => a i • b j • (X.contract j * X.contract i) *ᵥ w),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← smul_add, ← smul_add, ← Matrix.add_mulVec, X.contract_anticomm, Matrix.zero_mulVec,
    smul_zero, smul_zero]

/-- The contraction of forms with a vector field. -/
def contraction (v : Rn n → Rn n) : FieldOp X.fields := fun u x => X.contractMap (v x) (u x)

theorem isFieldOperator_contraction (hv : ContDiff ℝ ∞ v) :
    IsFieldOperator (-1) (X.contraction v) where
  isDiffOp := ⟨0, isDiffOpOfOrder_coefficient (X.contractMap.contDiff.comp hv)⟩
  apply_projectField u _ := by rw [projectField_euclideanBundle]
  projectField_apply u _ := projectField_euclideanBundle _ _
  apply_eq_zero u _ a x h := by
    rw [contraction, contractMap_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
    show ∑ b, X.contract i a b * u x b = 0
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : X.contract i a b = 0
    · exact mul_eq_zero_of_left hb _
    · refine mul_eq_zero_of_right _ (h x b ?_)
      have := X.degree_contract i a b hb
      show X.degree b + -1 = X.degree a
      omega

/-- The Lie derivative of forms along a vector field. -/
def lieDeriv (v : Rn n → Rn n) : FieldOp X.fields := fun u x =>
  fderiv ℝ u x (v x) + ∑ j, X.wedgeMap j (X.contractMap (partialDeriv j v x) (u x))

/-- **Cartan's formula.** -/
theorem contraction_deRham_add (hv : ContDiff ℝ ∞ v) (hu : ContDiff ℝ ∞ u) :
    X.contraction v (X.deRham u) + X.deRham (X.contraction v u) = X.lieDeriv v u := by
  funext x
  have hB : ContDiff ℝ ∞ fun y => X.contractMap (v y) (u y) :=
    (X.contractMap.contDiff.comp hv).clm_apply hu
  have hd (j : Fin n) : partialDeriv j (fun y => X.contractMap (v y) (u y)) x =
      X.contractMap (v x) (partialDeriv j u x) + X.contractMap (partialDeriv j v x) (u x) := by
    rw [partialDeriv, ContinuousLinearMap.fderiv_of_bilinear _
      (hv.differentiable (by simp) x) (hu.differentiable (by simp) x)]
    rfl
  have hs : fderiv ℝ u x (v x) = ∑ j, v x j • partialDeriv j u x := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (v x)]
    simp [partialDeriv]
  rw [deRham, lieDeriv, hs]
  show X.contractMap (v x) _ + firstOrder _ _ (fun y => X.contractMap (v y) (u y)) x = _
  rw [firstOrder_apply _ _ hB, firstOrder_apply _ _ hu]
  simp only [ContinuousLinearMap.id_apply, hd, map_add, map_sum, ← X.wedgeMap_contractMap,
    Finset.sum_add_distrib]
  abel

end BVTheory.PairedForms
