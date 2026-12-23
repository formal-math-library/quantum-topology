/-
The differential of a polynomial at a point.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Submanifold
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The differential of a polynomial

The differential of a complex polynomial at a point is a linear form, the derivative of the
polynomial as a function.

## Main definitions

* `Checks.SmoothPoints.differential w f`: the differential of `f` at `w`.
* `Checks.SmoothPoints.linearForm l`: the polynomial of the linear form `l`.
-/

open MvPolynomial

namespace Checks.SmoothPoints

/-- The values of a polynomial in polynomials. -/
theorem eval_aeval {κ κ' : Type*} (w : κ' → ℂ) (Y : κ → MvPolynomial κ' ℂ) (f : MvPolynomial κ ℂ) :
    eval w (aeval Y f) = eval (fun i => eval w (Y i)) f := by
  rw [← aeval_eq_eval, ← AlgHom.comp_apply, comp_aeval]
  simp [aeval_eq_eval]

variable {σ : Type*} [Fintype σ]

/-- The differential of a polynomial at a point. -/
noncomputable def differential (w : σ → ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] Module.Dual ℂ (σ → ℂ) :=
  Fintype.linearCombination ℂ (fun j => LinearMap.proj j) ∘ₗ
    LinearMap.pi fun j => (aeval w).toLinearMap ∘ₗ (pderiv j).toLinearMap

variable (w : σ → ℂ)

/-- The coefficients of the differential are the partial derivatives. -/
theorem differential_apply (f : MvPolynomial σ ℂ) (v : σ → ℂ) :
    differential w f v = ∑ j, eval w (pderiv j f) * v j := by
  simp [differential, Fintype.linearCombination_apply, aeval_eq_eval]

/-- A constant has differential zero. -/
@[simp] theorem differential_C (z : ℂ) : differential w (C z) = 0 :=
  LinearMap.ext fun v => by simp [differential_apply]

/-- The differential of a coordinate. -/
@[simp] theorem differential_X (i : σ) : differential w (X i) = LinearMap.proj i := by
  classical
  exact LinearMap.ext fun v => by simp [differential_apply, pderiv_X, Pi.single_apply]

/-- The differential of a product. -/
theorem differential_mul (f g : MvPolynomial σ ℂ) :
    differential w (f * g) = eval w g • differential w f + eval w f • differential w g := by
  refine LinearMap.ext fun v => ?_
  simp only [differential_apply, pderiv_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
    LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

/-- The derivative of a polynomial as a function is its differential. -/
theorem hasStrictFDerivAt_eval (f : MvPolynomial σ ℂ) :
    HasStrictFDerivAt (fun x => eval x f) (differential w f).toContinuousLinearMap w := by
  obtain ⟨D, hD, hDw⟩ := FurtherNotions.WeightFiltration.exists_hasFDerivAt_eval_pderiv f w
  obtain rfl : D = (differential w f).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun v => by simp [hDw, differential_apply]
  exact (AnalyticOnNhd.eval_mvPolynomial f w (Set.mem_univ w)).contDiffAt (n := 1)
    |>.hasStrictFDerivAt' hD one_ne_zero

/-- The polynomial of a linear form. -/
noncomputable def linearForm (l : Module.Dual ℂ (σ → ℂ)) : MvPolynomial σ ℂ :=
  ∑ j, C (l (Pi.basisFun ℂ σ j)) * X j

/-- The values of the polynomial of a linear form. -/
@[simp] theorem eval_linearForm (l : Module.Dual ℂ (σ → ℂ)) : eval w (linearForm l) = l w := by
  conv_rhs => rw [← (Pi.basisFun ℂ σ).sum_repr w, map_sum]
  simp [linearForm, mul_comm]

/-- The polynomial of a linear form has this form as its differential. -/
@[simp] theorem differential_linearForm (l : Module.Dual ℂ (σ → ℂ)) :
    differential w (linearForm l) = l := by
  refine LinearMap.ext fun v => ?_
  conv_rhs => rw [← eval_linearForm v l]
  simp [linearForm, differential_mul]

end Checks.SmoothPoints
