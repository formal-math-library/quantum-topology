import Canon.Lemmas.Lie.TrigonometricRMatrix.Equivalence
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The exponential of an inner derivation of traceless matrices

On the traceless complex matrices the exponential of the derivation `[X, -]` is the conjugation by
the exponential of `X`.

## Main results

* `ComplementaryLemmas.PrincipalTriple.coe_expAdjoint`
-/

open LieAlgebra LieAlgebra.SpecialLinear Matrix NormedSpace
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace ComplementaryLemmas.PrincipalTriple

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The derivative of a curve of matrices, entry by entry. -/
theorem hasDerivAt_of_entries {P : ℂ → Matrix ι ι ℂ} {P' : Matrix ι ι ℂ} {s : ℂ}
    (h : ∀ i j, HasDerivAt (fun s => P s i j) (P' i j) s) : HasDerivAt P P' s := by
  have h1 (A : Matrix ι ι ℂ) : ∑ i, ∑ j, A i j • Matrix.single i j (1 : ℂ) = A := by
    conv_rhs => rw [matrix_eq_sum_single A]
    simp only [smul_single, smul_eq_mul, mul_one]
  have h2 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      (h i j).smul_const (Matrix.single i j (1 : ℂ))
  rw [h1] at h2
  exact h2.congr_of_eventuallyEq (.of_forall fun s => (h1 (P s)).symm)

/-- The exponential of the inner derivation of `X` is the conjugation by the exponential of `X`. -/
theorem coe_expAdjoint (X Y : sl ι ℂ) (t : ℂ) :
    (expAdjoint X t Y).1 = exp (t • X.1) * Y.1 * exp (-(t • X.1)) := by
  let P (s : ℂ) : Matrix ι ι ℂ := (expAdjoint X s Y).1
  -- the entries as linear forms
  let ξ (i j : ι) : Module.Dual ℂ (sl ι ℂ) :=
    { toFun := fun Z => Z.1 i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hP (s : ℂ) : HasDerivAt P (X.1 * P s - P s * X.1) s := hasDerivAt_of_entries fun i j => by
    have h1 := (hasDerivAt_expAdjoint X Y (ξ i j) s).1
    rw [expAdjoint_lie_self] at h1
    exact h1
  have hR (s : ℂ) : HasDerivAt (fun s => exp (-(s • X.1)) * P s * exp (s • X.1)) 0 s := by
    have h1 : HasDerivAt (fun s : ℂ => exp (-(s • X.1))) (exp (-(s • X.1)) * -X.1) s := by
      have := hasDerivAt_exp_smul_const (-X.1) s
      simp only [smul_neg] at this
      exact this
    refine ((h1.fun_mul (hP s)).fun_mul (hasDerivAt_exp_smul_const' X.1 s)).congr_deriv ?_
    noncomm_ring
  have h0 := is_const_of_deriv_eq_zero (fun s => (hR s).differentiableAt)
    (fun s => (hR s).deriv) t 0
  have h1 : exp (t • X.1) * exp (-(t • X.1)) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • X.1)).neg_right, add_neg_cancel,
      exp_zero]
  have h2 : P 0 = Y.1 := congrArg Subtype.val (hasDerivAt_expAdjoint X Y 0 0).2.1
  rw [zero_smul, neg_zero, exp_zero, one_mul, mul_one, h2] at h0
  calc P t = exp (t • X.1) * exp (-(t • X.1)) * P t * (exp (t • X.1) * exp (-(t • X.1))) := by
        rw [h1, one_mul, mul_one]
    _ = exp (t • X.1) * (exp (-(t • X.1)) * P t * exp (t • X.1)) * exp (-(t • X.1)) := by
        simp only [mul_assoc]
    _ = _ := by rw [h0]

end ComplementaryLemmas.PrincipalTriple
