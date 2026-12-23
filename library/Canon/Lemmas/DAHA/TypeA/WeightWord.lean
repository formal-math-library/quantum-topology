/-
The action of words in τ₊, τ₋ on the algebra of the weight lattice.
-/
import Canon.Lemmas.DAHA.TypeA.BoxMacdonald
import Canon.Lemmas.DAHA.TypeA.Stable.SymmetricWords
import Canon.Lemmas.DAHA.TypeA.WeightTau

/-!
# Words in `τ₊`, `τ₋` on the weight lattice

The action on the weight lattice is induced by that on the algebra of `GL_N` type with the
scalar `c = u ^ n`, for which `c² e = q`.  Hence `σ = τ₊ τ₋⁻¹ τ₊` carries `X_i` to `Y_i⁻¹`, and
`Y_1` to `c⁻² Y_1⁻¹ X_1 Y_1`, and its square inverts symmetric polynomials in the `X_i`.

## Main results

* `DAHA.TypeA.weightTauWord_toWeight`, `DAHA.TypeA.weightEvaluation_toWeight`: compatibility with
  the algebra of `GL_N` type.
* `DAHA.TypeA.weightQuotient_variableSum`: the value of a word at `X_1 + ⋯ + X_N`.
* `DAHA.TypeA.weightTauWord_sigma_x`, `DAHA.TypeA.weightTauWord_sigma_y_zero`: values of `σ`.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {u v : Kˣ}

/-- The action of a word on the weight lattice is induced by that on the form of `GL_N`. -/
theorem weightTauWord_toWeight (g : FreeGroup (Fin 2))
    (a : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) :
    weightTauWord n u v g (toWeight n u v a) =
      toWeight n u v (scalarTauWord n (u ^ (2 * (n + 1))) (u ^ 2) v (u ^ n) g a) := by
  induction g using FreeGroup.induction_on generalizing a with
  | C1 => rfl
  | of j => fin_cases j <;> exact descend_toWeight _ _ a
  | inv_of j ih =>
    rw [map_inv]
    refine (AlgEquiv.symm_apply_eq _).2 ?_
    rw [ih]
    exact congrArg (toWeight n u v) (by rw [map_inv]; exact (AlgEquiv.apply_symm_apply _ _).symm)
  | mul b d hb hd => simp only [map_mul, AlgEquiv.mul_apply, hb, hd]

/-- The evaluation on the weight lattice is induced by that on the form of `GL_N`. -/
theorem weightEvaluation_toWeight (a : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) :
    weightEvaluation n u v (toWeight n u v a) =
      scaledEvaluation n (u ^ (2 * (n + 1))) (u ^ 2) v a := by
  show weightEvalRho v (weightPolynomialRep n u v (toWeight n u v a) (Submodule.Quotient.mk 1)) = _
  rw [show weightPolynomialRep n u v (toWeight n u v a) = preWeightRep n u v a from
    RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _]
  rfl

/-- The value of a word at the sum of the variables. -/
theorem weightQuotient_variableSum (hv : (v : K) ^ 2 ≠ 1)
    (hs : evalRho v (variableSum K n) ≠ 0) (g : FreeGroup (Fin 2)) :
    weightEvaluation n u v (weightTauWord n u v g (toWeight n u v (scaledOfLaurent (variableSum K n)))) /
        evalRho v (variableSum K n) =
      ((v ^ n : Kˣ) : K) * scaledEvaluation n (u ^ (2 * (n + 1))) (u ^ 2) v
        (scalarTauWord n (u ^ (2 * (n + 1))) (u ^ 2) v (u ^ n) g
          ((xUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) :
            ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)) := by
  rw [weightTauWord_toWeight, weightEvaluation_toWeight,
    div_eq_iff hs, variableSum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ofLaurent_mon_eps, evaluation_word_x hv (Nat.le_of_lt_succ j.2), mul_right_comm,
    show evalRho v (mon (eps j) : Laurent K n) = ((v ^ (2 * (j : ℤ) - n) : Kˣ) : K) by
      simp [evalRho, mon, rhoScalar, eps, Pi.single_apply], ← Units.val_mul,
    ← zpow_natCast v n, ← zpow_add, ← zpow_natCast]
  congr 3
  push_cast
  ring

/-- The scalars of the weight lattice satisfy `c² e = q` for `c = u ^ n`. -/
theorem weightScalar_sq (n : ℕ) (u : Kˣ) : u ^ n * u ^ n * u ^ 2 = u ^ (2 * (n + 1)) := by
  rw [← pow_add, ← pow_add]
  ring_nf

/-- `τ₋` sends `X_1` to `u^n Y_1 X_1`. -/
theorem weightTauMinus_xUnit :
    weightTauMinus n u v
        (toWeight n u v (xUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)) =
      ((u ^ n : Kˣ) : K) •
        toWeight n u v ((y 0 * xUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) :
          ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) := by
  rw [weightTauMinus_toWeight, ← map_smul]
  refine congrArg (toWeight n u v) ?_
  rw [Algebra.smul_def]
  refine (congrArg Units.val (xHom_apply (u ^ n)).1).trans ?_
  rw [Units.val_mul, Units.val_mul, Units.val_mul, mul_assoc]
  rfl

/-- `τ₊ τ₋⁻¹ τ₊` sends `X_(k+1)` to `Y_(k+1)⁻¹`. -/
theorem weightTauWord_sigma_x (k : ℕ) :
    weightTauWord n u v sigmaWord
        (toWeight n u v (x k : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)) =
      toWeight n u v ((y k : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)⁻¹ :
        (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) := by
  rw [weightTauWord_toWeight, scalarTauWord_x, (scalarTauWord_sigma (weightScalar_sq n u)).1,
    y_eq k, ← Units.val_mul, ← Units.val_mul]
  congr 2
  group

/-- `τ₊ τ₋⁻¹ τ₊` sends `Y_1` to `u^(-2n) Y_1⁻¹ X_1 Y_1`. -/
theorem weightTauWord_sigma_y_zero :
    weightTauWord n u v sigmaWord
        (toWeight n u v (y 0 : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ)) =
      ((u ^ (2 * n))⁻¹ : Kˣ) •
        toWeight n u v (((y 0)⁻¹ * xUnit * y 0 : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) :
          ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v) := by
  obtain ⟨-, -, h3, -⟩ :=
    tau_braid_apply (n := n) (q := u ^ (2 * (n + 1))) (e := u ^ 2) (v := v) (u ^ n)
  have hp : scalarTauWord n (u ^ (2 * (n + 1))) (u ^ 2) v (u ^ n) sigmaWord
      (piUnit : (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ) =
        (scalar _ (u ^ n)⁻¹ * (scalar _ (u ^ n)⁻¹ * ((y 0)⁻¹ * (xUnit * piUnit))) :
          (ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)ˣ).val :=
    congrArg Units.val h3
  rw [weightTauWord_toWeight, Units.smul_def, ← map_smul, y, Units.val_mul, map_mul,
    (scalarTauWord_words _ n).1, hp, Algebra.smul_def, ← y]
  refine congrArg (toWeight n u v) ?_
  rw [show (u ^ (2 * n))⁻¹ = (u ^ n)⁻¹ * (u ^ n)⁻¹ by rw [← mul_inv, ← pow_add, two_mul]]
  simp only [y, Units.val_mul, scalar, Units.coe_map, map_mul, mul_assoc]
  rfl

end DAHA.TypeA
