/-
The evaluation of the double affine Hecke algebra is invariant under the anti-involution for every
value of the parameters.
-/
import Canon.Lemmas.DAHA.TypeA.Symmetries

/-!
# The evaluation at a square root of unity

The rules for multiplication by `T_i` on the left, known for `t ≠ 1`, hold for `t = 1` too: there
`T_i` is a multiple of the exchange of two variables, which the point `t^(-ρ)` does not see.

## Main results

* `DAHA.TypeA.evaluation_reverseHom_all`: the evaluation does not see the anti-involution.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q e v : Kˣ}

/-- For `t = 1` exchanging two variables does not change the evaluation. -/
theorem evalRho_simpleSwap (hv : (v : K) ^ 2 = 1) (i : Fin n) (f : Laurent K n) :
    evalRho v (simpleSwap i f) = evalRho v f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | single a c =>
    rw [show (AddMonoidAlgebra.single a c : Laurent K n) = c • mon a by
      simp [mon, AddMonoidAlgebra.smul_single], map_smul, map_smul, map_smul, simpleSwap_mon]
    congr 1
    simp only [evalRho, mon, AddMonoidAlgebra.lift_single, one_smul]
    have hswap : ∀ b : Exponent n, ∑ j : Fin (n + 1), (2 * (j : ℤ) - n) * b j =
        2 * ∑ j : Fin (n + 1), (j : ℤ) * b j - n * ∑ j, b j := fun b => by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hsum : ∑ j, swapExponent i a j = ∑ j, a j :=
      Equiv.sum_comp (Equiv.swap i.castSucc i.succ) a
    have hv' : v ^ (2 : ℤ) = 1 := Units.ext (by simpa [zpow_ofNat] using hv)
    simp only [rhoScalar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, hswap, hsum, zpow_sub,
      zpow_mul, hv', one_zpow, one_mul]

/-- `{T_i H} = v {H}`, also for `t = 1`. -/
theorem evaluation_tUnit_mul_all {i : ℕ} (hi : i < n) (a : ScaledAlgebra n q e v) :
    scaledEvaluation n q e v ((tUnit i : (ScaledAlgebra n q e v)ˣ) * a) = v * scaledEvaluation n q e v a := by
  by_cases hv : (v : K) ^ 2 = 1
  · obtain ⟨-, -, hut⟩ := polynomialRep_units n q e v
    show evalRho v (scaledRep n q e v _ 1) = (v : K) * evalRho v (scaledRep n q e v a 1)
    rw [map_mul, Module.End.mul_apply]
    generalize scaledRep n q e v a 1 = f
    rw [show scaledRep n q e v (tUnit i : (ScaledAlgebra n q e v)ˣ) f =
        demazureLusztig v ⟨i, hi⟩ f from
      (LinearMap.congr_fun (congrArg Units.val (hut i)) f).trans (heckeUnit_apply v hi f)]
    have h0 : (v : K) - (v : K)⁻¹ = 0 :=
      sub_eq_zero.2 (eq_inv_of_mul_eq_one_left (by rw [← sq, hv]))
    simp [demazureLusztig, h0, evalRho_simpleSwap hv]
  · exact evaluation_tUnit_mul hv hi a

/-- `{T_k ⋯ T_1 H} = v^k {H} = {T_1 ⋯ T_k H}`, also for `t = 1`. -/
theorem evaluation_word_mul_all {k : ℕ} (hk : k ≤ n) (a : ScaledAlgebra n q e v) :
    scaledEvaluation n q e v ((Words.up tUnit k : (ScaledAlgebra n q e v)ˣ) * a) =
      ((v ^ k : Kˣ) : K) * scaledEvaluation n q e v a := by
  induction k generalizing a with
  | zero => simp [Words.up]
  | succ k ih =>
    rw [Words.up, Units.val_mul, mul_assoc, ih (by omega), evaluation_tUnit_mul_all hk,
      pow_succ, Units.val_mul, mul_assoc]

/-- The evaluation does not see the anti-involution, for every value of the parameters. -/
theorem evaluation_reverseHom_all (a : ScaledAlgebra n q e v) :
    scaledEvaluation n q e v (reverseHom a).unop = scaledEvaluation n q e v a := by
  obtain ⟨hx, hp, ht⟩ := reverseHom_apply (n := n) (q := q) (e := e) (v := v)
  refine LinearMap.congr_fun
    (eq_evaluation (scaledEvaluation n q e v ∘ₗ
      (MulOpposite.opLinearEquiv K).symm.toLinearMap ∘ₗ (reverseHom (n := n)).toLinearMap) ?_
      (fun a i hi => ?_) (fun a => ?_) (fun a i hi => ?_) (fun a => ?_)) a
    <;> simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearEquiv.coe_coe,
      MulOpposite.coe_opLinearEquiv_symm, map_one, map_mul, MulOpposite.unop_one,
      MulOpposite.unop_mul]
  · exact evaluation_one
  · rw [show (reverseHom (n := n) (tUnit i : (ScaledAlgebra n q e v)ˣ)).unop =
        ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) from
      congrArg MulOpposite.unop (congrArg Units.val (ht i)), evaluation_mul_tUnit _ hi]
  · rw [show (reverseHom (n := n) (xUnit : (ScaledAlgebra n q e v)ˣ)).unop =
        ((↑(piUnit * Words.down tUnit n : (ScaledAlgebra n q e v)ˣ)⁻¹) : ScaledAlgebra n q e v) from
      congrArg MulOpposite.unop (congrArg Units.val hx),
      evaluation_mul_inv (s := v ^ n) fun a => by
        rw [Units.val_mul, ← mul_assoc, (evaluation_mul_word le_rfl _).1, evaluation_mul_piUnit]]
    simp
  · rw [show (reverseHom (n := n) (tUnit i : (ScaledAlgebra n q e v)ˣ)).unop =
        ((tUnit i : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) from
      congrArg MulOpposite.unop (congrArg Units.val (ht i)), evaluation_tUnit_mul_all hi]
  · rw [show (reverseHom (n := n) (piUnit : (ScaledAlgebra n q e v)ˣ)).unop =
        ((↑(xUnit * Words.up tUnit n : (ScaledAlgebra n q e v)ˣ)⁻¹) : ScaledAlgebra n q e v) from
      (congrArg MulOpposite.unop (congrArg Units.val hp)).trans
        (congrArg Units.val (mul_inv_rev xUnit (Words.up tUnit n)).symm),
      evaluation_inv_mul (s := 1) fun a => by
        rw [Units.val_mul, mul_assoc, evaluation_xUnit_mul, evaluation_word_mul_all le_rfl,
          ← mul_assoc, ← Units.val_mul]
        simp]
    simp

end DAHA.TypeA

end
