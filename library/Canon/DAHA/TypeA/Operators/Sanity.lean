import Canon.DAHA.TypeA.Operators
import Canon.DAHA.RankOne.Operators
import Canon.Lemmas.DAHA.TypeA.PolynomialRels
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Tests for the operators on Laurent polynomials

Values of the Demazure–Lusztig operators, of the shift and of the evaluation on monomials in two
and three variables, and the rule `{T_i f} = t^(1/2) {f}`. In two variables the operator `T` is the
rank-one operator `DAHA.RankOne.demazureLusztigOperator` (`demazureLusztig_rankOne`).
-/

namespace DAHA.TypeA.OperatorsSanity

open Fin.NatCast

variable {K : Type*} [Field K] {n : ℕ}

/-- The quotient `(z^0 - 1) / (z - 1)` is `0`. -/
theorem geomQuotient_zero (α : Exponent n) : (geomQuotient α 0 : Laurent K n) = 0 := by
  show geomQuotient α (Int.ofNat 0) = 0
  simp [geomQuotient]

/-- The operators fix the constants up to `t^(1/2)`. -/
theorem demazureLusztig_one (v : Kˣ) (i : Fin n) :
    demazureLusztig v i (1 : Laurent K n) = (v : K) • 1 := by
  have h : dividedDifference i (1 : Laurent K n) = 0 := by
    rw [AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.basis_apply, dividedDifference,
      Module.Basis.constr_basis]
    simp [geomQuotient_zero]
  simp [demazureLusztig, h]

/-- In two variables `T X_1 = t^(-1/2) X_2`. -/
theorem demazureLusztig_X1 (v : Kˣ) :
    demazureLusztig v (0 : Fin 1) (mon ![1, 0] : Laurent K 1) = (↑v⁻¹ : K) • mon ![0, 1] := by
  have hd : dividedDifference (0 : Fin 1) (mon ![1, 0] : Laurent K 1) = -mon ![0, 1] := by
    rw [mon, ← AddMonoidAlgebra.basis_apply, dividedDifference, Module.Basis.constr_basis]
    show mon ![1, 0] * geomQuotient (root 0) (Int.negSucc 0) = _
    simp only [geomQuotient, zero_add, Finset.sum_range_one, mul_neg, mon,
      AddMonoidAlgebra.single_mul_single, mul_one, neg_inj]
    congr 1
    funext j; fin_cases j <;> simp [root, eps]
  have hs : simpleSwap (0 : Fin 1) (mon ![1, 0] : Laurent K 1) = mon ![0, 1] := by
    simp only [simpleSwap, mon, AddMonoidAlgebra.domCongr_single]
    congr 1
    funext j; fin_cases j <;> simp [swapExponent]
  simp only [demazureLusztig, LinearMap.add_apply, LinearMap.smul_apply,
    AlgEquiv.toLinearMap_apply, hd, hs]
  module

/-- In two variables `T X_2 = t^(1/2) X_1 + (t^(1/2) - t^(-1/2)) X_2`. -/
theorem demazureLusztig_X2 (v : Kˣ) :
    demazureLusztig v (0 : Fin 1) (mon ![0, 1] : Laurent K 1) =
      (v : K) • mon ![1, 0] + ((v : K) - ↑v⁻¹) • mon ![0, 1] := by
  have hd : dividedDifference (0 : Fin 1) (mon ![0, 1] : Laurent K 1) = mon ![0, 1] := by
    rw [mon, ← AddMonoidAlgebra.basis_apply, dividedDifference, Module.Basis.constr_basis]
    show mon ![0, 1] * geomQuotient (root 0) (Int.ofNat 1) = _
    rw [AddMonoidAlgebra.basis_apply]
    simp only [geomQuotient, Finset.sum_range_one, Nat.cast_zero, zero_smul, mon,
      AddMonoidAlgebra.single_mul_single, mul_one, add_zero]
  have hs : simpleSwap (0 : Fin 1) (mon ![0, 1] : Laurent K 1) = mon ![1, 0] := by
    simp only [simpleSwap, mon, AddMonoidAlgebra.domCongr_single]
    congr 1
    funext j; fin_cases j <;> simp [swapExponent]
  simp only [demazureLusztig, LinearMap.add_apply, LinearMap.smul_apply,
    AlgEquiv.toLinearMap_apply, hd, hs]

/-- In three variables `T_2 X_2 = t^(-1/2) X_3`. -/
theorem demazureLusztig_second (v : Kˣ) :
    demazureLusztig v (1 : Fin 2) (mon ![0, 1, 0] : Laurent K 2) = (↑v⁻¹ : K) • mon ![0, 0, 1] := by
  have hd : dividedDifference (1 : Fin 2) (mon ![0, 1, 0] : Laurent K 2) = -mon ![0, 0, 1] := by
    rw [mon, ← AddMonoidAlgebra.basis_apply, dividedDifference, Module.Basis.constr_basis]
    show mon ![0, 1, 0] * geomQuotient (root 1) (Int.negSucc 0) = _
    simp only [geomQuotient, zero_add, Finset.sum_range_one, mul_neg, mon,
      AddMonoidAlgebra.single_mul_single, mul_one, neg_inj]
    congr 1
    funext j; fin_cases j <;> simp [root, eps]
  have hs : simpleSwap (1 : Fin 2) (mon ![0, 1, 0] : Laurent K 2) = mon ![0, 0, 1] := by
    simp only [simpleSwap, mon, AddMonoidAlgebra.domCongr_single]
    congr 1
    funext j; fin_cases j <;> simp [swapExponent, Equiv.swap_apply_def]
  simp only [demazureLusztig, LinearMap.add_apply, LinearMap.smul_apply,
    AlgEquiv.toLinearMap_apply, hd, hs]
  module

/-- `T X_2² = t^(1/2) X_1² + (t^(1/2) - t^(-1/2)) (X_2² + X_1 X_2)`. -/
theorem demazureLusztig_square (v : Kˣ) :
    demazureLusztig v (0 : Fin 1) (mon ![0, 2] : Laurent K 1) =
      (v : K) • mon ![2, 0] + ((v : K) - ↑v⁻¹) • (mon ![0, 2] + mon ![1, 1]) := by
  have hd : dividedDifference (0 : Fin 1) (mon ![0, 2] : Laurent K 1) = mon ![0, 2] + mon ![1, 1] := by
    rw [mon, ← AddMonoidAlgebra.basis_apply, dividedDifference, Module.Basis.constr_basis]
    show mon ![0, 2] * geomQuotient (root 0) (Int.ofNat 2) = _
    simp only [geomQuotient, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_add, mon,
      AddMonoidAlgebra.single_mul_single, mul_one, Nat.cast_zero, Nat.cast_one, zero_smul, one_smul,
      add_zero, AddMonoidAlgebra.basis_apply]
    congr 2
    funext j; fin_cases j <;> simp [root, eps]
  have hs : simpleSwap (0 : Fin 1) (mon ![0, 2] : Laurent K 1) = mon ![2, 0] := by
    simp only [simpleSwap, mon, AddMonoidAlgebra.domCongr_single]
    congr 1
    funext j; fin_cases j <;> simp [swapExponent]
  simp only [demazureLusztig, LinearMap.add_apply, LinearMap.smul_apply,
    AlgEquiv.toLinearMap_apply, hd, hs]

/-- In three variables `π X_1 = e X_2`. -/
theorem shift_X1 (q e : Kˣ) :
    scaledShift q e (mon ![1, 0, 0] : Laurent K 2) = (e : K) • mon ![0, 1, 0] := by
  have hr : rotate 2 ![1, 0, 0] = ![0, 1, 0] := by funext j; fin_cases j <;> rfl
  simp [scaledShift_single, shiftHom, mon, hr, shiftScalar, Fin.sum_univ_three, AddMonoidAlgebra.smul_single]

/-- In three variables `π X_3 = e q⁻¹ X_1`. -/
theorem shift_X3 (q e : Kˣ) :
    scaledShift q e (mon ![0, 0, 1] : Laurent K 2) = ((e : K) * (↑q⁻¹ : K)) • mon ![1, 0, 0] := by
  have hr : rotate 2 ![0, 0, 1] = ![1, 0, 0] := by funext j; fin_cases j <;> rfl
  simp [scaledShift_single, shiftHom, mon, hr, shiftScalar, Fin.sum_univ_three, AddMonoidAlgebra.smul_single]

/-- In one variable the shift is `X ↦ e q⁻¹ X`, the `q`-difference operator. -/
theorem shift_one_variable (q e : Kˣ) :
    scaledShift q e (mon ![1] : Laurent K 0) = ((e : K) * (↑q⁻¹ : K)) • mon ![1] := by
  have hr : rotate 0 ![1] = ![1] := by funext j; fin_cases j; rfl
  simp [scaledShift_single, shiftHom, mon, hr, shiftScalar, AddMonoidAlgebra.smul_single]

/-- With `e^N = q` the shift fixes `X_1 ⋯ X_N`, as it must on the weight lattice. -/
theorem shift_prod (q e : Kˣ) (h : e ^ (n + 1) = q) :
    scaledShift q e (mon (fun _ => 1) : Laurent K n) = mon (fun _ => 1) := by
  have hr : rotate n (fun _ => 1) = fun _ => 1 := rfl
  have hs : shiftScalar q e (fun _ => 1 : Exponent n) = 1 := by
    simp only [shiftScalar, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, zpow_natCast, zpow_neg, zpow_one, h, mul_inv_cancel]
  simp [scaledShift_single, shiftHom, mon, hr, hs]

/-- The two forms of `π` in the sources: with `e^N = q` the scalar at `X^a` is `q^((ω*, a))`, whose
`N`-th power is `q^(a_1 + ⋯ + a_N - N a_N)`; with `e = 1`, for `π = γ⁻¹`, it is `q^(-a_N)`. -/
theorem shift_scalars (q e : Kˣ) (a : Exponent n) :
    (∃ c : Kˣ, scaledShift q e (mon a : Laurent K n) = (c : K) • mon (rotate n a) ∧
      (e ^ (n + 1) = q →
        c ^ (n + 1) = q ^ ((∑ j, a j) - ((n : ℤ) + 1) * a (Fin.last n)))) ∧
      (shift q).symm (mon a : Laurent K n) =
        ((q ^ (-a (Fin.last n)) : Kˣ) : K) • mon (rotate n a) := by
  have h : ∀ e : Kˣ,
      scaledShift q e (mon a : Laurent K n) = (shiftScalar q e a : K) • mon (rotate n a) := fun e => by
    simp [scaledShift_single, shiftHom, mon, AddMonoidAlgebra.smul_single]
  refine ⟨⟨_, h e, fun he => ?_⟩, ?_⟩
  · subst he
    simp only [shiftScalar, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  · rw [← scaledShift_one, h 1, shiftScalar, one_zpow, one_mul]

/-- In three variables `γ = s_2 s_1 ∂_1` has `X_1 ↦ q X_3`, `X_2 ↦ X_1` and `X_3 ↦ X_2`. -/
theorem shift_values (q : Kˣ) :
    shift q (mon ![1, 0, 0] : Laurent K 2) = (q : K) • mon ![0, 0, 1] ∧
      shift q (mon ![0, 1, 0] : Laurent K 2) = mon ![1, 0, 0] ∧
        shift q (mon ![0, 0, 1] : Laurent K 2) = mon ![0, 1, 0] := by
  have h : shift q = (scaledShift q 1 : Laurent K 2 ≃ₐ[K] Laurent K 2).symm := by
    rw [scaledShift_one, AlgEquiv.symm_symm]
  rw [h]
  refine ⟨(AlgEquiv.symm_apply_eq _).2 ?_, (AlgEquiv.symm_apply_eq _).2 ?_,
    (AlgEquiv.symm_apply_eq _).2 ?_⟩
  · rw [map_smul, shift_X3, smul_smul]
    simp
  · rw [shift_X1]
    simp
  · rw [shift_mon, show rotate 2 ![0, 1, 0] = ![0, 0, 1] by funext j; fin_cases j <;> rfl]
    simp [shiftScalar]

/-- The evaluation point is `t^(-(N-1)/2)` times the point `(t^(N-1), …, t, 1)` of Gorsky and
Neguț read in reverse order, so on symmetric homogeneous polynomials they differ by a monomial. -/
theorem evalRho_mon_reverse (v : Kˣ) (a : Exponent n) :
    evalRho v (mon (fun j => a j.rev) : Laurent K n) =
      ((v ^ (-(n : ℤ) * ∑ j, a j) * ∏ j : Fin (n + 1), (v ^ 2) ^ (((n : ℤ) - j) * a j) : Kˣ) : K) := by
  have h : rhoScalar v (fun j => a j.rev) =
      v ^ (-(n : ℤ) * ∑ j, a j) * ∏ j : Fin (n + 1), (v ^ 2) ^ (((n : ℤ) - j) * a j) := by
    have hp : ∀ (s : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℤ),
        ∏ j ∈ s, (v ^ 2) ^ f j = v ^ (∑ j ∈ s, 2 * f j) := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert j t hj ih =>
        rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add, zpow_mul]
        norm_cast
    rw [rhoScalar, hp, ← zpow_add, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Equiv.sum_comp Fin.revPerm]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
    have hj : (j : ℕ) < n + 1 := j.isLt
    rw [show ((n + 1 - (j + 1) : ℕ) : ℤ) = (n : ℤ) - j by omega]
    ring
  simp [evalRho, mon, h]

/-- In three variables the evaluation point is `(t⁻¹, 1, t)`. -/
theorem evalRho_values (v : Kˣ) :
    evalRho v (mon ![1, 0, 0] : Laurent K 2) = ((v : K) ^ 2)⁻¹ ∧
      evalRho v (mon ![0, 1, 0] : Laurent K 2) = 1 ∧
        evalRho v (mon ![0, 0, 1] : Laurent K 2) = (v : K) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [evalRho, mon, rhoScalar, Fin.sum_univ_three, zpow_ofNat]

/-- A concrete value: at `t = 4` the first variable of three goes to `1/4`. -/
example : evalRho (Units.mk0 (2 : ℚ) two_ne_zero) (mon ![1, 0, 0] : Laurent ℚ 2) = 1 / 4 := by
  rw [(evalRho_values _).1]; norm_num

/-- The evaluation sees `T_i` as `t^(1/2)`, which singles out its point. -/
theorem evalRho_demazureLusztig (v : Kˣ) (i : Fin n) (f : Laurent K n) :
    evalRho v (demazureLusztig v i f) = (v : K) * evalRho v f := by
  have hz : evalRho v (mon (root i) : Laurent K n) = ((v : K) ^ 2)⁻¹ := by
    have h : ∑ j : Fin (n + 1), (2 * (j : ℤ) - n) * root i j = -2 := by
      simp only [root, eps, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp
      ring
    simp [evalRho, mon, rhoScalar, h, zpow_ofNat]
  have h := congrArg (evalRho v) (demazureLusztig_spec v i f)
  simp only [map_mul, map_sub, map_one, map_add, map_smul, smul_eq_mul, hz, Units.val_inv_eq_inv_val]
    at h
  have hv := v.ne_zero
  by_cases h1 : (v : K) ^ 2 = 1
  · have hu : v ^ 2 = 1 := Units.ext (by simpa using h1)
    have hr : ∀ a : Exponent n, rhoScalar v a = v ^ (-(n : ℤ) * ∑ j, a j) := fun a => by
      rw [rhoScalar, show ∑ j : Fin (n + 1), (2 * (j : ℤ) - n) * a j =
        2 * ∑ j : Fin (n + 1), (j : ℤ) * a j + -(n : ℤ) * ∑ j, a j by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring, zpow_add, zpow_mul, zpow_ofNat, hu,
        one_zpow, one_mul]
    have hs : (evalRho v).comp (simpleSwap i).toAlgHom = evalRho v :=
      AddMonoidAlgebra.algHom_ext (fun a => by
        have ha : ∑ j, swapExponent i a j = ∑ j, a j := Equiv.sum_comp _ a
        simp [evalRho, simpleSwap, hr, ha]) (Subsingleton.elim _ _)
    have hs' : evalRho v (simpleSwap i f) = evalRho v f := AlgHom.congr_fun hs f
    have hv' : ((v : K))⁻¹ = v := by
      rw [inv_eq_iff_eq_inv, ← mul_eq_one_iff_eq_inv₀ hv, ← sq, h1]
    simp [demazureLusztig, hs', hv']
  · have h2 : ((v : K) ^ 2)⁻¹ - 1 ≠ 0 := fun h0 => h1 (by
      rwa [sub_eq_zero, inv_eq_one] at h0)
    refine mul_left_cancel₀ h2 (h.trans ?_)
    field_simp
    ring

/-- The operator is not a scalar: something it fails. -/
theorem demazureLusztig_not_scalar :
    demazureLusztig (Units.mk0 (2 : ℚ) two_ne_zero) (0 : Fin 1) ≠
      (2 : ℚ) • (LinearMap.id : Laurent ℚ 1 →ₗ[ℚ] Laurent ℚ 1) := by
  intro h
  have h' := congrArg (evalRho 1) (LinearMap.congr_fun h (mon ![1, 0]))
  rw [demazureLusztig_X1] at h'
  simp [evalRho, mon, rhoScalar] at h'
  norm_num at h'

/-- The exponents of three variables are combinations of three unit vectors. -/
theorem exponent_three (a : Exponent 2) :
    a = a 0 • eps 0 + a 1 • eps 1 + a 2 • eps 2 := by
  funext j; fin_cases j <;> simp [eps]

/-- Every monomial is invertible, and monomials multiply by adding exponents. -/
theorem laurent_monomials (a b : Exponent n) :
    (mon a * mon b : Laurent K n) = mon (a + b) ∧ (mon a * mon (-a) : Laurent K n) = 1 := by
  simp [mon, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

/-- In two variables the monomials `X_1` and `X_2` differ. -/
theorem laurent_two_variables : (mon ![1, 0] : Laurent K 1) ≠ mon ![0, 1] := by
  intro h
  have := congrFun (AddMonoidAlgebra.single_left_injective one_ne_zero h) 0
  simp at this

/-- `T X_1² = t^(-1/2) X_2² - (t^(1/2) - t^(-1/2)) X_1 X_2`, the exponent difference `-2`. -/
theorem demazureLusztig_square_neg (v : Kˣ) :
    demazureLusztig v (0 : Fin 1) (mon ![2, 0] : Laurent K 1) =
      (↑v⁻¹ : K) • mon ![0, 2] - ((v : K) - ↑v⁻¹) • mon ![1, 1] := by
  refine mul_left_cancel₀ (mon_sub_one_ne_zero (K := K) (root_ne_zero (0 : Fin 1))) ?_
  have hr : root (0 : Fin 1) = ![1, -1] := by funext j; fin_cases j <;> simp [root, eps]
  have hs : swapExponent (0 : Fin 1) ![2, 0] = ![0, 2] := by
    funext j; fin_cases j <;> simp [swapExponent]
  rw [demazureLusztig_spec, simpleSwap_mon, hs, hr]
  have h1 : ![(1 : ℤ), -1] + ![0, 2] = ![1, 1] := by decide
  have h2 : ![(1 : ℤ), -1] + ![1, 1] = ![2, 0] := by decide
  simp only [sub_mul, one_mul, mul_sub, mul_smul_comm, mon_mul, h1, h2, smul_sub]
  module

/-- Property. The quadratic relation `(T - t^(1/2)) (T + t^(-1/2)) = 0` holds on every Laurent
polynomial. -/
theorem demazureLusztig_hecke (v : Kˣ) (i : Fin n) (f : Laurent K n) :
    demazureLusztig v i (demazureLusztig v i f + (↑v⁻¹ : K) • f) =
      (v : K) • (demazureLusztig v i f + (↑v⁻¹ : K) • f) := by
  rw [map_add, map_smul, demazureLusztig_quadratic, smul_add, smul_smul, ← Units.val_mul,
    mul_inv_cancel, Units.val_one]
  module

/-- Property. Neighbouring operators satisfy the braid relation `T_i T_(i+1) T_i =
T_(i+1) T_i T_(i+1)` on every Laurent polynomial. -/
theorem demazureLusztig_braid_next (v : Kˣ) {i j : Fin n} (h : (j : ℕ) = i + 1) (f : Laurent K n) :
    demazureLusztig v i (demazureLusztig v j (demazureLusztig v i f)) =
      demazureLusztig v j (demazureLusztig v i (demazureLusztig v j f)) := by
  have hij : j.castSucc = i.succ := Fin.ext h
  refine demazureLusztig_braid v ?_ ?_ (fun a => funext fun k => congrArg a ?_) f
  · rw [root, root, map_sub, swapExponent_eps, swapExponent_eps, hij, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (x := j.succ) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega)]
    abel
  · rw [root, root, map_sub, swapExponent_eps, swapExponent_eps, ← hij, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (x := i.castSucc) (by simp [Fin.ext_iff]; omega)
        (by simp [Fin.ext_iff]; omega)]
    abel
  · show Equiv.swap _ _ (Equiv.swap _ _ (Equiv.swap _ _ k)) =
      Equiv.swap _ _ (Equiv.swap _ _ (Equiv.swap _ _ k))
    rw [hij]
    refine swap_braid ?_ ?_ ?_ k <;> simp [Fin.ext_iff] <;> omega

/-- Property. Operators with indices at distance two or more commute. -/
theorem demazureLusztig_comm_of_far (v : Kˣ) {i j : Fin n} (h : (i : ℕ) + 1 < j)
    (f : Laurent K n) :
    demazureLusztig v i (demazureLusztig v j f) = demazureLusztig v j (demazureLusztig v i f) := by
  refine demazureLusztig_far v ?_ ?_ (swapExponent_comm h) f
  all_goals
    rw [root, map_sub]
    congr 1 <;> refine swapExponent_eps_of_ne _ ?_ ?_ <;> simp [Fin.ext_iff] <;> omega

/-- The relations of `T_i` with the variables: `T_i X_i T_i = X_(i+1)`, and `T_i` commutes with the
other variables. -/
theorem demazureLusztig_variables (v : Kˣ) (i : Fin n) (f : Laurent K n) :
    demazureLusztig v i (mon (eps i.castSucc) * demazureLusztig v i f) = mon (eps i.succ) * f ∧
      ∀ k, k ≠ i.castSucc → k ≠ i.succ →
        demazureLusztig v i (mon (eps k) * f) = mon (eps k) * demazureLusztig v i f := by
  refine ⟨demazureLusztig_eps v i f, fun k hk hk' => demazureLusztig_mul v i ?_ f⟩
  have : swapExponent i (eps k) = eps k := by
    funext j
    simp only [swapExponent, AddEquiv.coe_mk, Equiv.coe_fn_mk, Function.comp_apply, eps,
      Pi.single_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hk hk']
  simp [mon, simpleSwap, this]

/-- The relations determine the operator: `T_i` is the only linear operator with
`T 1 = t^(1/2)` and `(T - t^(1/2)) (T + t^(-1/2)) = 0` that has `T X_i T = X_(i+1)` and commutes with
the other variables. -/
theorem demazureLusztig_unique (v : Kˣ) (i : Fin n) (L : Laurent K n →ₗ[K] Laurent K n)
    (h1 : L 1 = (v : K) • 1)
    (hq : ∀ f, L (L f) = ((v : K) - ↑v⁻¹) • L f + f)
    (hx : ∀ f, L (mon (eps i.castSucc) * L f) = mon (eps i.succ) * f)
    (hk : ∀ k, k ≠ i.castSucc → k ≠ i.succ → ∀ f, L (mon (eps k) * f) = mon (eps k) * L f) :
    L = demazureLusztig v i := by
  set T := demazureLusztig (K := K) v i with hT
  set c : K := (v : K) - ↑v⁻¹ with hc
  have inv : ∀ (k : Fin (n + 1)) (f : Laurent K n), mon (eps k) * (mon (-eps k) * f) = f :=
    fun k f => by rw [← mul_assoc, (laurent_monomials _ 0).2, one_mul]
  have cancel : ∀ (k : Fin (n + 1)) {f g : Laurent K n}, mon (eps k) * f = mon (eps k) * g → f = g :=
    fun k f g h => by
      have := congrArg (mon (-eps k) * ·) h
      simpa only [← mul_assoc, mul_comm (mon (-eps k)) (mon (eps k)), (laurent_monomials _ 0).2,
        one_mul] using this
  have up : ∀ M : Laurent K n →ₗ[K] Laurent K n, (∀ f, M (M f) = c • M f + f) →
      (∀ f, M (mon (eps i.castSucc) * M f) = mon (eps i.succ) * f) → ∀ f,
        M (mon (eps i.castSucc) * f) = mon (eps i.succ) * (M f - c • f) ∧
        M (mon (eps i.succ) * f) = mon (eps i.castSucc) * M f + c • (mon (eps i.succ) * f) := by
    intro M hM hMx f
    constructor
    · have := hMx (M f - c • f)
      rwa [map_sub, map_smul, hM, add_sub_cancel_left] at this
    · have := congrArg M (hMx f)
      rw [hM, hMx] at this
      rw [← this, add_comm]
  have hL := up L hq hx
  have hT' := up T (fun f => demazureLusztig_quadratic v i f) fun f =>
    (demazureLusztig_variables v i f).1
  -- the two operators agree on a product with a variable or its inverse if they do on the factor
  have mul : ∀ (k : Fin (n + 1)) (f : Laurent K n), L f = T f →
      L (mon (eps k) * f) = T (mon (eps k) * f) ∧ L (mon (-eps k) * f) = T (mon (-eps k) * f) := by
    intro k f hf
    have hf' : ∀ g, mon (eps k) * g = f → L (mon (eps k) * g) = T (mon (eps k) * g) :=
      fun g hg => by rw [hg, hf]
    by_cases e : k = i.castSucc
    · subst e
      refine ⟨by rw [(hL f).1, (hT' f).1, hf], ?_⟩
      have := hf' _ (inv _ f)
      rw [(hL _).1, (hT' _).1] at this
      exact sub_left_injective (cancel _ this)
    · by_cases e' : k = i.succ
      · subst e'
        refine ⟨by rw [(hL f).2, (hT' f).2, hf], ?_⟩
        have := hf' _ (inv _ f)
        rw [(hL _).2, (hT' _).2] at this
        exact cancel _ (add_left_injective _ this)
      · have hTk := (demazureLusztig_variables v i · |>.2 k e e')
        refine ⟨by rw [hk k e e', hT, hTk, ← hT, hf], ?_⟩
        have := hf' _ (inv _ f)
        rw [hk k e e', hT, hTk] at this
        exact cancel _ this
  let S : AddSubgroup (Exponent n) :=
    { carrier := {a | ∀ f, L f = T f →
        L (mon a * f) = T (mon a * f) ∧ L (mon (-a) * f) = T (mon (-a) * f)}
      zero_mem' := fun f hf => by simpa [mon_zero] using hf
      add_mem' := fun {a b} ha hb f hf => by
        rw [neg_add, ← mon_mul, ← mon_mul, mul_assoc, mul_assoc]
        exact ⟨(ha _ (hb f hf).1).1, (ha _ (hb f hf).2).2⟩
      neg_mem' := fun {a} ha f hf => by rw [neg_neg]; exact (ha f hf).symm }
  have hS : ∀ a : Exponent n, a ∈ S := fun a => by
    rw [show a = ∑ k, a k • eps k by
      funext j; simp [eps, Finset.sum_apply, Pi.single_apply]]
    exact S.sum_mem fun k _ => S.zsmul_mem (fun f hf => mul k f hf) _
  refine (AddMonoidAlgebra.basis (Exponent n) K).ext fun a => ?_
  have := (hS a 1 (by rw [h1, hT, demazureLusztig_one])).1
  rwa [mul_one] at this

/-- The `r`-th power of the shift rotates exponents by `r` and takes the factor `q⁻¹` from each of
the last `r` variables. -/
theorem shift_iterate_mon (q e : Kˣ) (a : Exponent n) (r : ℕ) :
    (scaledShift q e)^[r] (mon a : Laurent K n) =
      ((e ^ ((r : ℤ) * ∑ j, a j) *
          q ^ (-∑ k ∈ Finset.range r, a (Fin.last n - (k : Fin (n + 1)))) : Kˣ) : K) •
        mon (fun j => a (j - (r : Fin (n + 1)))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, shift_mon, smul_smul, ← Units.val_mul]
    have hr : rotate n (fun j => a (j - (r : Fin (n + 1)))) =
        fun j => a (j - ((r + 1 : ℕ) : Fin (n + 1))) := by
      funext j
      show a ((finRotate (n + 1)).symm j - (r : Fin (n + 1))) = _
      rw [show (finRotate (n + 1)).symm j = j - 1 by
        rw [Equiv.symm_apply_eq, finRotate_apply, sub_add_cancel],
        Nat.cast_succ, sub_sub, add_comm (1 : Fin (n + 1))]
    have hs : ∑ j, a (j - (r : Fin (n + 1))) = ∑ j, a j :=
      Equiv.sum_comp (Equiv.subRight (r : Fin (n + 1))) a
    rw [hr, shiftScalar, hs]
    congr 2
    rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add, Finset.sum_range_succ]
    congr 2 <;> push_cast <;> ring

/-- The exponents met by the last `r` rotations are those of the last `r` variables. -/
theorem sum_last_variables (a : Exponent n) {r : ℕ} (hr : r ≤ n + 1) :
    ∑ k ∈ Finset.range r, a (Fin.last n - (k : Fin (n + 1))) =
      ∑ j : Fin (n + 1), if n + 1 - r ≤ (j : ℕ) then a j else 0 := by
  induction r with
  | zero =>
    refine (Finset.sum_eq_zero fun j _ => if_neg ?_).symm
    omega
  | succ r ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    have hj : ((Fin.last n - (r : Fin (n + 1)) : Fin (n + 1)) : ℕ) = n - r := by
      rw [Fin.sub_val_of_le (Fin.le_last _), Fin.val_last, Fin.val_natCast,
        Nat.mod_eq_of_lt (by omega)]
    rw [← Fintype.sum_ite_eq (Fin.last n - (r : Fin (n + 1))) a, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.ext_iff, hj]
    split_ifs <;> omega

/-- The operators `π_r`, `r = 1, …, N - 1`, are the powers of the shift with `e^N = q`: the
scalar `c` at `X^a` is `q^((ω_(N-r), a))`, stated through `c^N`, where `N (ω_(N-r), a)` is the sum
of `a_j` times `N - (N - r)` for the first `N - r` variables and `-(N - r)` for the others, and
`π_N = 1`. -/
theorem shift_iterate_pairing (q e : Kˣ) (h : e ^ (n + 1) = q) (a : Exponent n) {r : ℕ}
    (hr : r ≤ n + 1) :
    (∃ c : Kˣ, (scaledShift q e)^[r] (mon a : Laurent K n) =
        (c : K) • mon (fun j => a (j - (r : Fin (n + 1)))) ∧
      c ^ (n + 1) = q ^ (∑ j : Fin (n + 1),
        a j * ((if (j : ℕ) < n + 1 - r then ((n : ℤ) + 1) else 0) - ((n : ℤ) + 1 - r)))) ∧
      (scaledShift q e)^[n + 1] (mon a : Laurent K n) = mon a := by
  have key : ∑ j : Fin (n + 1),
      a j * ((if (j : ℕ) < n + 1 - r then ((n : ℤ) + 1) else 0) - ((n : ℤ) + 1 - r)) =
        (r : ℤ) * ∑ j, a j -
          ((n : ℤ) + 1) * ∑ j : Fin (n + 1), if n + 1 - r ≤ (j : ℕ) then a j else 0 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> first | omega | ring
  refine ⟨⟨_, shift_iterate_mon q e a r, ?_⟩, ?_⟩
  · subst h
    rw [key, sum_last_variables a hr]
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add]
    congr 1
    push_cast
    ring
  · subst h
    rw [shift_iterate_mon, sum_last_variables a le_rfl]
    simp [← zpow_natCast, ← zpow_mul]

/-- In three variables `π_1` sends `X_(ω_2) = X_1 X_2` to `q^(2/3) X_2 X_3` and `π_2` sends
`X_(ω_1) = X_1` to `q^(2/3) X_3`, with `q^(1/3) = e`. -/
theorem shift_pairing_values (e : Kˣ) :
    scaledShift (e ^ 3) e (mon ![1, 1, 0] : Laurent K 2) = ((e : K) ^ 2) • mon ![0, 1, 1] ∧
      scaledShift (e ^ 3) e (scaledShift (e ^ 3) e (mon ![1, 0, 0] : Laurent K 2)) =
        ((e : K) ^ 2) • mon ![0, 0, 1] := by
  have hr : rotate 2 ![1, 1, 0] = ![0, 1, 1] := by funext j; fin_cases j <;> rfl
  refine ⟨?_, ?_⟩
  · rw [shift_mon, hr]
    simp [shiftScalar, Fin.sum_univ_three, zpow_ofNat]
  · rw [shift_X1, map_smul, shift_mon,
      show rotate 2 ![0, 1, 0] = ![0, 0, 1] by funext j; fin_cases j <;> rfl, smul_smul]
    simp [shiftScalar, Fin.sum_univ_three, sq]

/-- The operator `γ` on a monomial. -/
theorem gamma_mon (q : Kˣ) (a : Exponent n) :
    shift q (mon a : Laurent K n) = ((q ^ a 0 : Kˣ) : K) • mon fun j => a (finRotate (n + 1) j) := by
  have h : (rotate n).symm a = fun j => a (finRotate (n + 1) j) := rfl
  simp [shift, shiftInvHom, mon, h, shiftScalar, AddMonoidAlgebra.smul_single]

/-- The operator `∂_(i+1)`: a polynomial `f` goes to `f(x_1, …, q x_(i+1), …, x_N)`. -/
noncomputable def scaleVariable (q : Kˣ) (i : Fin (n + 1)) : Laurent K n →ₐ[K] Laurent K n :=
  AddMonoidAlgebra.lift K (Laurent K n) (Exponent n)
    { toFun := fun a => AddMonoidAlgebra.single a.toAdd ((q ^ a.toAdd i : Kˣ) : K)
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by simp [AddMonoidAlgebra.single_mul_single, zpow_add] }

/-- The operator `∂_(i+1)` on a monomial. -/
theorem scaleVariable_mon (q : Kˣ) (i : Fin (n + 1)) (a : Exponent n) :
    scaleVariable q i (mon a : Laurent K n) = ((q ^ a i : Kˣ) : K) • mon a := by
  simp [scaleVariable, mon, AddMonoidAlgebra.smul_single]

/-- The exchanges `s_1, …, s_(N-1)` in this order carry the first exponent to the last place. -/
theorem foldl_swapExponent (a : Exponent n) :
    (List.finRange n).foldl (fun b i => swapExponent i b) a =
      fun j => a (finRotate (n + 1) j) := by
  have key : ∀ k ≤ n, ((List.finRange n).take k).foldl (fun b i => swapExponent i b) a =
      fun j : Fin (n + 1) =>
        if (j : ℕ) < k then a (j + 1) else if (j : ℕ) = k then a 0 else a j := by
    intro k hk
    induction k with
    | zero =>
      funext j
      by_cases h : (j : ℕ) = 0
      · simp [show j = 0 from Fin.ext h]
      · simp [h]
    | succ k ih =>
      have hg : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, by omega⟩] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hk), List.getElem_finRange]
        rfl
      rw [hg, List.foldl_append, ih (by omega)]
      funext j
      simp only [List.foldl_cons, List.foldl_nil, swapExponent, AddEquiv.coe_mk, Equiv.coe_fn_mk,
        Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 <;>
        simp_all [Fin.ext_iff] <;> try omega
      all_goals exact congrArg a (Fin.ext (by
        rw [Fin.val_add_one_of_lt (Fin.lt_def.2 (by rw [Fin.val_last]; omega)), h1]))
  have h := key n le_rfl
  rw [List.take_of_length_le (by simp)] at h
  rw [h]
  funext j
  rw [finRotate_apply]
  split_ifs with h1 h2
  · rfl
  · rw [show j = Fin.last n from Fin.ext h2, Fin.last_add_one]
  · omega

/-- The operator is `γ = s_(N-1) ⋯ s_1 ∂_1`. -/
theorem shift_eq_gamma (q : Kˣ) (f : Laurent K n) :
    shift q f = (List.ofFn (simpleSwap (K := K) (n := n))).reverse.prod (scaleVariable q 0 f) := by
  have hl : ∀ (l : List (Fin n)) (a : Exponent n),
      (l.map (simpleSwap (K := K) (n := n))).reverse.prod (mon a) =
        mon (l.foldl (fun b i => swapExponent i b) a) := by
    intro l
    induction l with
    | nil => intro a; rfl
    | cons i l ih =>
      intro a
      rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
        AlgEquiv.mul_apply, simpleSwap_mon, ih, List.foldl_cons]
  have h : (shift q).toAlgHom =
      ((List.ofFn (simpleSwap (K := K) (n := n))).reverse.prod.toAlgHom).comp
        (scaleVariable q 0) := by
    refine AddMonoidAlgebra.algHom_ext (fun a => ?_) (Subsingleton.elim _ _)
    show shift q (mon a) = (List.ofFn simpleSwap).reverse.prod (scaleVariable q 0 (mon a))
    rw [scaleVariable_mon, map_smul, List.ofFn_eq_map, hl, foldl_swapExponent, gamma_mon]
  exact DFunLike.congr_fun h f

/-- The power `γ^N` multiplies every variable by `q`. -/
theorem shift_iterate_card (q : Kˣ) (a : Exponent n) :
    (shift q)^[n + 1] (mon a : Laurent K n) = ((q ^ ∑ j, a j : Kˣ) : K) • mon a := by
  have h : ∀ r : ℕ, (shift q)^[r] (mon a : Laurent K n) =
      ((q ^ ∑ k ∈ Finset.range r, a (Fin.ofNat (n + 1) k) : Kˣ) : K) •
        mon fun j => a (j + Fin.ofNat (n + 1) r) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, map_smul, gamma_mon, smul_smul, ← Units.val_mul,
        ← zpow_add, Finset.sum_range_succ, zero_add]
      congr 2
      funext j
      rw [finRotate_apply, add_assoc]
      congr 2
      ext
      simp [Fin.val_add, add_comm]
  rw [h, ← Fin.sum_univ_eq_sum_range fun k => a (Fin.ofNat (n + 1) k)]
  simp

/-- `T_i γ = γ T_(i+1)`. -/
theorem shift_intertwines (q v : Kˣ) {i j : Fin n} (h : (j : ℕ) = i + 1) (f : Laurent K n) :
    demazureLusztig v i (shift q f) = shift q (demazureLusztig v j f) := by
  have := shift_demazureLusztig q 1 v h (shift q f)
  rw [scaledShift_one, AlgEquiv.symm_apply_apply] at this
  rw [← this, AlgEquiv.apply_symm_apply]

/-- The element `X_0 = q X_θ⁻¹` of the affine root, `X_θ = X_1 / X_N`: `π` carries it to `X_(α_1) = X_1 / X_2`. -/
theorem shift_affineRoot (q : Kˣ) :
    (shift q).symm ((q : K) • mon (eps (Fin.last (n + 1)) - eps 0) : Laurent K (n + 1)) =
      mon (root 0) := by
  rw [AlgEquiv.symm_apply_eq, gamma_mon]
  have h0 : (root 0 : Exponent (n + 1)) 0 = 1 := by simp [root, eps]
  rw [h0, zpow_one]
  congr 2
  funext j
  rw [finRotate_apply]
  have e0 : j + 1 = 0 ↔ j = Fin.last (n + 1) := by
    rw [← Fin.last_add_one, add_left_inj]
  have e1 : j + 1 = 1 ↔ j = 0 := by rw [add_eq_right]
  simp [root, eps, Pi.single_apply, e0, e1]

/-- In two variables the operator `δ_1 = Y_1 + Y_2`, where `Y_1 = t^(1/2) T γ` and
`Y_2 = t^(1/2) γ T⁻¹`, has on the Macdonald polynomial `X_1 + X_2` the eigenvalue `t q + 1`, and on
`1` the eigenvalue `t + 1`. -/
theorem shift_deltaOne (q v : Kˣ) :
    let T := demazureLusztig (K := K) v (0 : Fin 1)
    let δ : Laurent K 1 → Laurent K 1 := fun f =>
      (v : K) • T (shift q f) + (v : K) • shift q (T f - ((v : K) - ↑v⁻¹) • f)
    δ (mon ![1, 0] + mon ![0, 1]) = ((v : K) ^ 2 * q + 1) • (mon ![1, 0] + mon ![0, 1]) ∧
      δ 1 = ((v : K) ^ 2 + 1) • 1 := by
  intro T δ
  have h1 : shift q (mon ![1, 0] : Laurent K 1) = (q : K) • mon ![0, 1] := by
    rw [gamma_mon, show (fun j => ![(1 : ℤ), 0] (finRotate 2 j)) = ![0, 1] by
      funext j; fin_cases j <;> rfl]
    simp
  have h2 : shift q (mon ![0, 1] : Laurent K 1) = mon ![1, 0] := by
    rw [gamma_mon, show (fun j => ![(0 : ℤ), 1] (finRotate 2 j)) = ![1, 0] by
      funext j; fin_cases j <;> rfl]
    simp
  have hv : (v : K) * (v : K)⁻¹ = 1 := mul_inv_cancel₀ v.ne_zero
  constructor
  · simp only [δ, T, map_add, map_sub, map_smul, h1, h2, demazureLusztig_X1, demazureLusztig_X2,
      Units.val_inv_eq_inv_val]
    match_scalars
    all_goals linear_combination hv
  · simp only [δ, T, map_sub, map_smul, map_one, demazureLusztig_one, Units.val_inv_eq_inv_val]
    match_scalars
    linear_combination hv

/-- The divided difference on a monomial. -/
theorem dividedDifference_mon (i : Fin n) (a : Exponent n) :
    dividedDifference i (mon a : Laurent K n) =
      mon a * geomQuotient (root i) (a i.succ - a i.castSucc) := by
  rw [mon, ← AddMonoidAlgebra.basis_apply, dividedDifference, Module.Basis.constr_basis,
    AddMonoidAlgebra.basis_apply, mon]

/-- The polynomials in `X_1, …, X_N` are a subring of the Laurent polynomials that the variables,
the operators `T_i` and `γ` map to itself: the module of the polynomial representation in the source. -/
theorem laurent_polynomials (q v : Kˣ) :
    let φ : MvPolynomial (Fin (n + 1)) K →ₐ[K] Laurent K n :=
      MvPolynomial.aeval fun j => mon (eps j)
    Function.Injective φ ∧ ∀ p, (∀ i, ∃ p', demazureLusztig v i (φ p) = φ p') ∧
      ∃ p', shift q (φ p) = φ p' := by
  intro φ
  have hmon : ∀ (s : Fin (n + 1) →₀ ℕ) (c : K),
      φ (MvPolynomial.monomial s c) = c • mon fun j => (s j : ℤ) := by
    intro s c
    rw [MvPolynomial.aeval_monomial, Algebra.smul_def]
    congr 1
    induction s using Finsupp.induction_linear with
    | zero => simp [← Pi.zero_def, mon_zero]
    | add s t hs ht =>
      rw [Finsupp.prod_add_index' (by simp) (by simp [pow_add]), hs, ht, mon_mul]
      rfl
    | single i k =>
      rw [Finsupp.prod_single_index (by simp), mon, AddMonoidAlgebra.single_pow, one_pow, mon]
      congr 1
      funext j
      by_cases h : j = i
      · subst h; simp [eps]
      · simp [eps, h]
  have hcoeff : ∀ (p : MvPolynomial (Fin (n + 1)) K) (s : Fin (n + 1) →₀ ℕ),
      (φ p).coeff (fun j => (s j : ℤ)) = p.coeff s := by
    intro p s
    induction p using MvPolynomial.induction_on' with
    | monomial t c =>
      rw [hmon, MvPolynomial.coeff_monomial, mon, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      refine if_congr ⟨fun h => Finsupp.ext fun j => ?_, fun h => by rw [h]⟩ rfl rfl
      exact_mod_cast congrFun h j
    | add p p' hp hp' => simp [hp, hp']
  have hmem : ∀ b : Exponent n, (∀ j, 0 ≤ b j) → mon b ∈ LinearMap.range φ.toLinearMap := by
    intro b hb
    refine ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j => (b j).toNat) 1, ?_⟩
    show φ _ = _
    rw [hmon, one_smul]
    congr 1
    funext j
    simp [hb j]
  have hop : ∀ L : Laurent K n →ₗ[K] Laurent K n,
      (∀ b : Exponent n, (∀ j, 0 ≤ b j) → L (mon b) ∈ LinearMap.range φ.toLinearMap) →
        ∀ p, ∃ p', L (φ p) = φ p' := by
    intro L hL p
    suffices h : L (φ p) ∈ LinearMap.range φ.toLinearMap by
      obtain ⟨p', hp'⟩ := h
      exact ⟨p', hp'.symm⟩
    induction p using MvPolynomial.induction_on' with
    | monomial t c =>
      rw [hmon, map_smul]
      exact Submodule.smul_mem _ _ (hL _ fun j => Int.natCast_nonneg _)
    | add p p' hp hp' =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hp hp'
  refine ⟨fun p p' h => MvPolynomial.ext _ _ fun s => by rw [← hcoeff, ← hcoeff, h],
    fun p => ⟨fun i => hop _ (fun b hb => ?_) p, hop (shift q).toLinearMap (fun b hb => ?_) p⟩⟩
  · rw [demazureLusztig, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      dividedDifference_mon, AlgEquiv.toLinearMap_apply, simpleSwap_mon]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem _ fun j => hb _))
      (Submodule.smul_mem _ _ ?_)
    have hr : ∀ (m : ℤ), 0 ≤ b i.castSucc + m → 0 ≤ b i.succ - m →
        mon b * mon (m • root i) ∈ LinearMap.range φ.toLinearMap := by
      intro m h1 h2
      rw [mon_mul]
      refine hmem _ fun j => ?_
      have hj := hb j
      have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
      by_cases e1 : j = i.castSucc
      · subst e1; simpa [root, eps, hne] using h1
      · by_cases e2 : j = i.succ
        · subst e2; simpa [root, eps, hne.symm, sub_eq_add_neg] using h2
        · simpa [root, eps, e1, e2] using hj
    have h1 := hb i.castSucc
    have h2 := hb i.succ
    rcases hd : b i.succ - b i.castSucc with d | d
    · rw [geomQuotient, Finset.mul_sum]
      refine Submodule.sum_mem _ fun k hk => hr _ (by omega) ?_
      have := Finset.mem_range.1 hk
      simp only [Int.ofNat_eq_natCast] at hd
      omega
    · rw [geomQuotient, mul_neg, Finset.mul_sum]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk => hr _ ?_ (by omega))
      have := Finset.mem_range.1 hk
      omega
  · show shift q (mon b) ∈ _
    rw [gamma_mon]
    exact Submodule.smul_mem _ _ (hmem _ fun j => hb _)

/-- The operators `t^(1/2) T_i = t s_i + (t - 1) (s_i - 1) / (X_i / X_(i+1) - 1)` preserve the Laurent
polynomials with coefficients in any ring that holds `t`. -/
theorem laurent_coefficients (R : Subring K) (v : Kˣ) (hv : (v : K) ^ 2 ∈ R) (i : Fin n)
    (f : Laurent K n) (hf : ∀ a, f.coeff a ∈ R) (a : Exponent n) :
    ((v : K) • demazureLusztig v i f).coeff a ∈ R := by
  have hmon : ∀ b c : Exponent n, (mon b : Laurent K n).coeff c ∈ R := fun b c => by
    rw [mon, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    exacts [R.one_mem, R.zero_mem]
  have hdiv : ∀ b c : Exponent n, (dividedDifference i (mon b) : Laurent K n).coeff c ∈ R := by
    intro b c
    rw [dividedDifference_mon]
    rcases b i.succ - b i.castSucc with d | d
    · rw [geomQuotient, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      exact R.sum_mem fun k _ => by rw [mon_mul]; exact hmon _ _
    · rw [geomQuotient, mul_neg, Finset.mul_sum, AddMonoidAlgebra.coeff_neg,
        AddMonoidAlgebra.coeff_sum, Finsupp.neg_apply, Finsupp.finsetSum_apply]
      exact R.neg_mem (R.sum_mem fun k _ => by rw [mon_mul]; exact hmon _ _)
  let L : Laurent K n →ₗ[K] Laurent K n := (v : K) • demazureLusztig v i
  have hL : ∀ b c, (L (mon b)).coeff c ∈ R := fun b c => by
    have h : L (mon b) = (v : K) ^ 2 • mon (swapExponent i b) +
        ((v : K) ^ 2 - 1) • dividedDifference i (mon b) := by
      have hv' : (v : K) * (↑v⁻¹ : K) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [← simpleSwap_mon]
      simp only [L, demazureLusztig, LinearMap.smul_apply, LinearMap.add_apply, smul_add, smul_smul,
        AlgEquiv.toLinearMap_apply, mul_sub, hv', sq]
    rw [h]
    exact R.add_mem (R.mul_mem hv (hmon _ _))
      (R.mul_mem (R.sub_mem hv R.one_mem) (hdiv _ _))
  have hsum : ∀ g : Laurent K n, (L g).coeff a = g.coeff.sum fun b c => c * (L (mon b)).coeff a := by
    intro g
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g g' hg hg' =>
      rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hg, hg', AddMonoidAlgebra.coeff_add,
        Finsupp.sum_add_index' (by simp) (by simp [add_mul])]
    | single b c =>
      rw [show AddMonoidAlgebra.single b c = c • (mon b : Laurent K n) by
        rw [mon, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul,
        AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul, mon,
        AddMonoidAlgebra.coeff_single, Finsupp.smul_single, Finsupp.sum_single_index (by simp)]
      simp [mon]
  exact (hsum f).symm ▸ R.sum_mem fun b _ => R.mul_mem (hf b) (hL b a)

/-- The Laurent polynomials over the weight lattice `P` of `A_n` are the Laurent polynomials in
`X_1, …, X_N` modulo `X_1 ⋯ X_N = 1`: the map to the group algebra of `P = ℤ ω_1 + ⋯ + ℤ ω_n`
that sends `X^a` to `X_b`, `b = ∑ (a_i - a_(i+1)) ω_i`, is onto, its kernel is generated by
`X_1 ⋯ X_N - 1`, and it sends `X_1 ⋯ X_k` to `X_(ω_k)`. -/
theorem laurent_weightLattice :
    ∃ φ : Laurent K n →ₐ[K] AddMonoidAlgebra K (Fin n → ℤ),
      (∀ a, φ (mon a) = AddMonoidAlgebra.single (fun i => a i.castSucc - a i.succ) 1) ∧
        Function.Surjective φ ∧ RingHom.ker φ = Ideal.span {mon (fun _ => 1) - 1} ∧
          ∀ k : Fin n, φ (mon fun j => if j ≤ k.castSucc then 1 else 0) =
            AddMonoidAlgebra.single (Pi.single k 1) 1 := by
  let c : Exponent n →+ (Fin n → ℤ) :=
    { toFun := fun a i => a i.castSucc - a i.succ
      map_zero' := funext fun _ => sub_zero _
      map_add' := fun _ _ => funext fun _ => add_sub_add_comm _ _ _ _ }
  let l : (Fin n → ℤ) →+ Exponent n :=
    { toFun := fun b j => ∑ i : Fin n, if j ≤ i.castSucc then b i else 0
      map_zero' := funext fun _ => by simp
      map_add' := fun _ _ => funext fun _ => by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp }
  have hcl : ∀ b, c (l b) = b := fun b => funext fun i => by
    show (∑ k : Fin n, if i.castSucc ≤ k.castSucc then b k else 0) -
      (∑ k : Fin n, if i.succ ≤ k.castSucc then b k else 0) = b i
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp [Fin.le_def]
    · intro k _ hk
      have hk' : (k : ℕ) ≠ i := fun h => hk (Fin.ext h)
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> omega
    · simp
  let φ : Laurent K n →ₐ[K] AddMonoidAlgebra K (Fin n → ℤ) := AddMonoidAlgebra.mapDomainAlgHom K K c
  have hφ : ∀ a, φ (mon a) = AddMonoidAlgebra.single (c a) 1 := fun a => by simp [φ, mon]
  have hsurj : ∀ g, φ (AddMonoidAlgebra.mapDomainAlgHom K K l g) = g := fun g => by
    have : φ.comp (AddMonoidAlgebra.mapDomainAlgHom K K l) = AlgHom.id K _ :=
      AddMonoidAlgebra.algHom_ext (fun b => by simp [φ, hcl]) (Subsingleton.elim _ _)
    exact DFunLike.congr_fun this g
  let I : Ideal (Laurent K n) := Ideal.span {mon (fun _ => 1) - 1}
  have hI : ∀ m : ℤ, Ideal.Quotient.mk I (mon fun _ => m) = 1 := by
    have h1 : Ideal.Quotient.mk I (mon fun _ => 1) = 1 :=
      Ideal.Quotient.eq.2 (Ideal.subset_span rfl)
    intro m
    induction m using Int.induction_on with
    | zero => rw [← Pi.zero_def, mon_zero, map_one]
    | succ i ih =>
      rw [show (fun _ : Fin (n + 1) => (i : ℤ) + 1) = (fun _ => (i : ℤ)) + fun _ => 1 from rfl,
        ← mon_mul, map_mul, ih, h1, one_mul]
    | pred i ih =>
      rw [← ih, show (fun _ : Fin (n + 1) => -(i : ℤ)) = (fun _ => -(i : ℤ) - 1) + fun _ => 1 by
        funext j; simp [Pi.add_apply], ← mon_mul, map_mul, h1, mul_one]
  have hlc : ∀ a : Exponent n, l (c a) + (fun _ => a (Fin.last n)) = a := fun a => by
    funext j
    show l (c a) j + a (Fin.last n) = a j
    induction j using Fin.reverseInduction with
    | last =>
      have h : ∑ i : Fin n, (if Fin.last n ≤ i.castSucc then c a i else 0) = 0 :=
        Finset.sum_eq_zero fun i _ => if_neg (not_le.2 (Fin.castSucc_lt_last i))
      exact (congrArg (· + a (Fin.last n)) h).trans (zero_add _)
    | cast i ih =>
      have h : l (c a) i.castSucc - l (c a) i.succ = a i.castSucc - a i.succ :=
        congrFun (hcl (c a)) i
      linear_combination h + ih
  have hmk : (Ideal.Quotient.mkₐ K I).comp ((AddMonoidAlgebra.mapDomainAlgHom K K l).comp φ) =
      Ideal.Quotient.mkₐ K I := by
    refine AddMonoidAlgebra.algHom_ext (fun a => ?_) (Subsingleton.elim _ _)
    show Ideal.Quotient.mk I (AddMonoidAlgebra.mapDomainAlgHom K K l (φ (mon a))) =
      Ideal.Quotient.mk I (mon a)
    conv_rhs => rw [← hlc a, ← mon_mul, map_mul, hI, mul_one]
    rw [hφ]
    simp [mon]
  refine ⟨φ, hφ, fun g => ⟨_, hsurj g⟩, le_antisymm (fun f hf => ?_) ?_, fun k => ?_⟩
  · have h := DFunLike.congr_fun hmk f
    simp only [AlgHom.comp_apply, (RingHom.mem_ker).1 hf, map_zero] at h
    exact Ideal.Quotient.eq_zero_iff_mem.1 h.symm
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    show φ (mon (fun _ => 1) - 1) = 0
    rw [map_sub, hφ, map_one, sub_eq_zero, AddMonoidAlgebra.one_def]
    congr 1
  · rw [hφ]
    congr 1
    funext i
    show (if i.castSucc ≤ k.castSucc then (1 : ℤ) else 0) -
      (if i.succ ≤ k.castSucc then 1 else 0) = _
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega

open LaurentPolynomial in
/-- In two variables, at `X_1 = X`, `X_2 = X⁻¹`, the operator is the rank-one operator
`t₃ s + (t̄₃ + t̄₄ X) (1 - X²)⁻¹ (1 - s)` of the `q`-difference operators at `t₃ = v`, `t₄ = 1`: the
two agree on the Laurent polynomials, a polynomial `f` being taken as `f (1 + s)`. -/
theorem demazureLusztig_rankOne (q v : Kˣ) (f : Laurent K 1) :
    let φ : Laurent K 1 →ₐ[K] K[T;T⁻¹] :=
      AddMonoidAlgebra.lift K K[T;T⁻¹] (Exponent 1)
        { toFun := fun a => T (a.toAdd 0 - a.toAdd 1)
          map_one' := by simp
          map_mul' := fun a b => by rw [← T_add]; congr 1; simp; ring }
    let F : K[T;T⁻¹] → RankOne.DifferenceAlgebra K q := fun g =>
      RankOne.toDifferenceAlgebra q (RankOne.evalX q g * (1 + RankOne.s q))
    RankOne.demazureLusztigOperator q v 1 * F (φ f) = F (φ (demazureLusztig v 0 f)) := by
  intro φ F
  have hφ : ∀ a : Exponent 1, φ (mon a) = T (a 0 - a 1) := fun a => by simp [φ, mon]
  have hs : ∀ g : Laurent K 1, φ (simpleSwap 0 g) = invert (φ g) := fun g => by
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g g' hg hg' => simp [hg, hg']
    | single b c =>
      rw [show AddMonoidAlgebra.single b c = c • (mon b : Laurent K 1) by
        rw [mon, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul, map_smul, map_smul,
        map_smul, simpleSwap_mon, hφ, hφ, invert_T]
      simp [swapExponent]
  have hd : φ (dividedDifference 0 f) * (T 0 - T 2) = φ f - invert (φ f) := by
    have h := congrArg φ (dividedDifference_spec 0 f)
    rw [map_mul, map_sub, map_sub, map_one, hφ, hs] at h
    rw [show (root 0 : Exponent 1) 0 - (root 0 : Exponent 1) 1 = 2 by simp [root, eps]] at h
    rw [T_zero]
    linear_combination -h
  have hsF : RankOne.toDifferenceAlgebra q (RankOne.s q) * F (φ f) = F (invert (φ f)) := by
    simp only [F]
    have h : RankOne.s q * RankOne.evalX q (φ f) = RankOne.evalX q (invert (φ f)) * RankOne.s q :=
      (RankOne.evalX_invert_mul q (Multiplicative.ofAdd 1) rfl (φ f)).symm
    rw [← map_mul, ← mul_assoc, h, mul_assoc, mul_add, mul_one, RankOne.s_mul_s,
      add_comm (RankOne.s q)]
  have hF : ∀ g h, F (g * h) = RankOne.toDifferenceAlgebra q (RankOne.evalX q g) * F h := by
    intro g h
    simp only [F, map_mul, mul_assoc]
  have hsub : ∀ g h, F (g - h) = F g - F h := fun g h => by
    simp only [F, map_sub, sub_mul]
  have hu := (RankOne.toDifferenceAlgebra_evalX_mul_overPolynomial q _
    (RankOne.T_zero_sub_T_two_ne_zero (R := K))).1
  have key : RankOne.overPolynomial q (T 0 - T 2) RankOne.T_zero_sub_T_two_ne_zero *
      (F (φ f) - F (invert (φ f))) = F (φ (dividedDifference 0 f)) := by
    rw [← hsub, ← hd, mul_comm, hF, ← mul_assoc, hu, one_mul]
  rw [RankOne.demazureLusztigOperator, add_mul, smul_mul_assoc, hsF, mul_assoc, mul_assoc, sub_mul,
    one_mul, hsF, key]
  simp [demazureLusztig, F, hs, add_mul]

end DAHA.TypeA.OperatorsSanity
