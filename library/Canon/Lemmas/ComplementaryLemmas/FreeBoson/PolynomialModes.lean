import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Derivation.Lie

/-!
# The modes of a chiral boson on polynomials

On the polynomials in `x` and `x₀, x₁, x₂, …` the derivation `∂/∂x`, the multiplications by the
`xᵢ` and the derivations `n ∂/∂xₙ₋₁` are the modes `a₀`, `a_{-i-1}` and `a_n` of a chiral boson. Its
zero mode `q` is the multiplication by `x`.

## Main results

* `ComplementaryLemmas.lie_polynomialMode`: `[a_m, a_n] = m δ_{m+n,0}`.
* `ComplementaryLemmas.lie_polynomialMode_mulLeft`: `[a_n, q] = δ_{n,0}`.
* `ComplementaryLemmas.eventually_polynomialMode_eq_zero`: `a_n` kills a given polynomial for large `n`.
-/

open MvPolynomial

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

/-- The mode `a_n` on the polynomials in `x = X none` and `xᵢ = X (some i)`: the multiplication by
`x_{-n-1}` for `n < 0`, the derivation `∂/∂x` for `n = 0`, and `n ∂/∂x_{n-1}` for `n > 0`. -/
noncomputable def polynomialMode (n : ℤ) : Module.End ℂ (MvPolynomial (Option ℕ) ℂ) :=
  if n < 0 then LinearMap.mulLeft ℂ (X (some (n.natAbs - 1)))
  else if n = 0 then (pderiv none).toLinearMap
  else (n : ℂ) • (pderiv (some (n.natAbs - 1))).toLinearMap

private lemma lie_smul_end {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℂ)
    (A B : Module.End ℂ V) : ⁅A, c • B⁆ = c • ⁅A, B⁆ := by
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma smul_lie_end {V : Type*} [AddCommGroup V] [Module ℂ V] (c : ℂ)
    (A B : Module.End ℂ V) : ⁅c • A, B⁆ = c • ⁅A, B⁆ := by
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

private abbrev P : Type := MvPolynomial (Option ℕ) ℂ

private lemma lie_pderiv_mulLeft (i j : Option ℕ) :
    ⁅(pderiv i : Derivation ℂ P P).toLinearMap, LinearMap.mulLeft ℂ (X j : P)⁆ =
      if i = j then 1 else 0 := by
  refine LinearMap.ext fun p => ?_
  by_cases h : i = j
  · subst h
    simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, pderiv_X_self, mul_one,
      add_sub_cancel_left, ↓reduceIte, Module.End.one_apply]
  · simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
      Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul, pderiv_X_of_ne (Ne.symm h), mul_zero,
      add_zero, sub_self, h, ↓reduceIte, LinearMap.zero_apply]

private lemma lie_mulLeft_pderiv (i j : Option ℕ) :
    ⁅LinearMap.mulLeft ℂ (X j : P), (pderiv i : Derivation ℂ P P).toLinearMap⁆ =
      if i = j then -1 else 0 := by
  rw [← lie_skew, lie_pderiv_mulLeft]
  split_ifs <;> simp only [neg_zero]

private lemma lie_mulLeft_mulLeft (i j : Option ℕ) :
    ⁅LinearMap.mulLeft ℂ (X i : P), LinearMap.mulLeft ℂ (X j : P)⁆ = 0 := by
  refine LinearMap.ext fun p => ?_
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.mulLeft_apply,
    LinearMap.zero_apply]
  ring

private lemma lie_pderiv_pderiv (i j : Option ℕ) :
    ⁅(pderiv i : Derivation ℂ P P).toLinearMap, (pderiv j : Derivation ℂ P P).toLinearMap⁆ = 0 := by
  have hD : ⁅(pderiv i : Derivation ℂ P P), (pderiv j : Derivation ℂ P P)⁆ = 0 := by
    refine MvPolynomial.derivation_ext fun k => ?_
    rw [Derivation.commutator_apply, Derivation.zero_apply]
    by_cases hj : k = j
    · simp only [hj, pderiv_X_self, Derivation.map_one_eq_zero, zero_sub, neg_eq_zero]
      by_cases hi : j = i
      · simp only [hi, pderiv_X_self, Derivation.map_one_eq_zero]
      · simp only [pderiv_X_of_ne hi, map_zero]
    · simp only [pderiv_X_of_ne hj, map_zero, zero_sub, neg_eq_zero]
      by_cases hi : k = i
      · simp only [hi, pderiv_X_self, Derivation.map_one_eq_zero]
      · simp only [pderiv_X_of_ne hi, map_zero]
  refine LinearMap.ext fun p => ?_
  have h := congrArg (fun D : Derivation ℂ P P => D p) hD
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at h
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Derivation.coeFn_coe,
    LinearMap.zero_apply, h]

/-- The bracket of two modes is `[a_m, a_n] = m δ_{m+n,0}`. -/
theorem lie_polynomialMode (m n : ℤ) :
    ⁅polynomialMode m, polynomialMode n⁆ = if m + n = 0 then (m : ℂ) • 1 else 0 := by
  rcases lt_trichotomy m 0 with hm | rfl | hm <;> rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [if_neg (show ¬ m + n = 0 by omega)]
    simp only [polynomialMode, hm, hn, ↓reduceIte, lie_mulLeft_mulLeft]
  · simp only [polynomialMode, hm, lt_self_iff_false, ↓reduceIte, lie_mulLeft_pderiv, reduceCtorEq,
      add_zero, hm.ne]
  · simp only [polynomialMode, hm, not_lt.mpr hn.le, hn.ne', ↓reduceIte, lie_smul_end,
      lie_mulLeft_pderiv, Option.some.injEq]
    by_cases h : m + n = 0
    · have hc : (n : ℂ) = -(m : ℂ) := by exact_mod_cast (by omega : n = -m)
      simp only [(by omega : n.natAbs - 1 = m.natAbs - 1), h, ↓reduceIte, hc, neg_smul, smul_neg,
        neg_neg]
    · simp only [h, ↓reduceIte]
      rw [if_neg (show ¬ n.natAbs - 1 = m.natAbs - 1 by omega), smul_zero]
  · simp only [polynomialMode, hn, lt_self_iff_false, ↓reduceIte, lie_pderiv_mulLeft, reduceCtorEq,
      zero_add, hn.ne]
  · simp only [polynomialMode, lt_self_iff_false, ↓reduceIte, lie_pderiv_pderiv, add_zero,
      Int.cast_zero, zero_smul]
  · simp only [polynomialMode, lt_self_iff_false, not_lt.mpr hn.le, hn.ne', ↓reduceIte,
      lie_smul_end, lie_pderiv_pderiv, smul_zero, zero_add]
  · simp only [polynomialMode, not_lt.mpr hm.le, hm.ne', hn, ↓reduceIte, smul_lie_end,
      lie_pderiv_mulLeft, Option.some.injEq]
    by_cases h : m + n = 0
    · simp only [(by omega : m.natAbs - 1 = n.natAbs - 1), h, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      rw [if_neg (show ¬ m.natAbs - 1 = n.natAbs - 1 by omega), smul_zero]
  · simp only [polynomialMode, not_lt.mpr hm.le, hm.ne', lt_self_iff_false, ↓reduceIte,
      smul_lie_end, lie_pderiv_pderiv, smul_zero, add_zero]
  · rw [if_neg (show ¬ m + n = 0 by omega)]
    simp only [polynomialMode, not_lt.mpr hm.le, hm.ne', not_lt.mpr hn.le, hn.ne', ↓reduceIte,
      smul_lie_end, lie_smul_end, lie_pderiv_pderiv, smul_zero]

/-- The bracket of a mode with the multiplication by `x` is `[a_n, q] = δ_{n,0}`. -/
theorem lie_polynomialMode_mulLeft (n : ℤ) :
    ⁅polynomialMode n, LinearMap.mulLeft ℂ (X none : MvPolynomial (Option ℕ) ℂ)⁆ =
      if n = 0 then 1 else 0 := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · simp only [polynomialMode, hn, hn.ne, ↓reduceIte, lie_mulLeft_mulLeft]
  · simp only [polynomialMode, lt_self_iff_false, ↓reduceIte, lie_pderiv_mulLeft]
  · simp only [polynomialMode, not_lt.mpr hn.le, hn.ne', ↓reduceIte, smul_lie_end,
      lie_pderiv_mulLeft, reduceCtorEq, smul_zero]

/-- A polynomial is killed by all modes `a_n` with `n` large. -/
theorem eventually_polynomialMode_eq_zero (p : MvPolynomial (Option ℕ) ℂ) :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n → polynomialMode n p = 0 := by
  obtain ⟨N, hN⟩ := (p.vars.preimage some (Option.some_injective ℕ).injOn).bddAbove
  refine ⟨N + 2, fun n hn => ?_⟩
  have h1 : ¬ n < 0 := by omega
  have h2 : n ≠ 0 := by omega
  simp only [polynomialMode, h1, h2, ↓reduceIte, LinearMap.smul_apply, Derivation.coeFn_coe]
  rw [pderiv_eq_zero_of_notMem_vars, smul_zero]
  intro hv
  have := hN (Finset.mem_coe.mpr (Finset.mem_preimage.mpr hv))
  omega

end ComplementaryLemmas
