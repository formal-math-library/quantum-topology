/-
The bar involution of `ℚ(q)` and the rational functions regular at infinity.
-/
import Mathlib.FieldTheory.RatFunc.Degree
import Canon.Lemmas.Crystal.GlobalBasis
import Canon.Lemmas.Crystal.MonomialSpan

/-!
# The bar involution and regularity at infinity

A rational function in `q` is regular at `q = ∞` when its degree is at most `0`.  The bar
involution `q ↦ q⁻¹` of `ℚ(q)` sends such a function to a function regular at `q = 0`; this is
why the image of a lattice over `A₀` under a bar involution is a module over the ring of the
functions regular at infinity.
-/

open Polynomial

namespace Crystal

/-- The bar involution sends a polynomial `p` of degree at most `n` to `q⁻ⁿ` times the
polynomial with the coefficients of `p` in the reverse order. -/
theorem ratFuncBar_algebraMap_eq_reflect_div (p : ℚ[X]) {n : ℕ} (hn : p.natDegree ≤ n) :
    QuantumGroup.ratFuncBar (algebraMap ℚ[X] (RatFunc ℚ) p) =
      algebraMap ℚ[X] (RatFunc ℚ) (p.reflect n) / (RatFunc.X : RatFunc ℚ) ^ n := by
  let _ : Invertible ((RatFunc.X : RatFunc ℚ)⁻¹) :=
    invertibleOfNonzero (inv_ne_zero RatFunc.X_ne_zero)
  have h := eval₂_reflect_mul_pow (RatFunc.C : ℚ →+* RatFunc ℚ) ((RatFunc.X : RatFunc ℚ)⁻¹) n p hn
  rw [invOf_eq_inv, inv_inv, QuantumGroup.eval₂_ratFunc_X] at h
  rw [QuantumGroup.ratFuncBar_algebraMap, ← h, inv_pow, div_eq_mul_inv]

/-- The bar involution sends a rational function regular at infinity, that is one of degree at
most `0`, to a rational function regular at `0`. -/
theorem ratFuncBar_mem_regularAtZero_of_intDegree_nonpos {a : RatFunc ℚ} (ha : a.intDegree ≤ 0) :
    QuantumGroup.ratFuncBar a ∈ regularAtZero := by
  have hdeg : a.num.natDegree ≤ a.denom.natDegree := by
    have h := ha
    rw [RatFunc.intDegree] at h
    omega
  have hXn : (RatFunc.X : RatFunc ℚ) ^ a.denom.natDegree ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have hval : QuantumGroup.ratFuncBar a =
      algebraMap ℚ[X] (RatFunc ℚ) (a.num.reflect a.denom.natDegree) /
        algebraMap ℚ[X] (RatFunc ℚ) a.denom.reverse := by
    conv_lhs => rw [← RatFunc.num_div_denom a]
    rw [map_div₀, ratFuncBar_algebraMap_eq_reflect_div a.num hdeg,
      ratFuncBar_algebraMap_eq_reflect_div a.denom le_rfl, div_div_div_cancel_right₀ hXn]
    rfl
  rw [hval]
  refine div_mem_regularAtZero _ ?_
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
  exact leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero a)

/-- The bar involution exchanges the two rings: `a` is regular at infinity exactly when its image
is regular at `0`. -/
theorem mem_regularAtInfinity_iff_ratFuncBar_mem {a : RatFunc ℚ} :
    a ∈ regularAtInfinity ↔ QuantumGroup.ratFuncBar a ∈ regularAtZero := by
  refine ⟨ratFuncBar_mem_regularAtZero_of_intDegree_nonpos, fun h => ?_⟩
  by_contra hdeg
  have hpos : 0 < a.intDegree := not_le.mp hdeg
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [RatFunc.intDegree_zero] at hpos
    exact lt_irrefl 0 hpos
  have hXa : (RatFunc.X * a⁻¹).intDegree ≤ 0 := by
    rw [RatFunc.intDegree_mul RatFunc.X_ne_zero (inv_ne_zero ha0), RatFunc.intDegree_X,
      RatFunc.intDegree_inv]
    omega
  have h1 := mul_mem (ratFuncBar_mem_regularAtZero_of_intDegree_nonpos hXa) h
  rw [← map_mul, inv_mul_cancel_right₀ ha0, QuantumGroup.ratFuncBar_X] at h1
  exact inv_X_not_mem_regularAtZero h1

end Crystal
