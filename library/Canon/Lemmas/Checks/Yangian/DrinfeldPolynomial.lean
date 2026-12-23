/-
Drinfeld polynomials as quotients of Laurent series.
-/
import Canon.QuantumGroup.Yangian
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.LinearCombination

/-!
# The equation between a highest weight and its Drinfeld polynomial

A Drinfeld polynomial `P` of the numbers `c_r` is given in the sources by the equation
`1 + ħ ∑_r c_r u^{-r-1} = P(u + d ħ) / P(u)`, and in the library by one without denominators.

## Main results

* `Checks.Yangian.isDrinfeldPolynomial_iff`: the equation of the sources, between Laurent series in
  `u⁻¹`, is that of the library.
* `Checks.Yangian.apply_zero_of_isDrinfeldPolynomial`: it gives `c_0 = d deg P`.
-/

noncomputable section

namespace Checks.Yangian

open Polynomial QuantumGroup QuantumGroup.Yangian

/-- The variable `u` in the Laurent series in `u⁻¹`. -/
def u : LaurentSeries ℂ :=
  HahnSeries.single (-1) 1

/-- The inverse of `u` is the Laurent series with coefficient one in degree one and no other terms.
-/
theorem inv_u : u⁻¹ = HahnSeries.single 1 1 := by
  rw [u, HahnSeries.inv_single, neg_neg, inv_one]

/-- The value of a polynomial at `u⁻¹` is the polynomial, read as a Laurent series. -/
theorem aeval_inv_u (f : ℂ[X]) : aeval u⁻¹ f = ((f : PowerSeries ℂ) : LaurentSeries ℂ) := by
  have : (aeval (R := ℂ) u⁻¹ : ℂ[X] →+* LaurentSeries ℂ) =
      (HahnSeries.ofPowerSeries ℤ ℂ).comp coeToPowerSeries.ringHom := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_coe, aeval_C, RingHom.comp_apply, coeToPowerSeries.ringHom_apply,
        Polynomial.coe_C]
      exact (LaurentSeries.algebraMap_apply ℂ a).trans (PowerSeries.coe_C a).symm
    · simp [inv_u]
  exact DFunLike.congr_fun this f

/-- **The Drinfeld polynomial as a quotient.**  The equation
`1 + ħ ∑_r c_r u^{-r-1} = P(u + d ħ) / P(u)` between Laurent series in `u⁻¹`. -/
theorem isDrinfeldPolynomial_iff (ħ d : ℂ) (c : ℕ → ℂ) (P : ℂ[X]) :
    IsDrinfeldPolynomial ħ d c P ↔ P.Monic ∧
      ((PowerSeries.mk fun n => n.casesOn 1 fun r => ħ * c r : PowerSeries ℂ) : LaurentSeries ℂ) =
        aeval (u + algebraMap ℂ _ (d * ħ)) P / aeval u P := by
  have hu : u ≠ 0 := by simp [u]
  let : Invertible u := invertibleOfNonzero hu
  have key (f : ℂ[X]) : aeval u f = ((f.reverse : PowerSeries ℂ) : LaurentSeries ℂ) *
      u ^ f.natDegree := by
    rw [← aeval_inv_u, ← invOf_eq_inv]
    exact (eval₂_reverse_mul_pow (algebraMap ℂ (LaurentSeries ℂ)) u f).symm
  refine and_congr_right fun hP => ?_
  have h0 : aeval u P ≠ 0 := by
    rw [key]
    refine mul_ne_zero (fun h => ?_) (pow_ne_zero _ hu)
    have h1 : (P.reverse : PowerSeries ℂ) = 0 :=
      HahnSeries.ofPowerSeries_injective (h.trans (map_zero _).symm)
    exact hP.ne_zero (reverse_eq_zero.1 (Polynomial.coe_injective ℂ (by simpa using h1)))
  have h2 : aeval (u + algebraMap ℂ _ (d * ħ)) P = aeval u (P.comp (X + C (d * ħ))) := by
    rw [aeval_comp]
    simp
  have h3 : (P.comp (X + C (d * ħ))).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have h4 : (fun n => if n = 0 then 1 else ħ * c (n - 1)) =
      fun n : ℕ => (n.casesOn 1 fun r => ħ * c r : ℂ) := by
    ext (- | n) <;> simp
  rw [eq_div_iff h0, h2, key, key, h3, ← mul_assoc, mul_left_inj' (pow_ne_zero _ hu), h4,
    ← map_mul]
  exact HahnSeries.ofPowerSeries_injective.eq_iff.symm

/-- The second coefficient of a translate of a monic polynomial. -/
theorem nextCoeff_comp_X_add_C {P : ℂ[X]} (hP : P.Monic) (a : ℂ) :
    (P.comp (X + C a)).nextCoeff = P.nextCoeff + P.natDegree * a := by
  have hd : (P.comp (X + C a)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  rcases hn : P.natDegree with - | m
  · simp [nextCoeff, hd, hn]
  · rw [nextCoeff_of_natDegree_pos (by omega), nextCoeff_of_natDegree_pos (by omega), hd, hn,
      ← taylor_apply, Nat.add_sub_cancel, taylor_coeff, eval_eq_sum_range' (n := 2)]
    · have h1 : P.coeff (m + 1) = 1 := hn ▸ hP.coeff_natDegree
      simp [Finset.sum_range_succ, hasseDeriv_coeff, add_comm 1 m, h1]
    · exact (natDegree_hasseDeriv_le P m).trans_lt (by omega)

/-- The first coefficient is `d` times the degree, so that `λ(α_i^∨) = deg P_i`. -/
theorem apply_zero_of_isDrinfeldPolynomial {ħ d : ℂ} {c : ℕ → ℂ} {P : ℂ[X]}
    (h : IsDrinfeldPolynomial ħ d c P) (hħ : ħ ≠ 0) : c 0 = d * P.natDegree := by
  obtain ⟨hP, h⟩ := h
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Polynomial.coeff_coe,
    coeff_one_reverse, nextCoeff_comp_X_add_C hP] at h1
  have h2 : ħ * c 0 = ħ * (d * P.natDegree) := by
    simp [coeff_one_reverse, hP.leadingCoeff] at h1
    linear_combination h1
  exact mul_left_cancel₀ hħ h2

end Checks.Yangian
