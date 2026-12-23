/-
Rational functions expanded in powers of `q⁻¹`.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.SignedClass

/-!
# Expansion in `q⁻¹`

A rational function of `q` has an expansion as a Laurent series in `q⁻¹`.  It sends the loop
value `q + q⁻¹` to the loop value, and so the coefficients of the Jones–Wenzl element to those of
its expansion in `q`.

## Main definitions and results

* `BarNatan.inverseExpand`: the expansion.
* `BarNatan.inverseExpand_repr_jonesWenzl`: the coefficients of the Jones–Wenzl element.
* `BarNatan.coeff_inverseExpand_sum`: the expansion of a Laurent polynomial.
-/

open HahnSeries
open scoped LaurentSeries RatFunc

namespace BarNatan

open TemperleyLiebB (Diagram TL)

/-- The coefficients of a polynomial evaluated at the inverse of the variable. -/
theorem coeff_eval₂_single_neg_one (p : Polynomial ℚ) (i : ℕ) :
    (p.eval₂ HahnSeries.C (single (-1 : ℤ) (1 : ℚ))).coeff (-(i : ℤ)) = p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, coeff_add, Polynomial.coeff_add, hp, hq]
  | monomial j a =>
    rw [Polynomial.eval₂_monomial, HahnSeries.C_apply, single_pow, single_mul_single,
      Polynomial.coeff_monomial]
    by_cases h : j = i
    · subst h
      simp
    · rw [if_neg h, coeff_single_of_ne]
      simp only [nsmul_eq_mul, mul_neg, mul_one, zero_add]
      omega

/-- The **expansion in `q⁻¹`** of a rational function of `q`. -/
noncomputable def inverseExpand : RatFunc ℚ →+* ℚ⸨X⸩ :=
  RatFunc.liftRingHom (Polynomial.eval₂RingHom HahnSeries.C (single (-1 : ℤ) (1 : ℚ))) fun p hp =>
    mem_nonZeroDivisors_of_ne_zero fun h => nonZeroDivisors.ne_zero hp <| Polynomial.ext fun i => by
      rw [Polynomial.coe_eval₂RingHom] at h
      rw [← coeff_eval₂_single_neg_one, h, coeff_zero, Polynomial.coeff_zero]

/-- The variable expands to the inverse of the variable. -/
theorem inverseExpand_X : inverseExpand RatFunc.X = single (-1 : ℤ) (1 : ℚ) := by
  rw [← RatFunc.algebraMap_X, ← div_one (algebraMap _ (RatFunc ℚ) Polynomial.X),
    ← map_one (algebraMap (Polynomial ℚ) (RatFunc ℚ))]
  refine (RatFunc.liftRingHom_apply_div _ _ _ _).trans ?_
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Polynomial.eval₂_one, div_one]

/-- A power of the variable expands to the opposite power. -/
theorem inverseExpand_X_zpow (j : ℤ) :
    inverseExpand (RatFunc.X ^ j) = single (-j) (1 : ℚ) := by
  have h : (single (-1 : ℤ) (1 : ℚ) : ℚ⸨X⸩) = single (1 : ℤ) 1 ^ (-1 : ℤ) :=
    RatFunc.single_zpow (-1)
  rw [map_zpow₀, inverseExpand_X, h, ← zpow_mul, neg_one_mul, ← RatFunc.single_zpow]

/-- The loop value expands to the loop value. -/
theorem inverseExpand_loopValue : inverseExpand (RatFunc.X + RatFunc.X⁻¹) = loopSeries := by
  rw [map_add, map_inv₀, inverseExpand_X, HahnSeries.inv_single, inv_one, neg_neg, loopSeries,
    add_comm]

/-- The coefficients of the Jones–Wenzl element are symmetric in `q` and `q⁻¹`. -/
theorem inverseExpand_repr_jonesWenzl (n : ℕ) (E : Diagram n n) :
    inverseExpand ((TL.basis (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n).repr
        (TemperleyLiebB.jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n) E) =
      (TL.basis ℚ⸨X⸩ loopSeries n).repr
        (laurentExpand (TemperleyLiebB.jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n)) E := by
  have hΔ : ∀ j : ℕ, j < n →
      IsUnit ((Polynomial.Chebyshev.S (RatFunc ℚ) j).eval (RatFunc.X + RatFunc.X⁻¹)) :=
    fun j _ => isUnit_eval_S_loopValue j
  rw [laurentExpand_eq_mapCoeff,
    ← (TemperleyLiebB.isJonesWenzlIdempotent_jonesWenzl hΔ).mapCoeff_eq inverseExpand
      inverseExpand_loopValue (x := TL.mapCoeff (algebraMap (RatFunc ℚ) ℚ⸨X⸩)
        (RatFunc.X + RatFunc.X⁻¹) n algebraMap_loopValue
        (TemperleyLiebB.jonesWenzl (RatFunc ℚ) (RatFunc.X + RatFunc.X⁻¹) n))]
  · rfl
  · rw [TL.eps_mapCoeff, TemperleyLiebB.eps_jonesWenzl, map_one]
  · intro i hi
    rw [← TL.mapCoeff_gen _ _ algebraMap_loopValue i hi, ← map_mul,
      TemperleyLiebB.gen_mul_jonesWenzl hΔ i hi, map_zero]

/-- The expansion of a Laurent polynomial has its coefficients, in the opposite degrees. -/
theorem coeff_inverseExpand_sum (p : ℤ →₀ ℤ) (j : ℤ) :
    (inverseExpand (p.sum fun i a => (a : RatFunc ℚ) * RatFunc.X ^ i)).coeff (-j) = (p j : ℚ) := by
  classical
  rw [Finsupp.sum, map_sum, coeff_sum, Finset.sum_eq_single j]
  · rw [map_mul, map_intCast, inverseExpand_X_zpow, ← zsmul_eq_mul, coeff_smul,
      coeff_single_same, zsmul_one]
  · intro i _ hi
    rw [map_mul, map_intCast, inverseExpand_X_zpow, ← zsmul_eq_mul, coeff_smul,
      coeff_single_of_ne (fun h => hi (neg_injective h).symm), smul_zero]
  · intro h
    rw [Finsupp.notMem_support_iff.1 h, Int.cast_zero, zero_mul, map_zero, coeff_zero]

end BarNatan
