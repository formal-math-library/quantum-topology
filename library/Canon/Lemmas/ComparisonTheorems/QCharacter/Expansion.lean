import Mathlib.RingTheory.LaurentSeries

/-!
# Expansions of rational functions at zero

The Laurent series of a rational function without a pole at zero is a power series, found from any
fraction that represents the function.

## Main statements

* `ComparisonTheorems.QCharacter.mk_coeff_eq`
* `ComparisonTheorems.QCharacter.coe_eq_mul_inv`
* `ComparisonTheorems.QCharacter.mk_coeff_mul`
-/

open Polynomial
open scoped LaurentSeries

namespace ComparisonTheorems.QCharacter

variable {K : Type*} [Field K]

/-- The coefficients of a rational function whose Laurent series is the power series `S` are those
of `S`. -/
theorem mk_coeff_eq {r : RatFunc K} {S : PowerSeries K} (h : (r : K⸨X⸩) = (S : K⸨X⸩)) :
    PowerSeries.mk (fun n : ℕ => (r : K⸨X⸩).coeff n) = S := by
  ext n
  rw [PowerSeries.coeff_mk, h, LaurentSeries.coeff_coe_powerSeries]

/-- The Laurent series of a rational function `r` with `r Q = P` and `Q(0) ≠ 0` is the power series
`P Q⁻¹`. -/
theorem coe_eq_mul_inv {r : RatFunc K} {P Q : K[X]} (hQ : Q.coeff 0 ≠ 0)
    (h : r * (Q : RatFunc K) = (P : RatFunc K)) :
    (r : K⸨X⸩) = ((P * (Q : PowerSeries K)⁻¹ : PowerSeries K) : K⸨X⸩) := by
  have hQ0 : PowerSeries.constantCoeff (Q : PowerSeries K) ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  have hne : ((Q : PowerSeries K) : K⸨X⸩) ≠ 0 := fun h0 => hQ0 (by
    rw [HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm), map_zero])
  refine mul_right_cancel₀ hne ?_
  rw [← PowerSeries.coe_mul, mul_assoc, PowerSeries.inv_mul_cancel _ hQ0, mul_one, RatFunc.coe_coe,
    RatFunc.coe_coe, ← map_mul, h]

/-- **The expansion at zero of a fraction.** If `r Q = P` for polynomials `P` and `Q` with
`Q(0) ≠ 0`, then the power series of `r` at zero times `Q` is `P`. -/
theorem mk_coeff_mul {r : RatFunc K} {P Q : K[X]} (hQ : Q.coeff 0 ≠ 0)
    (h : r * (Q : RatFunc K) = (P : RatFunc K)) :
    PowerSeries.mk (fun n : ℕ => (r : K⸨X⸩).coeff n) * (Q : PowerSeries K) = P := by
  rw [mk_coeff_eq (coe_eq_mul_inv hQ h), mul_assoc, PowerSeries.inv_mul_cancel, mul_one]
  rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]

end ComparisonTheorems.QCharacter
