/-
The expansions of a rational function at zero and at infinity.
-/
import Mathlib.RingTheory.LaurentSeries

/-!
# Expansions of rational functions

A rational function of `u` has a Laurent expansion at `u = 0`, the coercion of Mathlib, and one at
`u = ∞`, a Laurent series in `w = 1 / u`.

## Main definitions

* `Checks.RationalFunction.atInfinity`: the expansion at infinity, the homomorphism with the values
  `atInfinity_X` at the variable and `atInfinity_C` at the constants.

## Main results

* `Checks.RationalFunction.coe_eq_div_iff`: a power series is the expansion at zero of a quotient of
  polynomials exactly when its product with the denominator is the numerator.
* `Checks.RationalFunction.coe_eq_atInfinity_div_iff`: the same at infinity, with the reversed
  polynomials, when the two polynomials have the same degree.
-/

open Polynomial

open scoped LaurentSeries

namespace Checks.RationalFunction

variable {K : Type*} [Field K]

/-- A polynomial as a Laurent series is its value at the variable. -/
theorem coe_eq_eval₂ (P : K[X]) : ((P : PowerSeries K) : K⸨X⸩) =
    eval₂ HahnSeries.C (HahnSeries.single (1 : ℤ) 1) P := by
  have h : (HahnSeries.ofPowerSeries ℤ K).comp (coeToPowerSeries.ringHom (R := K)) =
      eval₂RingHom HahnSeries.C (HahnSeries.single 1 1) :=
    Polynomial.ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun f : K[X] →+* K⸨X⸩ => f P) h

/-- A polynomial in the inverse of the variable is the reversed polynomial over a power of the
variable. -/
theorem eval₂_inv (P : K[X]) : eval₂ HahnSeries.C (HahnSeries.single (-1 : ℤ) 1) P =
    ((P.reverse : PowerSeries K) : K⸨X⸩) * HahnSeries.single (-1) 1 ^ P.natDegree := by
  let : Invertible (HahnSeries.single (-1 : ℤ) (1 : K)) :=
    ⟨HahnSeries.single 1 1, by simp, by simp⟩
  rw [coe_eq_eval₂]
  exact (eval₂_reverse_mul_pow _ _ P).symm

/-- A polynomial is zero when its Laurent series is. -/
theorem coe_eq_zero_iff {P : K[X]} : ((P : PowerSeries K) : K⸨X⸩) = 0 ↔ P = 0 := by
  rw [map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective, Polynomial.coe_eq_zero_iff]

variable (K) in
/-- The expansion at infinity: the homomorphism to the Laurent series in `w` with `u ↦ 1 / w`. -/
noncomputable def atInfinity : RatFunc K →+* K⸨X⸩ :=
  RatFunc.liftRingHom (eval₂RingHom HahnSeries.C (HahnSeries.single (-1) 1))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ <|
      (injective_iff_map_eq_zero _).2 fun P hP => by
        rw [coe_eval₂RingHom, eval₂_inv, mul_eq_zero, coe_eq_zero_iff, reverse_eq_zero] at hP
        exact hP.resolve_right (pow_ne_zero _ (HahnSeries.single_ne_zero one_ne_zero)))

/-- The expansion at infinity of the variable. -/
@[simp]
theorem atInfinity_X : atInfinity K RatFunc.X = HahnSeries.single (-1) 1 := by
  simp [atInfinity, ← RatFunc.algebraMap_X]

/-- The expansion at infinity of a constant. -/
@[simp]
theorem atInfinity_C (a : K) : atInfinity K (RatFunc.C a) = HahnSeries.C a := by
  simp [atInfinity, ← RatFunc.algebraMap_C]

/-- A power series is the expansion at zero of a quotient of polynomials exactly when its product
with the denominator is the numerator. -/
theorem coe_eq_div_iff {P Q : K[X]} (hQ : Q ≠ 0) {f : PowerSeries K} :
    (f : K⸨X⸩) = ((algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q : RatFunc K) :
      K⸨X⸩) ↔ f * (Q : PowerSeries K) = P := by
  have hQ' : ((Q : PowerSeries K) : K⸨X⸩) ≠ 0 := coe_eq_zero_iff.not.2 hQ
  rw [map_div₀]
  change _ = ((P : RatFunc K) : K⸨X⸩) / ((Q : RatFunc K) : K⸨X⸩) ↔ _
  rw [← RatFunc.coe_coe, ← RatFunc.coe_coe, eq_div_iff hQ', ← map_mul,
    HahnSeries.ofPowerSeries_injective.eq_iff]

/-- A power series is the expansion at infinity of a quotient of polynomials of the same degree
exactly when its product with the reversed denominator is the reversed numerator. -/
theorem coe_eq_atInfinity_div_iff {P Q : K[X]} (hQ : Q ≠ 0) (h : P.natDegree = Q.natDegree)
    {f : PowerSeries K} :
    (f : K⸨X⸩) = atInfinity K (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q) ↔
      f * (Q.reverse : PowerSeries K) = P.reverse := by
  have hQ' : ((Q.reverse : PowerSeries K) : K⸨X⸩) ≠ 0 :=
    coe_eq_zero_iff.not.2 (reverse_eq_zero.not.2 hQ)
  rw [atInfinity, RatFunc.liftRingHom_apply_div, coe_eval₂RingHom, eval₂_inv, eval₂_inv, h,
    mul_div_mul_right _ _ (pow_ne_zero _ (HahnSeries.single_ne_zero one_ne_zero)),
    eq_div_iff hQ', ← map_mul, HahnSeries.ofPowerSeries_injective.eq_iff]

end Checks.RationalFunction
