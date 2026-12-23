import Canon.Lemmas.ComparisonTheorems.QCharacter.Expansion

/-!
# The expansion at zero of a quotient of linear factors

## Main statements

* `ComparisonTheorems.QCharacter.coeff_neg_linear_div_linear`
* `ComparisonTheorems.QCharacter.mk_coeff_linear_div_linear`
* `ComparisonTheorems.QCharacter.coeff_of_mul_linear`
-/

open scoped LaurentSeries

namespace ComparisonTheorems.QCharacter

variable {K : Type*} [Field K]

/-- The rational function `r (1 - b z) / (1 - c z)` times the polynomial `1 - c z` is the polynomial
`r (1 - b z)`. -/
theorem linear_div_linear_mul (r b c : K) :
    (RatFunc.C r * (1 - RatFunc.C b * RatFunc.X) / (1 - RatFunc.C c * RatFunc.X) : RatFunc K) *
        ((1 - Polynomial.C c * Polynomial.X : Polynomial K) : RatFunc K) =
      ((Polynomial.C r * (1 - Polynomial.C b * Polynomial.X) : Polynomial K) : RatFunc K) := by
  have hcoe : ∀ d : K, ((1 - Polynomial.C d * Polynomial.X : Polynomial K) : RatFunc K) =
      1 - RatFunc.C d * RatFunc.X := fun d => by
    rw [RatFunc.coePolynomial_eq_algebraMap, map_sub, map_one, map_mul, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X]
  have hne : (1 - RatFunc.C c * RatFunc.X : RatFunc K) ≠ 0 := by
    rw [← hcoe, RatFunc.coePolynomial_eq_algebraMap]
    exact RatFunc.algebraMap_ne_zero fun h => by simpa using congrArg (Polynomial.coeff · 0) h
  rw [hcoe, div_mul_cancel₀ _ hne, RatFunc.coePolynomial_eq_algebraMap, map_mul,
    RatFunc.algebraMap_C, ← RatFunc.coePolynomial_eq_algebraMap, hcoe]

/-- The Laurent series at zero of `r (1 - b z) / (1 - c z)` has no negative powers of `z`. -/
theorem coeff_neg_linear_div_linear (r b c : K) {n : ℤ} (hn : n < 0) :
    ((RatFunc.C r * (1 - RatFunc.C b * RatFunc.X) / (1 - RatFunc.C c * RatFunc.X) : RatFunc K) :
      K⸨X⸩).coeff n = 0 := by
  rw [coe_eq_mul_inv (by simp) (linear_div_linear_mul r b c), PowerSeries.coeff_coe, if_pos hn]

/-- The power series at zero of `r (1 - b z) / (1 - c z)`, times `1 - c z`, is `r (1 - b z)`. -/
theorem mk_coeff_linear_div_linear (r b c : K) :
    PowerSeries.mk (fun n : ℕ => ((RatFunc.C r * (1 - RatFunc.C b * RatFunc.X) /
        (1 - RatFunc.C c * RatFunc.X) : RatFunc K) : K⸨X⸩).coeff n) *
      (1 - PowerSeries.C c * PowerSeries.X) =
        PowerSeries.C r * (1 - PowerSeries.C b * PowerSeries.X) := by
  have hps : ∀ d : K, ((1 - Polynomial.C d * Polynomial.X : Polynomial K) : PowerSeries K) =
      1 - PowerSeries.C d * PowerSeries.X := fun d => by
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X]
  have h := mk_coeff_mul (by simp) (linear_div_linear_mul r b c)
  rwa [hps, Polynomial.coe_mul, Polynomial.coe_C, hps] at h

/-- The expansion of `r (1 - b z) / (1 - c z)` begins with `r + r (c - b) z`. -/
theorem coeff_of_mul_linear {S : PowerSeries K} {r b c : K}
    (h : S * (1 - PowerSeries.C c * PowerSeries.X) =
      PowerSeries.C r * (1 - PowerSeries.C b * PowerSeries.X)) :
    PowerSeries.coeff 0 S = r ∧ PowerSeries.coeff 1 S = r * (c - b) := by
  have hl : S * (1 - PowerSeries.C c * PowerSeries.X) =
      S - PowerSeries.C c * (S * PowerSeries.X) := by ring
  have hr : PowerSeries.C r * (1 - PowerSeries.C b * PowerSeries.X) =
      PowerSeries.C r - PowerSeries.C (r * b) * PowerSeries.X := by rw [map_mul]; ring
  rw [hl, hr] at h
  have h0 : PowerSeries.coeff 0 S = r := by simpa using congrArg (PowerSeries.coeff 0) h
  have h1 : PowerSeries.coeff 1 S - c * PowerSeries.coeff 0 S = -(r * b) := by
    simpa [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C] using congrArg (PowerSeries.coeff 1) h
  exact ⟨h0, by rw [h0] at h1; linear_combination h1⟩

end ComparisonTheorems.QCharacter
