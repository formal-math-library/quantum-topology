/-
The denominator of a surgery coefficient and the product with the binomial.
-/
import Canon.GukovManolescu.Zhat

/-!
# The denominator in the series of a surgery

The product `(x^{1/(2r)} - x^{-1/(2r)}) F` is meant for `r ≥ 1`.  For `r = 0` both exponents are
read as zero and the product is zero for every series `F` in `x^{1/2}`; for `r ≥ 3` it is zero only
for `F = 0`.

## Main results

* `Checks.surgerySeries_zero`: the product for `r = 0`.
* `Checks.surgerySeries_eq_zero_iff`: the product is zero only for the series zero if `r ≥ 3`.
-/

namespace Checks

open GukovManolescu

/-- For `r = 0` every coefficient of the product is zero. -/
theorem surgerySeries_zero (φ : ℤ → HahnSeries ℚ ℚ) : surgerySeries 0 φ = 0 :=
  funext fun u => by simp [surgerySeries]

/-- For `r ≥ 3` the product is zero only for the series zero: the translates of the powers `x^{k/2}`
by `1/(2r)` and `-1/(2r)` are then different powers of `x`. -/
theorem surgerySeries_eq_zero_iff {r : ℕ} (hr : 3 ≤ r) (φ : ℤ → HahnSeries ℚ ℚ) :
    surgerySeries r φ = 0 ↔ φ = 0 := by
  refine ⟨fun h => funext fun k => ?_, ?_⟩
  · have hr0 : (r : ℚ) ≠ 0 := by positivity
    have h1 := congrFun h (k / 2 + 1 / (2 * r))
    have e1 : (k / 2 + 1 / (2 * r) - 1 / (2 * r) : ℚ) = k / 2 := by ring
    have hk : coeffAtExponent φ (k / 2 : ℚ) = φ k := by
      have : (2 * (k / 2) : ℚ) = k := by ring
      simp [coeffAtExponent, this]
    have hn : coeffAtExponent φ (k / 2 + 1 / (2 * r) + 1 / (2 * r) : ℚ) = 0 := by
      refine if_neg fun hd => ?_
      obtain ⟨n, hn⟩ : ∃ n : ℤ, (2 * (k / 2 + 1 / (2 * r) + 1 / (2 * r)) : ℚ) = n :=
        ⟨_, ((Rat.den_eq_one_iff _).1 hd).symm⟩
      have h2 : ((n - k) * r : ℚ) = 2 := by
        rw [← hn]
        field_simp
        ring
      have h3 : (n - k) * (r : ℤ) = 2 := by exact_mod_cast h2
      have h4 := Int.le_of_dvd two_pos (Dvd.intro_left _ h3)
      omega
    rwa [surgerySeries, e1, hk, hn, sub_zero] at h1
  · rintro rfl
    funext u
    simp [surgerySeries, coeffAtExponent]

end Checks
