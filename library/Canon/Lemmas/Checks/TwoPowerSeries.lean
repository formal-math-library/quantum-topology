/-
Integral series in rational powers of `q` as multiples of power series.
-/
import Canon.Lemmas.GukovManolescu.TwoPowerIntegral
import Mathlib.RingTheory.LaurentSeries

/-!
# The series of `2^{-c} q^Δ ℤ((q))` as power series

A series `f(q)` lies in `2^{-c} q^Δ ℤ((q))` exactly when it is `2^{-c} q^{Δ + n}` times a power
series with integer coefficients, for some integer `n`.

## Main results

* `Checks.TwoPowerSeries.isTwoPowerIntegral_iff_exists_powerSeries`
-/

open HahnSeries

namespace Checks.TwoPowerSeries

open GukovManolescu

/-- A series lies in `2^{-c} q^Δ ℤ((q))` exactly when it lies in `2^{-c} q^{Δ + n} ℤ[[q]]` for some
integer `n`. -/
theorem isTwoPowerIntegral_iff_exists_powerSeries {c : ℕ} {Δ : ℚ} {f : HahnSeries ℚ ℚ} :
    IsTwoPowerIntegral c Δ f ↔ ∃ (n : ℤ) (p : PowerSeries ℤ),
      f = single (Δ + n) ((2 : ℚ) ^ c)⁻¹ * ofPowerSeries ℚ ℚ (p.map (Int.castRingHom ℚ)) := by
  have hzero : ∀ (p : PowerSeries ℚ) (e : ℚ), (∀ k : ℕ, (k : ℚ) ≠ e) →
      (ofPowerSeries ℚ ℚ p).coeff e = 0 := fun p e he => by
    rw [ofPowerSeries_apply]
    exact embDomain_of_notMem_range fun ⟨k, hk⟩ => he k hk
  constructor
  · rintro ⟨g, hg, he⟩
    refine ⟨g.order, g.powerSeriesPart, HahnSeries.ext (funext fun e => ?_)⟩
    rw [coeff_single_mul]
    by_cases hk : ∃ k : ℕ, (k : ℚ) = e - (Δ + g.order)
    · obtain ⟨k, hk⟩ := hk
      rw [← hk, ofPowerSeries_apply_coeff, PowerSeries.coeff_map,
        LaurentSeries.powerSeriesPart_coeff,
        show e = Δ + ((g.order + k : ℤ) : ℚ) by push_cast; linarith, hg, div_eq_inv_mul]
      rfl
    · rw [hzero _ _ (by simpa using hk), mul_zero]
      by_contra hne
      obtain ⟨a, rfl⟩ := he e hne
      have ha : g.coeff a ≠ 0 := fun h => hne (by rw [hg, h]; simp)
      refine hk ⟨(a - g.order).toNat, ?_⟩
      have := Int.toNat_of_nonneg (sub_nonneg.2 (order_le_of_coeff_ne_zero ha))
      rw [← Int.cast_natCast, this]
      push_cast
      ring
  · rintro ⟨n, p, rfl⟩
    refine isTwoPowerIntegral_of_forall fun e he => ?_
    rw [coeff_single_mul] at he ⊢
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℚ) = e - (Δ + n) := by
      by_contra hk
      exact he (by rw [hzero _ _ (by simpa using hk), mul_zero])
    refine ⟨⟨n + k, by push_cast; linarith⟩, PowerSeries.coeff k p, ?_⟩
    rw [← hk, ofPowerSeries_apply_coeff, PowerSeries.coeff_map,
      mul_inv_cancel_left₀ (by positivity)]
    rfl

end Checks.TwoPowerSeries
