import Canon.Lemmas.ColoredJones.Tail.TailBracket

/-!
# The power series of a Laurent polynomial

A nonzero Laurent polynomial in `A` becomes a power series in `A⁻¹` with positive constant term on
multiplication by exactly one `± A ^ s`.  That series is its normalisation.

## Main results

* `LinkPoly.topNormalised_eq_iff`: the normalisation is the only such series.
-/

open PowerSeries LaurentPolynomial

namespace LinkPoly

/-- **The normalisation of a nonzero Laurent polynomial `f` is the only power series `t` in `A⁻¹`
with positive constant term such that `f = ± A ^ M t(A⁻¹)`.** -/
theorem topNormalised_eq_iff {f : ℤ[T;T⁻¹]} (hf : f ≠ 0) {t : PowerSeries ℤ} :
    topNormalised f = t ↔ 0 < constantCoeff t ∧ ∃ (ε : ℤˣ) (M : ℤ), ∀ i : ℤ,
      f.coeff (M - i) = ε * if i < 0 then 0 else PowerSeries.coeff i.natAbs t := by
  constructor
  · rintro rfl
    have hne : f.coeff.support.Nonempty := Finsupp.support_nonempty_iff.2 (by simpa using hf)
    set M := f.coeff.support.max' hne
    have hM : f.coeff M ≠ 0 := Finsupp.mem_support_iff.1 (Finset.max'_mem _ _)
    have hz : ∀ i, M < i → f.coeff i = 0 := fun i hi => by
      by_contra h
      exact absurd (Finset.le_max' _ i (Finsupp.mem_support_iff.2 h)) (not_le.2 hi)
    have hs : (f.coeff M).sign * (f.coeff M).sign = 1 := by
      rcases lt_or_gt_of_ne hM with h | h
      · simp [Int.sign_eq_neg_one_of_neg h]
      · simp [Int.sign_eq_one_of_pos h]
    refine ⟨?_, ⟨(f.coeff M).sign, (f.coeff M).sign, hs, hs⟩, M, fun i => ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply, topNormalised, coeff_mk, topExponent_eq hM hz,
        Nat.cast_zero, sub_zero, Int.sign_mul_self_eq_abs]
      exact abs_pos.2 hM
    · split_ifs with hi
      · rw [hz _ (by omega), mul_zero]
      · rw [topNormalised, coeff_mk, topExponent_eq hM hz, ← mul_assoc, hs, one_mul,
          Int.natCast_natAbs, abs_of_nonneg (not_lt.1 hi)]
  · rintro ⟨ht, ε, M, h⟩
    have h0 : f.coeff M = ε * constantCoeff t := by simpa using h 0
    have htop : topExponent f = M := topExponent_eq (h0 ▸ mul_ne_zero ε.ne_zero ht.ne')
      fun i hi => by
        have := h (M - i)
        rwa [sub_sub_cancel, if_pos (by omega), mul_zero] at this
    ext j
    rw [topNormalised, coeff_mk, htop, h0, h j, if_neg (by omega), Int.natAbs_natCast, Int.sign_mul,
      Int.sign_eq_one_of_pos ht, mul_one]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp

end LinkPoly
