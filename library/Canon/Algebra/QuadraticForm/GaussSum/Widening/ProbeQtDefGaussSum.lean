import Canon.Algebra.QuadraticForm.GaussSum.Sanity

/-- The declaration at the excluded instance: the row `GaussSumSanity.ell_gaussSum` of the file of
checks, which states: `lemma ell_gaussSum : (ellMetric.toPreMetricGroup : PreMetricGroup.{0}
ℤˣ).gaussSum 1 = -2`. -/
example := @GaussSumSanity.ell_gaussSum

/-- The source's field hypothesis fails for `ℤ`: `ℤ` is not a field, since `2` has no inverse. -/
example : ¬ IsField ℤ := by
  intro h
  obtain ⟨b, hb⟩ := h.mul_inv_cancel (two_ne_zero : (2:ℤ) ≠ 0)
  omega
