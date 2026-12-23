/-
Tests for the modified dimension `d(α)`.
-/
import Canon.CGP.ModifiedDim
import Canon.CGP.Scalars.Sanity
import Canon.Lemmas.CGP.ModifiedDim

namespace CGP

open Complex

/-- The product formula with the denominators in increasing order:
`d(α) = (-1) ^ (r - 1) ∏_{k = 1}^{r - 1} {k} / ∏_{k = 1}^{r - 1} {α + k}`. -/
theorem modifiedDim_eq_prod_range_div (r : ℕ) (α : ℂ) :
    modifiedDim r α = (-1) ^ (r - 1) * ((∏ k ∈ Finset.range (r - 1), qBrace r (k + 1 : ℕ)) /
      ∏ k ∈ Finset.range (r - 1), qBrace r (α + (k + 1 : ℕ))) :=
  ModifiedDim.eq_prod_range_div r α

/-- The formula of Costantino, Geer and Patureau-Mirand: `d(α)` is `(-1) ^ (r - 1)` times the
inverse of `[α + r - 1; α] = ∏_{j = 1}^{r - 1} {α + r - j} / {j}`. -/
theorem modifiedDim_eq_inv_prod (r : ℕ) (α : ℂ) :
    modifiedDim r α =
      (-1) ^ (r - 1) * (∏ j ∈ Finset.Icc 1 (r - 1), qBrace r (α + r - j) / qBrace r j)⁻¹ := by
  unfold modifiedDim
  rw [← Finset.prod_inv_distrib]
  simp only [inv_div]

/-- For `r = 2`: `d(α) = -{1} / {α + 1}`. -/
theorem modifiedDim_two (α : ℂ) : modifiedDim 2 α = -(qBrace 2 1 / qBrace 2 (α + 1)) := by
  unfold modifiedDim
  norm_num
  congr 2
  ring

/-- For `r = 0`, outside the range of the sources, the product is empty and the value is `1`. -/
theorem modifiedDim_zero_left (α : ℂ) : modifiedDim 0 α = 1 := by
  simp [modifiedDim]

/-- For `r = 1`, outside the range of the sources, the product is empty and the value is `1`. -/
theorem modifiedDim_one_left (α : ℂ) : modifiedDim 1 α = 1 := by
  simp [modifiedDim]

/-- `d(α + r) = (-1) ^ (r - 1) d(α)`. -/
theorem modifiedDim_add_cast_self {r : ℕ} (hr : r ≠ 0) (α : ℂ) :
    modifiedDim r (α + r) = (-1) ^ (r - 1) * modifiedDim r α :=
  ModifiedDim.add_cast_self hr α

/-- `d(-α) = d(α)`. -/
theorem modifiedDim_neg (r : ℕ) (α : ℂ) : modifiedDim r (-α) = modifiedDim r α :=
  ModifiedDim.neg r α

/-- The value at `α = 0` is the sign `(-1) ^ (r - 1)`. -/
theorem modifiedDim_zero_right (r : ℕ) : modifiedDim r 0 = (-1) ^ (r - 1) :=
  ModifiedDim.zero r

/-- The values on `r ℤ`: `d(k r) = (-1) ^ ((k + 1) (r - 1))` for a natural number `k`. -/
theorem modifiedDim_natCast_mul_self {r : ℕ} (hr : r ≠ 0) (k : ℕ) :
    modifiedDim r (k * r) = (-1) ^ ((k + 1) * (r - 1)) :=
  ModifiedDim.natCast_mul_self hr k

/-- The values on `r ℤ`: `d(k r) = (-1) ^ ((|k| + 1) (r - 1))` for an integer `k`; in particular
`d` takes the values `1` and `-1` there. -/
theorem modifiedDim_intCast_mul_self {r : ℕ} (hr : r ≠ 0) (k : ℤ) :
    modifiedDim r (k * r) = (-1) ^ ((k.natAbs + 1) * (r - 1)) :=
  ModifiedDim.intCast_mul_self hr k

/-- At an integer that is not a multiple of `r`, outside the domain of the sources, a
denominator vanishes and the value is `0`. -/
theorem modifiedDim_intCast_of_not_dvd {r : ℕ} (hr : r ≠ 0) (n : ℤ) (h : ¬ (r : ℤ) ∣ n) :
    modifiedDim r n = 0 :=
  ModifiedDim.intCast_of_not_dvd hr n h

/-- The closed formula of the sources: `d(α) = (-1) ^ (r - 1) r {α} / {r α}` for `α` not an
integer. -/
theorem modifiedDim_eq_of_not_int {r : ℕ} (hr : r ≠ 0) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    modifiedDim r α = (-1) ^ (r - 1) * r * qBrace r α / qBrace r (r * α) :=
  ModifiedDim.eq_of_not_int hr hα

/-- The closed formula of the sources with sines:
`d(α) = (-1) ^ (r - 1) r sin (π α / r) / sin (π α)` for `α` not an integer. -/
theorem modifiedDim_eq_sin_div_sin {r : ℕ} (hr : r ≠ 0) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    modifiedDim r α =
      (-1) ^ (r - 1) * r * Complex.sin (Real.pi * α / r) / Complex.sin (Real.pi * α) := by
  rw [modifiedDim_eq_of_not_int hr hα, qBrace_eq_sin, qBrace_eq_sin]
  have hr' : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  rw [show (Real.pi : ℂ) * (r * α) / r = Real.pi * α by field_simp]
  have h2 : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [mul_left_comm, mul_div_mul_left _ _ h2]

/-- On the domain `(ℂ ∖ ℤ) ∪ r ℤ` of the sources the modified dimension does not vanish. -/
theorem modifiedDim_ne_zero {r : ℕ} (hr : r ≠ 0) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ k : ℤ, α = k * r) : modifiedDim r α ≠ 0 :=
  ModifiedDim.ne_zero hr hα

/-- An example: for `r = 2` the module `V_{1/2}` has modified dimension `-√2`. -/
theorem modifiedDim_two_one_half : modifiedDim 2 (1 / 2) = -(Real.sqrt 2 : ℂ) := by
  have hα : ∀ n : ℤ, (1 / 2 : ℂ) ≠ n := by
    intro n h
    have h2 : ((1 : ℤ) : ℂ) = ((2 * n : ℤ) : ℂ) := by
      push_cast
      rw [← h]
      norm_num
    have h3 : (1 : ℤ) = 2 * n := by exact_mod_cast h2
    omega
  rw [modifiedDim_eq_sin_div_sin two_ne_zero hα]
  have e1 : (Real.pi : ℂ) * (1 / 2) / (2 : ℕ) = ((Real.pi / 4 : ℝ) : ℂ) := by
    push_cast
    ring
  have e2 : (Real.pi : ℂ) * (1 / 2) = ((Real.pi / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e1, e2, ← Complex.ofReal_sin, ← Complex.ofReal_sin, Real.sin_pi_div_four,
    Real.sin_pi_div_two]
  push_cast
  ring

/-- The values on `r ℤ` are the limits of the closed formula of the sources: as `α` tends to
`k r` with `α ≠ k r`, the number `(-1) ^ (r - 1) r {α} / {r α}` tends to `d(k r)`. -/
theorem tendsto_modifiedDim_intCast_mul_self {r : ℕ} (hr : r ≠ 0) (k : ℤ) :
    Filter.Tendsto (fun α : ℂ => (-1) ^ (r - 1) * r * qBrace r α / qBrace r (r * α))
      (nhdsWithin (k * r : ℂ) {(k * r : ℂ)}ᶜ) (nhds (modifiedDim r (k * r))) := by
  have hq : Continuous (qBrace r) := by
    unfold qBrace qPow
    fun_prop
  have hcont : ContinuousAt (modifiedDim r) (k * r : ℂ) := by
    unfold modifiedDim
    refine continuousAt_const.mul (tendsto_finsetProd _ fun j hj => ?_)
    refine ContinuousAt.div continuousAt_const (hq.continuousAt.comp (by fun_prop)) ?_
    rw [Ne, qBrace_eq_zero_iff hr]
    rintro ⟨n, hn⟩
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    have h3 : ((k * r + r - j : ℤ) : ℂ) = ((n * r : ℤ) : ℂ) := by
      push_cast
      exact hn
    have h4 : (k * r + r - j : ℤ) = n * r := by exact_mod_cast h3
    have h5 : (r : ℤ) ∣ j := ⟨k + 1 - n, by linarith⟩
    have h6 : r ≤ j := Nat.le_of_dvd (by omega) (by exact_mod_cast h5)
    omega
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  have hball : Metric.ball (k * r : ℂ) 1 ∈ nhdsWithin (k * r : ℂ) {(k * r : ℂ)}ᶜ :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ one_pos)
  filter_upwards [hball, self_mem_nhdsWithin] with α hα hne
  refine modifiedDim_eq_of_not_int hr fun n hn => hne ?_
  rw [Set.mem_singleton_iff]
  rw [hn, Metric.mem_ball, dist_eq] at hα
  have h1 : ((n - k * r : ℤ) : ℂ) = (n : ℂ) - k * r := by push_cast; ring
  rw [← h1, Complex.norm_intCast] at hα
  have h2 : |n - k * (r : ℤ)| < 1 := by exact_mod_cast hα
  have h3 : n = k * r := by
    have := abs_lt.mp h2
    omega
  rw [hn, h3]
  push_cast
  ring

end CGP
