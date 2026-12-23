import Canon.Lemmas.ComplementaryLemmas.FigureEight.LambertSeries

/-!
# The terms of Habiro's sum for the figure-eight knot as an exponential

For `Re u > 0` the terms of Habiro's sum for the figure-eight knot at `q = exp ((u + 2πi) / N)` are
the values at `j / N` of a function that is holomorphic on a strip around `[0, 1)`, the exponential
of `N` times a fixed function plus a second one, up to an error that tends to zero.

## Main definitions

* `ComplementaryLemmas.FigureEight.termExponent u N`: the exponent.
* `ComplementaryLemmas.FigureEight.termRate u`, `ComplementaryLemmas.FigureEight.termConst u`: the two functions.

## Main results

* `ComplementaryLemmas.FigureEight.exp_termExponent`: the values at `j / N`.
* `ComplementaryLemmas.FigureEight.tendstoUniformlyOn_termExponent`: the exponent for large `N`.
-/

noncomputable section

open Complex Filter Topology Set
open scoped Real

namespace ComplementaryLemmas.FigureEight

/-- The number `u + 2πi`. -/
def angle (u : ℂ) : ℂ := u + 2 * π * I

/-- The strip of the numbers `z` for which `Re (u - (u + 2πi) z)` and `Re (u + (u + 2πi) z)` are
positive. -/
def strip (u : ℂ) : Set ℂ := {z | 0 < (u - angle u * z).re ∧ 0 < (u + angle u * z).re}

/-- The exponent of the terms of Habiro's sum for the figure-eight knot at
`q = exp ((u + 2πi) / N)`: at `z = j / N` its exponential is the term of index `j`. -/
def termExponent (u : ℂ) (N : ℕ) (z : ℂ) : ℂ :=
  logPochhammer (angle u / N) (u - angle u * z) - logPochhammer (angle u / N) (u + angle u * z) +
    (N * (u * z) + (log (1 - exp (-(u + angle u * z))) - log (1 - exp (-u))))

/-- The rate of the terms: the limit of `termExponent u N z / N`. -/
def termRate (u z : ℂ) : ℂ :=
  u * z + (expDilog (u + angle u * z) - expDilog (u - angle u * z)) / angle u

/-- The factor of index `s N` of the terms of Habiro's sum. -/
def factor (u s : ℂ) : ℂ := exp u + exp (-u) - exp (angle u * s) - exp (-(angle u * s))

variable {u : ℂ}

theorem angle_re (u : ℂ) : (angle u).re = u.re := by
  simp [angle]

theorem angle_im (u : ℂ) : (angle u).im = u.im + 2 * π := by
  simp [angle]

theorem exp_angle (u : ℂ) : exp (angle u) = exp u := by
  rw [angle, exp_add, exp_two_pi_mul_I, mul_one]

theorem isOpen_strip (u : ℂ) : IsOpen (strip u) := by
  have h1 : IsOpen {z : ℂ | 0 < (u - angle u * z).re} := isOpen_lt continuous_const (by fun_prop)
  have h2 : IsOpen {z : ℂ | 0 < (u + angle u * z).re} := isOpen_lt continuous_const (by fun_prop)
  exact h1.inter h2

theorem one_sub_exp_neg_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < (1 - exp (-w)).re := by
  have h1 := norm_exp_neg_lt_one hw
  have h2 := re_le_norm (exp (-w))
  rw [sub_re, one_re]
  linarith

theorem one_sub_exp_neg_mem_slitPlane {w : ℂ} (hw : 0 < w.re) : 1 - exp (-w) ∈ slitPlane :=
  Or.inl (one_sub_exp_neg_re_pos hw)

theorem one_sub_exp_neg_ne_zero {w : ℂ} (hw : 0 < w.re) : 1 - exp (-w) ≠ 0 :=
  slitPlane_ne_zero (one_sub_exp_neg_mem_slitPlane hw)

/-- The factor as a product of two. -/
theorem factor_eq (u s : ℂ) :
    factor u s = exp u * ((1 - exp (-(u + angle u * s))) * (1 - exp (-(u - angle u * s)))) := by
  have h1 : exp u * exp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h2 : exp (angle u * s) * exp (-(angle u * s)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have h3 : exp (-(u + angle u * s)) = exp (-u) * exp (-(angle u * s)) := by
    rw [← exp_add]
    ring_nf
  have h4 : exp (-(u - angle u * s)) = exp (-u) * exp (angle u * s) := by
    rw [← exp_add]
    ring_nf
  rw [factor, h3, h4]
  linear_combination (exp (-(angle u * s)) + exp (angle u * s) -
    exp (-u) * exp (angle u * s) * exp (-(angle u * s))) * h1 - exp (-u) * h2

/-- **The exponents interpolate the terms.** -/
theorem exp_termExponent (hu : 0 < u.re) {N k : ℕ} (hk : k < N) :
    exp (termExponent u N (k / N)) = ∏ i ∈ Finset.range k, factor u ((i + 1 : ℕ) / N) := by
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hτ : 0 < (angle u / N).re := by
    rw [div_natCast_re, angle_re]
    exact div_pos hu hNr
  have hre : ∀ j : ℕ, (angle u * ((j : ℂ) / N)).re = u.re * (j / N) := fun j => by
    rw [show (j : ℂ) / N = ((j / N : ℝ) : ℂ) by push_cast; rfl, re_mul_ofReal, angle_re]
  induction k with
  | zero => simp [termExponent]
  | succ k ih =>
    have hkN : ((k + 1 : ℕ) : ℝ) / N < 1 := (div_lt_one hNr).2 (Nat.cast_lt.2 hk)
    have h1 : 0 < (u - angle u * ((k + 1 : ℕ) / N)).re := by
      rw [sub_re, hre]
      nlinarith
    have h2 : 0 < (u + angle u * (k / N)).re := by
      rw [add_re, hre]
      positivity
    have h3 : 0 < (u + angle u * ((k + 1 : ℕ) / N)).re := by
      rw [add_re, hre]
      positivity
    have e1 : u - angle u * ((k + 1 : ℕ) / N) + angle u / N = u - angle u * (k / N) := by
      push_cast
      field_simp
      ring
    have e2 : u + angle u * (k / N) + angle u / N = u + angle u * ((k + 1 : ℕ) / N) := by
      push_cast
      field_simp
      ring
    have p1 := exp_logPochhammer_eq_mul hτ h1
    have p2 := exp_logPochhammer_eq_mul hτ h2
    rw [e1] at p1
    rw [e2] at p2
    have q1 := one_sub_exp_neg_ne_zero h2
    have q2 := one_sub_exp_neg_ne_zero h3
    have q3 := one_sub_exp_neg_ne_zero hu
    rw [Finset.prod_range_succ, ← ih (by omega), factor_eq, termExponent, termExponent]
    simp only [exp_add, exp_sub, exp_log q1, exp_log q2, exp_log q3, p1, p2]
    have e3 : (N : ℂ) * (u * ((k + 1 : ℕ) / N)) = N * (u * (k / N)) + u := by
      push_cast
      field_simp
    rw [e3, exp_add]
    have q4 := exp_ne_zero (logPochhammer (angle u / N) (u + angle u * ((k + 1 : ℕ) / N)))
    generalize exp (logPochhammer (angle u / N) (u + angle u * ((k + 1 : ℕ) / N))) = a at q4 ⊢
    generalize 1 - exp (-(u + angle u * (k / N))) = b at q1 ⊢
    generalize 1 - exp (-(u + angle u * ((k + 1 : ℕ) / N))) = c at q2 ⊢
    generalize 1 - exp (-(u - angle u * ((k + 1 : ℕ) / N))) = d
    generalize 1 - exp (-u) = e at q3 ⊢
    field_simp

/-- The part of the exponent that does not grow with `N`. -/
def termConst (u z : ℂ) : ℂ :=
  (log (1 - exp (-(u - angle u * z))) + log (1 - exp (-(u + angle u * z)))) / 2 - log (1 - exp (-u))

/-- **The exponents for large `N`.** -/
theorem tendstoUniformlyOn_termExponent (hu : 0 < u.re) {Z : Set ℂ} (hZ : IsCompact Z)
    (hZ' : Z ⊆ strip u) :
    TendstoUniformlyOn (fun (N : ℕ) z => termExponent u N z - N * termRate u z) (termConst u) atTop
      Z := by
  have hθ : 0 < (angle u).re := by rwa [angle_re]
  have h : ∀ l : ℂ → ℂ, Continuous l → (∀ z ∈ Z, 0 < (l z).re) → TendstoUniformlyOn
      (fun (N : ℕ) z => logPochhammer (angle u / N) (l z) - N * -(expDilog (l z) / angle u))
      (fun z => log (1 - exp (-(l z))) / 2) atTop Z := fun l hl hlZ =>
    ((tendstoUniformlyOn_logPochhammer hθ (hZ.image hl) (image_subset_iff.2 hlZ)).comp l).mono
      (subset_preimage_image l Z)
  have h1 := (h (fun z => u - angle u * z) (by fun_prop) fun z hz => (hZ' hz).1).sub
    (h (fun z => u + angle u * z) (by fun_prop) fun z hz => (hZ' hz).2)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε =>
    (Metric.tendstoUniformlyOn_iff.1 h1 ε hε).mono fun N hN z hz => (hN z hz).trans_eq' ?_
  simp only [dist_eq_norm, termConst, termExponent, termRate, Pi.sub_apply]
  ring_nf

theorem continuousOn_termConst (u : ℂ) : ContinuousOn (termConst u) (strip u) :=
  (((ContinuousOn.clog (by fun_prop) fun z hz => one_sub_exp_neg_mem_slitPlane hz.1).add
    (ContinuousOn.clog (by fun_prop) fun z hz => one_sub_exp_neg_mem_slitPlane hz.2)).div_const
      2).sub continuousOn_const

theorem differentiableOn_termExponent (hu : 0 < u.re) {N : ℕ} (hN : 0 < N) :
    DifferentiableOn ℂ (termExponent u N) (strip u) := by
  have hτ : 0 < (angle u / N).re := by
    rw [div_natCast_re, angle_re]
    exact div_pos hu (Nat.cast_pos.2 hN)
  have h := differentiableOn_logPochhammer hτ
  have h1 : DifferentiableOn ℂ (fun z => logPochhammer (angle u / N) (u - angle u * z)) (strip u) :=
    h.comp (by fun_prop) fun z hz => hz.1
  have h2 : DifferentiableOn ℂ (fun z => logPochhammer (angle u / N) (u + angle u * z)) (strip u) :=
    h.comp (by fun_prop) fun z hz => hz.2
  have h3 : DifferentiableOn ℂ (fun z => log (1 - exp (-(u + angle u * z)))) (strip u) :=
    DifferentiableOn.clog (by fun_prop) fun z hz => one_sub_exp_neg_mem_slitPlane hz.2
  exact (h1.sub h2).add (DifferentiableOn.add (by fun_prop) (h3.sub_const _))

end ComplementaryLemmas.FigureEight
