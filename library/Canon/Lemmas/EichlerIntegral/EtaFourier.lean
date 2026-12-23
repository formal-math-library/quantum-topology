/-
The character modulo 12 of the eta function is fixed by the finite Fourier transform.
-/
import Canon.Lemmas.EichlerIntegral.KontsevichSeries
import Canon.Lemmas.EichlerIntegral.RationalLimit

/-!
# The character of the eta function

The character `χ` modulo `12` with the values `1` at `±1` and `-1` at `±5` is even, changes its
sign under multiplication by `5` and is fixed by the normalised finite Fourier transform; this is
the source of the transformation of the eta function under `τ ↦ -1/τ`.

* `EichlerIntegral.etaSign_mem_space`, `EichlerIntegral.finFourier_etaSign`.
-/

open Finset

namespace EichlerIntegral

/-- The character modulo `12` of the eta function. -/
def etaSign (r : ZMod 12) : ℂ := (sign12 r.val : ℂ)

/-- At the class of a natural number the character is `sign12`. -/
theorem etaSign_natCast (n : ℕ) : etaSign (n : ZMod 12) = (sign12 n : ℂ) := by
  simp [etaSign, sign12, ZMod.val_natCast]

/-- The character lies in the space of the weight `3/2`. -/
theorem etaSign_mem_space : etaSign ∈ space 12 1 5 := by
  have key : ∀ r : ZMod 12,
      sign12 (-r).val = sign12 r.val ∧ sign12 (5 * r).val = -sign12 r.val := by decide
  refine ⟨fun r => ?_, fun r => ?_⟩
  · simp [etaSign, (key r).1]
  · simp [etaSign, (key r).2]

/-- The product of the two sines behind the Fourier coefficients of the character. -/
noncomputable def etaSine (k : ℤ) : ℝ :=
  Real.sin (k * (Real.pi / 2)) * Real.sin (k * (Real.pi / 3))

/-- A shift by `6` changes the sign of the product of sines. -/
theorem etaSine_add_six (k : ℤ) : etaSine (k + 6) = -etaSine k := by
  rw [etaSine, etaSine,
    show ((k + 6 : ℤ) : ℝ) * (Real.pi / 2) = k * (Real.pi / 2) + Real.pi + 2 * Real.pi by
      push_cast; ring,
    show ((k + 6 : ℤ) : ℝ) * (Real.pi / 3) = k * (Real.pi / 3) + 2 * Real.pi by push_cast; ring,
    Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_pi]
  ring

/-- The reflection at `3` changes the sign of the product of sines. -/
theorem etaSine_six_sub (k : ℤ) : etaSine (6 - k) = -etaSine k := by
  rw [etaSine, etaSine,
    show ((6 - k : ℤ) : ℝ) * (Real.pi / 2) = -(k * (Real.pi / 2)) + Real.pi + 2 * Real.pi by
      push_cast; ring,
    show ((6 - k : ℤ) : ℝ) * (Real.pi / 3) = -(k * (Real.pi / 3)) + 2 * Real.pi by
      push_cast; ring,
    Real.sin_add_two_pi, Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_neg, Real.sin_neg]
  ring

/-- The product of sines is `√3/2` times the character. -/
theorem etaSine_eq (k : ℕ) (hk : k < 12) : etaSine k = Real.sqrt 3 / 2 * sign12 k := by
  have h0 : etaSine 0 = 0 := by simp [etaSine]
  have h1 : etaSine 1 = Real.sqrt 3 / 2 := by
    simp [etaSine, Real.sin_pi_div_two, Real.sin_pi_div_three]
  have h2 : etaSine 2 = 0 := by
    simp [etaSine, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
  have h3 : etaSine 3 = 0 := by
    simp [etaSine, show (3 : ℝ) * (Real.pi / 3) = Real.pi by ring]
  have h4 : etaSine 4 = 0 := by rw [show (4 : ℤ) = 6 - 2 from rfl, etaSine_six_sub, h2, neg_zero]
  have h5 : etaSine 5 = -(Real.sqrt 3 / 2) := by
    rw [show (5 : ℤ) = 6 - 1 from rfl, etaSine_six_sub, h1]
  interval_cases k
  · simp [sign12, h0]
  · simp [sign12, h1]
  · simp [sign12, h2]
  · simp [sign12, h3]
  · simp [sign12, h4]
  · simp [sign12, h5]
  · simpa [sign12, h0] using etaSine_add_six 0
  · simpa [sign12, h1] using etaSine_add_six 1
  · simpa [sign12, h2] using etaSine_add_six 2
  · simpa [sign12, h3] using etaSine_add_six 3
  · simpa [sign12, h4] using etaSine_add_six 4
  · simpa [sign12, h5] using etaSine_add_six 5

/-- **The character is fixed by the finite Fourier transform.** -/
theorem finFourier_etaSign : finFourier etaSign = etaSign := by
  ext k
  have hsplit : ∀ f : ZMod 12 → ℂ, ∑ r, etaSign r * f r = f 1 + f 11 - f 5 - f 7 := by
    intro f
    have key : ∀ r : ZMod 12, sign12 r.val = (if r = 1 then 1 else 0) + (if r = 11 then 1 else 0) -
        (if r = 5 then 1 else 0) - (if r = 7 then 1 else 0) := by decide
    simp only [etaSign, key, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
      add_mul, sub_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_sub_distrib, sum_ite_eq',
      mem_univ, if_true]
  have hc : ∀ a : ℕ, ZMod.stdAddChar ((a : ZMod 12) * k) =
      Complex.exp (2 * Real.pi * Complex.I * ((a * k.val : ℕ) : ℂ) / 12) := by
    intro a
    have h := ZMod.stdAddChar_coe (N := 12) ((a * k.val : ℕ) : ℤ)
    simp only [Nat.cast_mul] at h ⊢
    simpa using h
  have hsin := congrArg (fun x : ℝ => (x : ℂ)) (etaSine_eq k.val (ZMod.val_lt k))
  simp only [etaSine, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_intCast,
    Complex.ofReal_sin, Complex.ofReal_natCast, Complex.ofReal_ofNat, Int.cast_natCast] at hsin
  rw [finFourier, hsplit, show (1 : ZMod 12) = ((1 : ℕ) : ZMod 12) by simp,
    show (11 : ZMod 12) = ((11 : ℕ) : ZMod 12) by simp,
    show (5 : ZMod 12) = ((5 : ℕ) : ZMod 12) by simp,
    show (7 : ZMod 12) = ((7 : ℕ) : ZMod 12) by simp, hc, hc, hc, hc]
  have hexp : ∀ z : ℂ, Complex.exp (z * Complex.I) = Complex.cos z + Complex.sin z * Complex.I :=
    Complex.exp_mul_I
  set a : ℂ := (k.val : ℂ) * (Real.pi / 2)
  set b : ℂ := (k.val : ℂ) * (Real.pi / 3)
  have hper : ∀ z : ℂ, Complex.exp (z + (k.val : ℕ) * (2 * Real.pi * Complex.I)) = Complex.exp z :=
    fun z => by
      rw [Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  have e1 : Complex.exp (2 * Real.pi * Complex.I * ((1 * k.val : ℕ) : ℂ) / 12) =
      Complex.exp ((a - b) * Complex.I) := by
    congr 1; push_cast; ring
  have e5 : Complex.exp (2 * Real.pi * Complex.I * ((5 * k.val : ℕ) : ℂ) / 12) =
      Complex.exp ((a + b) * Complex.I) := by
    congr 1; push_cast; ring
  have e7 : Complex.exp (2 * Real.pi * Complex.I * ((7 * k.val : ℕ) : ℂ) / 12) =
      Complex.exp ((-(a + b)) * Complex.I) := by
    rw [← hper ((-(a + b)) * Complex.I)]
    congr 1; push_cast; ring
  have e11 : Complex.exp (2 * Real.pi * Complex.I * ((11 * k.val : ℕ) : ℂ) / 12) =
      Complex.exp ((-(a - b)) * Complex.I) := by
    rw [← hper ((-(a - b)) * Complex.I)]
    congr 1; push_cast; ring
  rw [e1, e5, e7, e11, hexp, hexp, hexp, hexp, Complex.cos_neg, Complex.cos_neg, Complex.sin_neg,
    Complex.sin_neg, Complex.cos_sub, Complex.cos_add]
  have h12 : Real.sqrt (12 : ℕ) = 2 * Real.sqrt 3 := by
    rw [show ((12 : ℕ) : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h3 : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
  rw [h12, etaSign, Complex.ofReal_mul, Complex.ofReal_ofNat, inv_mul_eq_iff_eq_mul₀ (by simp)]
  linear_combination 4 * hsin

end EichlerIntegral
