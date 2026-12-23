import Canon.AlgebraicTopology.HQFT.Oracles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.RingTheory.PowerSeries.Exp

noncomputable section

open Nat PowerSeries

namespace PowerSeries

/-- The constant term of `s(X)` is `1` (`sinh t / t → 1` as `t → 0`). -/
theorem sinhc_coeff_zero : coeff 0 (sinhc ℚ) = 1 := by
  simp

/-- The `X²`-coefficient of `s(X)` is `1/3! = 1/6`. -/
theorem sinhc_coeff_two : coeff 2 (sinhc ℚ) = 1 / 6 := by
  rw [coeff_sinhc, if_pos even_two]
  simp [Nat.factorial]

/-- `s(X)` is an even power series: `s(-X) = s(X)` (the fact the source uses for Lemma 13). -/
theorem rescale_neg_one_sinhc : rescale (-1) (sinhc ℚ) = sinhc ℚ := by
  ext n
  rw [coeff_rescale, coeff_sinhc]
  split_ifs with h
  · rw [h.neg_one_pow, one_mul]
  · rw [mul_zero]

/-- `2 X s(X) = exp X - exp (-X)`, i.e. `X s(X)` is the hyperbolic sine series. -/
theorem two_smul_X_mul_sinhc :
    (2 : ℚ) • (X * sinhc ℚ) = exp ℚ - rescale (-1) (exp ℚ) := by
  ext n
  rcases n with _ | n
  · rw [coeff_smul, coeff_zero_X_mul, map_sub, coeff_rescale, coeff_exp]
    simp
  · rw [coeff_smul, coeff_succ_X_mul, coeff_sinhc, map_sub, coeff_rescale, coeff_exp]
    simp only [Algebra.algebraMap_self_apply, smul_eq_mul]
    rcases Nat.even_or_odd n with h | h
    · rw [if_pos h, (Nat.even_add_one.not.mpr (not_not.mpr h) : ¬Even (n + 1)) |>
        fun h' => (Nat.not_even_iff_odd.mp h').neg_one_pow]
      ring
    · rw [if_neg (Nat.not_even_iff_odd.mpr h), (Nat.even_add_one.mpr
        (Nat.not_even_iff_odd.mpr h)).neg_one_pow]
      ring

end PowerSeries

namespace Complex

/-- The removable singularity is filled with the series' value: `s(0) = 1`. -/
theorem sinhc_zero : sinhc 0 = 1 := by
  simp [sinhc]

/-- The source's series: `s(z) = ∑_{k ≥ 0} z^{2k} / (2k+1)!` for every complex `z`,
including `z = 0`. -/
theorem hasSum_sinhc (z : ℂ) :
    HasSum (fun k : ℕ => z ^ (2 * k) / ((2 * k + 1)! : ℂ)) (sinhc z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [sinhc_zero]
    have h := hasSum_single (f := fun k : ℕ => (0 : ℂ) ^ (2 * k) / ((2 * k + 1)! : ℂ)) 0
      (fun k hk => by rw [zero_pow (by omega), zero_div])
    convert h using 1
    simp
  · rw [sinhc_of_ne_zero hz]
    have hf : (fun k : ℕ => z ^ (2 * k) / ((2 * k + 1)! : ℂ)) =
        fun k : ℕ => z ^ (2 * k + 1) / ((2 * k + 1)! : ℂ) / z := by
      funext k
      rw [pow_succ, mul_div_right_comm, mul_div_cancel_right₀ _ hz]
    rw [hf]
    exact (hasSum_sinh z).div_const z

/-- The function is the sum of the formal series: `s(z) = ∑_n [Xⁿ] (PowerSeries.sinhc ℚ) · zⁿ`. -/
theorem hasSum_coeff_sinhc_mul_pow (z : ℂ) :
    HasSum (fun n : ℕ => ((coeff n (PowerSeries.sinhc ℚ) : ℚ) : ℂ) * z ^ n) (sinhc z) := by
  have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simpa using h
  rw [← hinj.hasSum_iff]
  · convert hasSum_sinhc z using 1
    funext k
    simp only [Function.comp_apply, PowerSeries.coeff_sinhc, even_two_mul, if_true,
      Algebra.algebraMap_self_apply]
    push_cast
    ring
  · intro n hn
    have hodd : ¬Even n := fun ⟨m, hm⟩ => hn ⟨m, by simp only; omega⟩
    simp [hodd]

end Complex

end

namespace HQFTTestsFurtherSanity

/-- `s(aX) = s(X)` holds exactly when `a² = 1`, so over a commutative `ℚ`-algebra `A` the series
`PowerSeries.sinhc A` is even (`a = -1`, the fact the source uses for Lemma 13) and has no other
rescaling symmetry. -/
theorem rescale_sinhc_eq_self_iff {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) :
    PowerSeries.rescale a (PowerSeries.sinhc A) = PowerSeries.sinhc A ↔ a ^ 2 = 1 := by
  constructor
  ·
    intro h
    have h2 := congrArg (PowerSeries.coeff 2) h
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_sinhc, if_pos even_two] at h2
    have h6 : algebraMap ℚ A (1 / ((2 + 1).factorial : ℚ)) * algebraMap ℚ A 6 = 1 := by
      rw [← map_mul, ← map_one (algebraMap ℚ A)]
      congr 1
      norm_num [Nat.factorial]
    calc a ^ 2 = a ^ 2 * (algebraMap ℚ A (1 / ((2 + 1).factorial : ℚ)) * algebraMap ℚ A 6) := by
          rw [h6, mul_one]
      _ = (a ^ 2 * algebraMap ℚ A (1 / ((2 + 1).factorial : ℚ))) * algebraMap ℚ A 6 := by ring
      _ = 1 := by rw [h2, h6]
  ·
    intro h
    ext n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_sinhc]
    split_ifs with hn
    · obtain ⟨m, rfl⟩ := hn
      rw [← two_mul, pow_mul, h, one_pow, one_mul]
    · rw [mul_zero]

/-- Closed case of the statement above, a rescaling that is not a symmetry: `s(2X) ≠ s(X)` over `ℚ`
(the `X²`-coefficients are `4/6` and `1/6`). -/
theorem rescale_two_sinhc_ne :
    PowerSeries.rescale (2 : ℚ) (PowerSeries.sinhc ℚ) ≠ PowerSeries.sinhc ℚ := by
  intro h
  have h2 := congrArg (PowerSeries.coeff 2) h
  rw [PowerSeries.coeff_rescale, PowerSeries.sinhc_coeff_two] at h2
  norm_num at h2

/-- Closed case of the statement above, a symmetry other than `±1`: over the `ℚ`-algebra `ℚ × ℚ` the
element `a = (1, -1)` has `a² = 1`, and `s(aX) = s(X)`. -/
theorem rescale_one_neg_one_sinhc_prod :
    PowerSeries.rescale ((1, -1) : ℚ × ℚ) (PowerSeries.sinhc (ℚ × ℚ)) =
      PowerSeries.sinhc (ℚ × ℚ) := by
  have h : ((1, -1) : ℚ × ℚ) ^ 2 = 1 := Prod.ext (by norm_num) (by norm_num)
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_sinhc]
  split_ifs with hn
  · obtain ⟨m, rfl⟩ := hn
    rw [← two_mul, pow_mul, h, one_pow, one_mul]
  · rw [mul_zero]

/-- `X · s(iX) = sin X` over `ℂ`: rescaling the variable of `PowerSeries.sinhc ℂ` by `i` and
multiplying by `X` gives Mathlib's sine series `PowerSeries.sin ℂ`. -/
theorem X_mul_rescale_I_sinhc :
    PowerSeries.X * PowerSeries.rescale Complex.I (PowerSeries.sinhc ℂ) = PowerSeries.sin ℂ := by
  ext n
  rcases n with _ | n
  · rw [PowerSeries.coeff_zero_X_mul, PowerSeries.sin, PowerSeries.coeff_mk, if_pos Even.zero]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_sinhc,
      PowerSeries.sin, PowerSeries.coeff_mk]
    rcases Nat.even_or_odd n with hn | hn
    · rw [if_pos hn, if_neg (Nat.not_even_iff_odd.mpr hn.add_one)]
      obtain ⟨m, rfl⟩ := hn
      have hm : (m + m + 1) / 2 = m := by omega
      rw [hm, ← two_mul, pow_mul, Complex.I_sq, div_eq_mul_one_div ((-1 : ℚ) ^ m), map_mul,
        map_pow, map_neg, map_one]
    · rw [if_neg (Nat.not_even_iff_odd.mpr hn), mul_zero, if_pos hn.add_one]

/-- `Complex.sinhc` is an entire function: with the value `1` filled in at the removable
singularity, `sinh z / z` is complex-differentiable at every point, `0` included. The proof
sums the series of the row `Complex.hasSum_sinhc` as a power series of infinite radius of
convergence. -/
theorem differentiable_sinhc : Differentiable ℂ Complex.sinhc := by
  let c : ℕ → ℂ := fun n => if Even n then ((n + 1).factorial : ℂ)⁻¹ else 0
  let p : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_pow_div_factorial r)
    rw [FormalMultilinearSeries.ofScalars_norm, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    change ‖(if Even n then ((n + 1).factorial : ℂ)⁻¹ else 0)‖ ≤ ((n.factorial : ℝ))⁻¹
    split_ifs with h
    · rw [norm_inv, Complex.norm_natCast]
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n))
    · rw [norm_zero]
      positivity
  have hp : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
    have := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
    rwa [hrad] at this
  have hdiff : Differentiable ℂ p.sum := by
    have := hp.differentiableOn
    rw [Metric.eball_top] at this
    exact differentiableOn_univ.mp this
  have h : Complex.sinhc = p.sum := by
    funext z
    have h1 : HasSum (fun n => c n • z ^ n) (p.sum z) := by
      have := hp.hasSum (y := z) (by rw [Metric.eball_top]; exact Set.mem_univ z)
      rw [zero_add] at this
      have e : (fun n => p n fun _ => z) = fun n => c n • z ^ n :=
        FormalMultilinearSeries.ofScalars_apply_eq' c z
      rwa [e] at this
    have hinj : Function.Injective (fun k : ℕ => 2 * k) := fun a b h =>
      Nat.eq_of_mul_eq_mul_left two_pos h
    rw [← hinj.hasSum_iff] at h1
    · refine HasSum.unique (Complex.hasSum_sinhc z) ?_
      convert h1 using 1
      funext k
      change z ^ (2 * k) / ((2 * k + 1).factorial : ℂ) =
        (if Even (2 * k) then ((2 * k + 1).factorial : ℂ)⁻¹ else 0) • z ^ (2 * k)
      rw [if_pos (even_two_mul k), smul_eq_mul]
      ring
    · intro n hn
      have hodd : ¬Even n := fun ⟨m, hm⟩ => hn ⟨m, by change 2 * m = n; omega⟩
      change (if Even n then ((n + 1).factorial : ℂ)⁻¹ else 0) • z ^ n = 0
      rw [if_neg hodd, zero_smul]
  rw [h]
  exact hdiff

/-- Closed case of the statement above at the filled point: `Complex.sinhc` is continuous at `0`,
so the value `1` chosen there is the limit of `sinh z / z`. -/
theorem continuousAt_sinhc_zero : ContinuousAt Complex.sinhc 0 :=
  differentiable_sinhc.continuous.continuousAt

/-- On the real axis `Complex.sinhc` is real-valued: for every real `t` the value at `t` is a
real number, `1` at `t = 0` and `sinh t / t` otherwise. This is the sentence of the
definition's docstring that the real function `t ↦ sinh(t) / t` of the source is its
restriction to `ℝ`. -/
theorem exists_ofReal_eq_sinhc_ofReal (t : ℝ) : ∃ r : ℝ, Complex.sinhc (t : ℂ) = (r : ℂ) := by
  rcases eq_or_ne t 0 with rfl | ht
  ·
    refine ⟨1, ?_⟩
    rw [Complex.sinhc, if_pos Complex.ofReal_zero, Complex.ofReal_one]
  ·
    refine ⟨Real.sinh t / t, ?_⟩
    rw [Complex.sinhc_of_ne_zero (Complex.ofReal_ne_zero.mpr ht), Complex.ofReal_div,
      Complex.ofReal_sinh]

/-- Closed case of the statement above: at `t = 1` the value is the real number `sinh 1`. -/
theorem sinhc_one_eq_ofReal_sinh_one : Complex.sinhc (1 : ℂ) = ((Real.sinh 1 : ℝ) : ℂ) := by
  rw [Complex.sinhc_of_ne_zero one_ne_zero, div_one, Complex.ofReal_sinh, Complex.ofReal_one]

end HQFTTestsFurtherSanity
