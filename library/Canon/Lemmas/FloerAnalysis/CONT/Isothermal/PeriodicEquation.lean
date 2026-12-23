/-
The Beltrami equation in two of the variables of a periodic function of several variables.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.FourierSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The periodic Beltrami equation with parameters

Let `u` be smooth and periodic on `ℝ^d` and let `i ≠ j` be two of the coordinates, read as the
complex variable `ζ = x i + i x j`; the other coordinates are parameters.  If the sum of the
moduli of the Fourier coefficients of `u` is less than one half, there is a smooth `f`, jointly in
all the variables, with `∂f/∂ζ̄ = u ∂f/∂ζ` and `∂f/∂ζ ≠ 0`.  It is `ζ + conj ζ · H + P` with `H`
independent of `ζ` and `P` periodic; on Fourier coefficients the equation is the fixed point
equation of the Neumann series.

## Main results

* `FloerAnalysis.Beltrami.rapidDecay_neumann`: the solution has rapidly decreasing coefficients.
* `FloerAnalysis.Beltrami.exists_periodic_solution`: the solution of the equation.
-/

open scoped Real ENNReal Topology ComplexConjugate
open Filter

noncomputable section

namespace FloerAnalysis.Beltrami

variable {d : ℕ}

/-- The weight `(1 + ε ‖n‖)^k` is submultiplicative. -/
theorem ofReal_weight_add_le {ε : ℝ} (hε : 0 ≤ ε) (k : ℕ) (a b : Fin d → ℤ) :
    ENNReal.ofReal ((1 + ε * ‖a + b‖) ^ k) ≤
      ENNReal.ofReal ((1 + ε * ‖a‖) ^ k) * ENNReal.ofReal ((1 + ε * ‖b‖) ^ k) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ k)
  have h := mul_le_mul_of_nonneg_left (norm_add_le a b) hε
  nlinarith [mul_nonneg (mul_nonneg hε (norm_nonneg a)) (mul_nonneg hε (norm_nonneg b))]

/-- The weighted mass of a rapidly decreasing family tends to its plain mass when `ε` tends to
`0`; so a weight can be found for which it is still less than one. -/
theorem exists_weight_mass_lt_one {c : (Fin d → ℤ) → ℂ} (hc : RapidDecay c) (h1 : mass 1 c < 1)
    (k : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      mass (fun n => ENNReal.ofReal ((1 + ε * ‖n‖) ^ k)) c < 1 := by
  have hlim : Tendsto (fun ε : ℝ => ∑' n, (1 + ε * ‖n‖) ^ k * ‖c n‖) (𝓝[Set.Ioc 0 1] 0)
      (𝓝 (∑' n, ‖c n‖)) := by
    refine tendsto_tsum_of_dominated_convergence (hc k) (fun n => ?_) ?_
    · have hcont : Continuous fun ε : ℝ => (1 + ε * ‖n‖) ^ k * ‖c n‖ := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε n
      have h0 := hε.1.le
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ k) (norm_nonneg _)
      nlinarith [hε.2, norm_nonneg n]
  have hlt : ∑' n, ‖c n‖ < 1 := by
    have h : ENNReal.ofReal (∑' n, ‖c n‖) < 1 := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg _) hc.summable_norm]
      simpa [mass, ofReal_norm] using h1
    rwa [ENNReal.ofReal_lt_one] at h
  have hne : (𝓝[Set.Ioc (0 : ℝ) 1] 0).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]
    infer_instance
  obtain ⟨ε, hε, hεI⟩ := ((hlim.eventually_lt_const hlt).and self_mem_nhdsWithin).exists
  refine ⟨ε, hεI.1, hεI.2, ?_⟩
  have h0 := hεI.1.le
  have hs : Summable fun n => (1 + ε * ‖n‖) ^ k * ‖c n‖ := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hc k)
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ k) (norm_nonneg _)
    nlinarith [hεI.2, norm_nonneg n]
  rw [mass]
  simp only [← ofReal_norm]
  rw [tsum_congr fun n => (ENNReal.ofReal_mul (by positivity)).symm,
    ← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs, ENNReal.ofReal_lt_one]
  exact hε

/-- **The solution of the fixed point equation decreases rapidly.** -/
theorem rapidDecay_neumann {m σ : (Fin d → ℤ) → ℂ} (hσ : ∀ n, ‖σ n‖ ≤ 1) (hm : RapidDecay m)
    (h1 : mass 1 m < 1) : RapidDecay (neumann m σ) := by
  intro k
  obtain ⟨ε, hε0, hε1, hlt⟩ := exists_weight_mass_lt_one hm h1 k
  set w : (Fin d → ℤ) → ℝ≥0∞ := fun n => ENNReal.ofReal ((1 + ε * ‖n‖) ^ k)
  have hfin : mass w (neumann m σ) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hlt.ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hlt).ne'))
      (mass_neumann_le hσ (ofReal_weight_add_le hε0.le k))
  have hs : Summable fun n => ‖(((1 + ε * ‖n‖) ^ k : ℝ) : ℂ) * neumann m σ n‖ := by
    refine tsum_enorm_ne_top_iff_summable_norm.1 ?_
    refine ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun n => le_of_eq ?_)
    rw [enorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (hs.mul_left ((ε ^ k)⁻¹))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [← inv_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  rw [inv_mul_eq_div, le_div_iff₀ hε0]
  nlinarith [norm_nonneg n]

/-- The derivative in the `ζ̄` direction of the coordinates `i`, `j`. -/
def dbar (i j : Fin d) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  (fderiv ℝ f x (Pi.single i 1) + Complex.I * fderiv ℝ f x (Pi.single j 1)) / 2

/-- The derivative in the `ζ` direction of the coordinates `i`, `j`. -/
def dz (i j : Fin d) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  (fderiv ℝ f x (Pi.single i 1) - Complex.I * fderiv ℝ f x (Pi.single j 1)) / 2

/-- The multiplier of `∂ / ∂̄`, zero on the frequencies that do not involve the variables. -/
def multiplier (i j : Fin d) (n : Fin d → ℤ) : ℂ :=
  if n i = 0 ∧ n j = 0 then 0
  else ((n i : ℂ) - Complex.I * n j) / ((n i : ℂ) + Complex.I * n j)

/-- The multiplier is bounded by one. -/
theorem norm_multiplier_le (i j : Fin d) (n : Fin d → ℤ) : ‖multiplier i j n‖ ≤ 1 := by
  unfold multiplier
  split_ifs with h
  · simp
  · have hc : ((n i : ℂ) - Complex.I * n j) = conj ((n i : ℂ) + Complex.I * n j) := by
      simp [sub_eq_add_neg]
    rw [hc, norm_div, Complex.norm_conj]
    exact div_self_le_one _

/-- **The periodic Beltrami equation with parameters.** -/
theorem exists_periodic_solution {i j : Fin d} (hij : i ≠ j) {u : (Fin d → ℝ) → ℂ}
    (hu : IsPeriodic u) (hs : ContDiff ℝ (⊤ : ℕ∞) u) (hsmall : mass 1 (coeff u) < 1 / 2) :
    ∃ f : (Fin d → ℝ) → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∀ x, dbar i j f x = u x * dz i j f x ∧ dz i j f x ≠ 0 := by
  set m := coeff u with hmdef
  set σ := multiplier i j with hσdef
  have hσ : ∀ n, ‖σ n‖ ≤ 1 := norm_multiplier_le i j
  have hm : RapidDecay m := rapidDecay_coeff hu hs
  have h1 : mass 1 m < 1 := hsmall.trans (by norm_num)
  set h := neumann m σ with hhdef
  have hh : RapidDecay h := rapidDecay_neumann hσ hm h1
  -- the part independent of `ζ` and the periodic primitive
  set h₀ : (Fin d → ℤ) → ℂ := fun n => (if n i = 0 ∧ n j = 0 then 1 else 0) * h n with hh₀
  set p : (Fin d → ℤ) → ℂ := fun n =>
    (if n i = 0 ∧ n j = 0 then 0 else (π * Complex.I * ((n i : ℂ) + Complex.I * n j))⁻¹) * h n
    with hp
  have hone : ∀ n : Fin d → ℤ, ¬(n i = 0 ∧ n j = 0) → 1 ≤ ‖(n i : ℂ) + Complex.I * n j‖ := by
    intro n hn
    rcases not_and_or.1 hn with hi | hj
    · refine le_trans ?_ (Complex.abs_re_le_norm _)
      have h1 : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
      simpa using h1
    · refine le_trans ?_ (Complex.abs_im_le_norm _)
      have h1 : (1 : ℝ) ≤ |(n j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
      simpa using h1
  have hh₀r : RapidDecay h₀ := hh.mul (C := 1) (l := 0) fun n => by split_ifs <;> simp
  have hpr : RapidDecay p := hh.mul (C := 1) (l := 0) fun n => by
    rw [pow_zero, mul_one]
    split_ifs with hn
    · simp
    · rw [norm_inv]
      refine inv_le_one_of_one_le₀ ?_
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      nlinarith [hone n hn, Real.two_le_pi]
  set ζ : (Fin d → ℝ) → ℂ := fun x => (x i : ℂ) + Complex.I * x j with hζ
  set ζL : (Fin d → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj i) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj j) with hζL
  have hζeq : ζ = ⇑ζL := funext fun x => rfl
  refine ⟨fun x => ζ x + conj (ζ x) * series h₀ x + series p x, ?_, ?_⟩
  · rw [hζeq]
    exact (ζL.contDiff.add ((Complex.conjCLE.contDiff.comp ζL.contDiff).mul
      (contDiff_series hh₀r))).add (contDiff_series hpr)
  intro x
  -- the derivative of the candidate
  have hd₀ := (((contDiff_series hh₀r).differentiable (by simp)) x).hasFDerivAt
  have hdp := (((contDiff_series hpr).differentiable (by simp)) x).hasFDerivAt
  have hζd : HasFDerivAt ζ ζL x := by rw [hζeq]; exact ζL.hasFDerivAt
  have hcj : HasFDerivAt (fun y => conj (ζ y)) ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp ζL) x :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x hζd
  have hf := (hζd.add (hcj.mul hd₀)).add hdp
  have hflat : ∀ v : Fin d → ℝ, (∀ n, h₀ n = 0 ∨ dot n v = 0) → fderiv ℝ (series h₀) x v = 0 := by
    intro v hv
    rw [fderiv_series hh₀r]
    have : (fun n => 2 * π * Complex.I * (dot n v : ℂ) * h₀ n) = fun _ => 0 := funext fun n => by
      rcases hv n with h0 | h0 <;> simp [h0]
    rw [this]
    simp [series]
  have h0i : fderiv ℝ (series h₀) x (Pi.single i 1) = 0 := hflat _ fun n => by
    by_cases hn : n i = 0 ∧ n j = 0
    · right; simp [dot_single, hn.1]
    · left; simp [hh₀, hn]
  have h0j : fderiv ℝ (series h₀) x (Pi.single j 1) = 0 := hflat _ fun n => by
    by_cases hn : n i = 0 ∧ n j = 0
    · right; simp [dot_single, hn.2]
    · left; simp [hh₀, hn]
  have hPi : fderiv ℝ (series p) x (Pi.single i 1) =
      series (fun n => 2 * π * Complex.I * (n i : ℂ) * p n) x := by
    rw [fderiv_series hpr]; simp [dot_single]
  have hPj : fderiv ℝ (series p) x (Pi.single j 1) =
      series (fun n => 2 * π * Complex.I * (n j : ℂ) * p n) x := by
    rw [fderiv_series hpr]; simp [dot_single]
  have hζi : ζL (Pi.single i 1) = 1 := by simp [hζL, hij.symm]
  have hζj : ζL (Pi.single j 1) = Complex.I := by simp [hζL, hij]
  set f := fun x => ζ x + conj (ζ x) * series h₀ x + series p x with hfdef
  have hfi : fderiv ℝ f x (Pi.single i 1) =
      1 + series h₀ x + series (fun n => 2 * π * Complex.I * (n i : ℂ) * p n) x := by
    rw [show f = (ζ + (fun y => conj (ζ y)) * series h₀) + series p from rfl, hf.fderiv]
    simp [hζi, h0i, hPi]
  have hfj : fderiv ℝ f x (Pi.single j 1) =
      Complex.I + -Complex.I * series h₀ x +
        series (fun n => 2 * π * Complex.I * (n j : ℂ) * p n) x := by
    rw [show f = (ζ + (fun y => conj (ζ y)) * series h₀) + series p from rfl, hf.fderiv]
    simp [hζj, h0j, hPj, mul_comm]
  have hgrow : ∀ l : Fin d, RapidDecay fun n => 2 * π * Complex.I * (n l : ℂ) * p n := fun l =>
    hpr.mul (C := 2 * π) (l := 1) fun n => by
      rw [norm_mul]
      simp only [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg Real.pi_pos.le, pow_one]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Complex.norm_intCast, ← Int.norm_eq_abs]
      exact (norm_le_pi_norm n l).trans (by linarith)
  have hsum : ∀ {c : (Fin d → ℤ) → ℂ}, RapidDecay c → Summable fun n => c n * phase n x :=
    fun hc => summable_mul_phase hc.summable_norm x
  have hσh : RapidDecay fun n => σ n * h n := hh.mul (C := 1) (l := 0) fun n => by simpa using hσ n
  have hdbar : dbar i j f x = series h x := by
    rw [dbar, hfi, hfj]
    have e : series h x = series h₀ x +
        ((series (fun n => 2 * π * Complex.I * (n i : ℂ) * p n) x +
          Complex.I * series (fun n => 2 * π * Complex.I * (n j : ℂ) * p n) x) / 2) := by
      simp only [series]
      rw [← tsum_mul_left, ← (hsum (hgrow i)).tsum_add ((hsum (hgrow j)).mul_left _),
        ← tsum_div_const, ← (hsum hh₀r).tsum_add
          (((hsum (hgrow i)).add ((hsum (hgrow j)).mul_left _)).div_const _)]
      refine tsum_congr fun n => ?_
      by_cases hn : n i = 0 ∧ n j = 0
      · simp [hh₀, hp, hn]
      · have hne : ((n i : ℂ) + Complex.I * n j) ≠ 0 := fun h0 => by
            have := hone n hn; rw [h0, norm_zero] at this; linarith
        simp only [hh₀, hp, if_neg hn]
        field_simp
        ring
    rw [e]
    linear_combination (-(series h₀ x) / 2 + 1 / 2) * Complex.I_mul_I
  have hdz : dz i j f x = 1 + series (fun n => σ n * h n) x := by
    rw [dz, hfi, hfj]
    have e : series (fun n => σ n * h n) x =
        (series (fun n => 2 * π * Complex.I * (n i : ℂ) * p n) x -
          Complex.I * series (fun n => 2 * π * Complex.I * (n j : ℂ) * p n) x) / 2 := by
      simp only [series]
      rw [← tsum_mul_left, ← (hsum (hgrow i)).tsum_sub ((hsum (hgrow j)).mul_left _),
        ← tsum_div_const]
      refine tsum_congr fun n => ?_
      by_cases hn : n i = 0 ∧ n j = 0
      · simp [hp, hσdef, multiplier, hn]
      · have hne : ((n i : ℂ) + Complex.I * n j) ≠ 0 := fun h0 => by
          have := hone n hn; rw [h0, norm_zero] at this; linarith
        simp only [hp, hσdef, multiplier, if_neg hn]
        field_simp
    rw [e]
    linear_combination (series h₀ x / 2 - 1 / 2) * Complex.I_mul_I
  have heq : series h x = u x + u x * series (fun n => σ n * h n) x := by
    have hconv : series (conv m fun a => σ a * h a) x =
        series m x * series (fun n => σ n * h n) x :=
      (series_mul_series hm.summable_norm hσh.summable_norm x).symm
    have hcsum : Summable fun n => conv m (fun a => σ a * h a) n * phase n x := by
      refine summable_mul_phase (summable_norm_of_mass_one (ne_top_of_le_ne_top ?_
        (mass_conv_le (by simp) _ _))) x
      refine ENNReal.mul_ne_top h1.ne_top ?_
      have := tsum_enorm_ne_top_iff_summable_norm.2 hσh.summable_norm
      simpa [mass] using this
    rw [← series_coeff hu hs x, ← hmdef, ← hconv, series, series, series,
      ← (hsum hm).tsum_add hcsum]
    refine tsum_congr fun n => ?_
    rw [hhdef, neumann_eq hσ h1 n]
    ring
  refine ⟨?_, ?_⟩
  · rw [hdbar, hdz, heq]; ring
  · rw [hdz]
    have hlt : ‖series (fun n => σ n * h n) x‖ < 1 := by
      refine (norm_series_le hσh.summable_norm x).trans_lt ?_
      have hmass : mass 1 h < 1 := by
        refine (mass_neumann_le hσ (by simp)).trans_lt ?_
        calc mass 1 m * (1 - mass 1 m)⁻¹ ≤ mass 1 m * (1 - 1 / 2)⁻¹ := by gcongr
          _ < 1 / 2 * (1 - 1 / 2)⁻¹ :=
              ENNReal.mul_lt_mul_left (by simp) (by simp [ENNReal.one_sub_inv_two]) hsmall
          _ = 1 := by
              rw [one_div, ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel] <;> norm_num
      have h2 : ENNReal.ofReal (∑' n, ‖σ n * h n‖) < 1 := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg _) hσh.summable_norm]
        have := (mass_mul_le 1 hσ h).trans_lt hmass
        simpa [mass, ofReal_norm] using this
      rwa [ENNReal.ofReal_lt_one] at h2
    intro h0
    rw [eq_neg_of_add_eq_zero_right h0] at hlt
    simp at hlt

end FloerAnalysis.Beltrami
