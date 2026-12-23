/-
The mode coefficients of functions on the strip that decay with their derivatives.
-/
import Canon.Lemmas.FloerAnalysis.CR.Modes
import Canon.Lemmas.FloerAnalysis.Orientation.Model.DecayCalculus
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The mode coefficients along the strip

## Main definitions

* `FloerAnalysis.Orientation.dsWithin`, `FloerAnalysis.Orientation.dtWithin`: the partial
  derivatives within the strip.
* `FloerAnalysis.Orientation.coeffAt n f`: the coefficient of the mode `n` as a function of time.

## Main results

* `FloerAnalysis.Orientation.hasDerivAt_coeffAt`: coefficients commute with `∂/∂t`.
* `FloerAnalysis.Orientation.exists_coeffAt_bound`: for real values on both edges they fall off
  like the inverse square of the mode.
-/

open Set MeasureTheory HeegaardFloer
open scoped ContDiff Topology ComplexConjugate Real

noncomputable section

namespace FloerAnalysis.Orientation

variable {f : ℝ × ℝ → ℂ}

/-- The derivative in the time, within the strip. -/
def dtWithin (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderivWithin ℝ f HeegaardFloer.strip p (0, 1)

/-- The derivative across, within the strip. -/
def dsWithin (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderivWithin ℝ f HeegaardFloer.strip p (1, 0)

/-- The coefficient of the mode `n` at the time `t`. -/
def coeffAt (n : ℤ) (f : ℝ × ℝ → ℂ) (t : ℝ) : ℝ := modeCoeff n fun s => f (s, t)

/-- Decaying to every order. -/
def IsRapid (f : ℝ × ℝ → ℂ) : Prop := ∀ m, IsDecaying m f

theorem IsRapid.dtWithin (hf : IsRapid f) : IsRapid (Orientation.dtWithin f) := fun m =>
  (IsDecaying.fderiv (hf (m + 1))).clm_comp (ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ)))

theorem IsRapid.dsWithin (hf : IsRapid f) : IsRapid (Orientation.dsWithin f) := fun m =>
  (IsDecaying.fderiv (hf (m + 1))).clm_comp (ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ)))

theorem IsRapid.iterate (hf : IsRapid f) (k : ℕ) : IsRapid (Orientation.dtWithin^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.dtWithin

theorem IsRapid.contDiffOn (hf : IsRapid f) : ContDiffOn ℝ ∞ f HeegaardFloer.strip :=
  contDiffOn_infty.2 fun m => (hf m).1

theorem IsRapid.continuousOn (hf : IsRapid f) : ContinuousOn f HeegaardFloer.strip :=
  hf.contDiffOn.continuousOn

theorem IsRapid.differentiableOn (hf : IsRapid f) :
    DifferentiableOn ℝ f HeegaardFloer.strip :=
  hf.contDiffOn.differentiableOn (by simp)

theorem IsRapid.exists_bound (hf : IsRapid f) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ HeegaardFloer.strip, ‖f p‖ ≤ C * Real.exp (-δ * |p.2|) := by
  obtain ⟨-, δ, hδ, C, hC0, hC⟩ := hf 0
  exact ⟨δ, hδ, C, hC0, fun p hp => by simpa using hC 0 le_rfl p hp⟩

theorem mem_strip {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (s, t) ∈ HeegaardFloer.strip :=
  ⟨hs, mem_univ _⟩

theorem continuousOn_slice (hf : ContinuousOn f HeegaardFloer.strip) (t : ℝ) :
    ContinuousOn (fun s => f (s, t)) (Icc 0 1) :=
  hf.comp (Continuous.prodMk continuous_id continuous_const).continuousOn fun _ hs => mem_strip hs

/-- Along a vertical line the derivative is the one in time. -/
theorem hasDerivAt_time (hf : DifferentiableOn ℝ f HeegaardFloer.strip) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun u => f (s, u)) (dtWithin f (s, t)) t := by
  have h : HasDerivWithinAt (fun u : ℝ => (s, u)) ((0 : ℝ), (1 : ℝ)) univ t :=
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  exact hasDerivWithinAt_univ.1
    ((hf _ (mem_strip hs)).hasFDerivWithinAt.comp_hasDerivWithinAt t h fun u _ => mem_strip hs)

/-- Across the strip the derivative is the one in `s`. -/
theorem hasDerivWithinAt_across (hf : DifferentiableOn ℝ f HeegaardFloer.strip) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    HasDerivWithinAt (fun u => f (u, t)) (dsWithin f (s, t)) (Icc 0 1) s := by
  have h : HasDerivWithinAt (fun u : ℝ => (u, t)) ((1 : ℝ), (0 : ℝ)) (Icc 0 1) s :=
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)).hasDerivWithinAt
  exact (hf (s, t) (mem_strip hs)).hasFDerivWithinAt.comp_hasDerivWithinAt s h
    fun u hu => mem_strip hu

/-- A constant linear condition on a vertical line holds for the derivative in time. -/
theorem apply_dtWithin_eq_zero (L : ℂ →L[ℝ] ℝ) (hf : DifferentiableOn ℝ f HeegaardFloer.strip)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : ∀ t, L (f (s, t)) = 0) (t : ℝ) :
    L (dtWithin f (s, t)) = 0 := by
  have h1 := L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_time hf hs t)
  rw [show (⇑L ∘ fun u => f (s, u)) = fun _ => (0 : ℝ) from funext h] at h1
  exact h1.unique (hasDerivAt_const t 0)

theorem im_iterate_eq_zero (hf : IsRapid f) (h : ∀ t, (f (0, t)).im = 0 ∧ (f (1, t)).im = 0)
    (k : ℕ) : ∀ t, (dtWithin^[k] f (0, t)).im = 0 ∧ (dtWithin^[k] f (1, t)).im = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro t
    rw [Function.iterate_succ_apply']
    exact ⟨apply_dtWithin_eq_zero Complex.imCLM (hf.iterate k).differentiableOn
        ⟨le_rfl, zero_le_one⟩ (fun u => (ih u).1) t,
      apply_dtWithin_eq_zero Complex.imCLM (hf.iterate k).differentiableOn
        ⟨zero_le_one, le_rfl⟩ (fun u => (ih u).2) t⟩

/-- A coefficient is bounded by the supremum. -/
theorem abs_modeCoeff_le_sup {u : ℝ → ℂ} {M : ℝ} (hM : ∀ s ∈ Icc (0 : ℝ) 1, ‖u s‖ ≤ M) (n : ℤ) :
    |modeCoeff n u| ≤ M := by
  rw [modeCoeff, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun s hs => ?_).trans
    (by simp)
  rw [uIoc_of_le zero_le_one] at hs
  refine ((Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul, Complex.norm_conj, norm_stripMode, mul_one]
  exact hM s (Ioc_subset_Icc_self hs)

theorem norm_exp_bound {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) {t u : ℝ} (h : |u - t| ≤ 1) :
    C * Real.exp (-δ * |u|) ≤ C * Real.exp δ * Real.exp (-δ * |t|) := by
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  have : |t| ≤ |u| + 1 := by
    have := abs_sub_abs_le_abs_sub t u
    rw [abs_sub_comm] at this
    linarith
  nlinarith

/-- Coefficients commute with the derivative in time. -/
theorem hasDerivAt_coeffAt (hf : IsRapid f) (n : ℤ) (t : ℝ) :
    HasDerivAt (coeffAt n f) (coeffAt n (dtWithin f) t) t := by
  obtain ⟨δ, hδ, C, hC0, hC⟩ := hf.dtWithin.exists_bound
  have hslice : ∀ {g : ℝ × ℝ → ℂ}, ContinuousOn g HeegaardFloer.strip → ∀ u,
      ContinuousOn (fun s => (g (s, u) * conj (stripMode n s)).re) (Icc 0 1) := fun hg u =>
    Complex.continuous_re.comp_continuousOn ((continuousOn_slice hg u).mul
      (Complex.continuous_conj.comp (continuous_stripMode n)).continuousOn)
  have hmeas : ∀ {g : ℝ × ℝ → ℂ}, ContinuousOn g HeegaardFloer.strip → ∀ u,
      AEStronglyMeasurable (fun s => (g (s, u) * conj (stripMode n s)).re)
        (volume.restrict (uIoc (0 : ℝ) 1)) := fun hg u => by
    rw [uIoc_of_le zero_le_one]
    exact ((hslice hg u).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u s => (f (s, u) * conj (stripMode n s)).re)
    (F' := fun u s => (dtWithin f (s, u) * conj (stripMode n s)).re)
    (bound := fun _ => C) (Filter.univ_mem' fun _ => trivial : (univ : Set ℝ) ∈ 𝓝 t)
    (Filter.Eventually.of_forall fun u => hmeas hf.continuousOn u)
    ((hslice hf.continuousOn t).intervalIntegrable_of_Icc zero_le_one)
    (hmeas hf.dtWithin.continuousOn t) (Filter.Eventually.of_forall fun s hs u _ => ?_)
    intervalIntegrable_const (Filter.Eventually.of_forall fun s hs u _ => ?_)).2
  · rw [uIoc_of_le zero_le_one] at hs
    refine (Real.norm_eq_abs _).trans_le ((Complex.abs_re_le_norm _).trans ?_)
    rw [norm_mul, Complex.norm_conj, norm_stripMode, mul_one]
    refine (hC _ (mem_strip (Ioc_subset_Icc_self hs))).trans (mul_le_of_le_one_right hC0 ?_)
    exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg u])
  · rw [uIoc_of_le zero_le_one] at hs
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_time hf.differentiableOn (Ioc_subset_Icc_self hs) u).mul_const _)

theorem continuous_coeffAt (hf : IsRapid f) (n : ℤ) : Continuous (coeffAt n f) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_coeffAt hf n t).continuousAt

theorem iteratedDeriv_coeffAt (hf : IsRapid f) (n : ℤ) (k : ℕ) :
    iteratedDeriv k (coeffAt n f) = coeffAt n (dtWithin^[k] f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    funext t
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact (hasDerivAt_coeffAt (hf.iterate k) n t).deriv

theorem contDiff_coeffAt (hf : IsRapid f) (n : ℤ) : ContDiff ℝ ∞ (coeffAt n f) :=
  contDiff_of_differentiable_iteratedDeriv fun k _ => by
    rw [iteratedDeriv_coeffAt hf n k]
    exact fun t => (hasDerivAt_coeffAt (hf.iterate k) n t).differentiableAt

/-- For real values at both ends the coefficient is bounded by the inverse square of the mode. -/
theorem abs_modeCoeff_le_sq {u u' u'' : ℝ → ℂ} (hu : ContinuousOn u (Icc 0 1))
    (hu' : ContinuousOn u' (Icc 0 1)) (hu'' : ContinuousOn u'' (Icc 0 1))
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' s) (Icc 0 1) s)
    (hd' : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u' (u'' s) (Icc 0 1) s)
    (h0 : (u 0).im = 0) (h1 : (u 1).im = 0) {M : ℝ} (hM' : ∀ s ∈ Icc (0 : ℝ) 1, ‖u' s‖ ≤ M)
    (hM'' : ∀ s ∈ Icc (0 : ℝ) 1, ‖u'' s‖ ≤ M) {n : ℤ} (hn : n ≠ 0) :
    |modeCoeff n u| ≤ 3 * M / (π * n) ^ 2 := by
  set w : ℝ := π * n with hw
  have hw0 : w ≠ 0 := mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.2 hn)
  set Φ : ℝ → ℝ := fun s =>
    ((u s * (Complex.I / w) + u' s / ((w : ℂ) ^ 2)) * conj (stripMode n s)).re with hΦ
  have hΦd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt Φ
      ((u s * conj (stripMode n s)).re + (u'' s * conj (stripMode n s)).re / w ^ 2) s := fun s hs => by
    have hI := Icc_mem_nhds hs.1 hs.2
    have hs' := Ioo_subset_Icc_self hs
    have he : HasDerivAt (fun x => conj (stripMode n x))
        (conj ((w : ℝ) * Complex.I * stripMode n s)) s :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_stripMode n s)
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      ((((hd s hs').hasDerivAt hI).mul_const (Complex.I / (w : ℂ))).add
        (((hd' s hs').hasDerivAt hI).div_const ((w : ℂ) ^ 2)) |>.mul he)
    refine h.congr_deriv ?_
    have hwc : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hw0
    have e : (u' s * (Complex.I / w) + u'' s / (w : ℂ) ^ 2) * conj (stripMode n s) +
        (u s * (Complex.I / w) + u' s / (w : ℂ) ^ 2) * conj ((w : ℂ) * Complex.I * stripMode n s) =
        u s * conj (stripMode n s) + u'' s * conj (stripMode n s) / (w : ℂ) ^ 2 := by
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      field_simp
      linear_combination -(u s * conj (stripMode n s) * (w : ℂ) ^ 2) * Complex.I_sq
    rw [Complex.reCLM_apply, Pi.add_apply, e, Complex.add_re, ← Complex.ofReal_pow, Complex.div_ofReal_re]
  have hcs : ContinuousOn (fun s => conj (stripMode n s)) (Icc 0 1) :=
    (Complex.continuous_conj.comp (continuous_stripMode n)).continuousOn
  have hΦc : ContinuousOn Φ (Icc 0 1) := Complex.continuous_re.comp_continuousOn
    (((hu.mul continuousOn_const).add (hu'.div_const _)).mul hcs)
  have hc1 : ContinuousOn (fun s => (u s * conj (stripMode n s)).re) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn (hu.mul hcs)
  have hc2 : ContinuousOn (fun s => (u'' s * conj (stripMode n s)).re / w ^ 2) (Icc 0 1) :=
    (Complex.continuous_re.comp_continuousOn (hu''.mul hcs)).div_const _
  have hi1 := hc1.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hi2 := hc2.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hΦc hΦd
    (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_div] at hftc
  have hedge : ∀ x ∈ Icc (0 : ℝ) 1, (u x).im = 0 → (stripMode n x).im = 0 →
      |Φ x| ≤ M / w ^ 2 := fun x hx hux hex => by
    have e : Φ x = (u' x).re / w ^ 2 * (stripMode n x).re := by
      simp [hΦ, ← Complex.ofReal_pow, Complex.mul_re, hux, hex, Complex.div_ofReal_re]
    rw [e, abs_mul, abs_div, abs_of_nonneg (sq_nonneg w)]
    have h1 : |(stripMode n x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (norm_stripMode n x).le
    refine (mul_le_of_le_one_right (by positivity) h1).trans ?_
    gcongr
    exact (Complex.abs_re_le_norm _).trans (hM' x hx)
  have hb0 := hedge 0 ⟨le_rfl, zero_le_one⟩ h0 (im_stripMode_left n)
  have hb1 := hedge 1 ⟨zero_le_one, le_rfl⟩ h1 (im_stripMode_right n)
  have hb2 := abs_modeCoeff_le_sup hM'' n
  rw [← modeCoeff] at hftc
  have e : modeCoeff n u = Φ 1 - Φ 0 - modeCoeff n u'' / w ^ 2 := by
    simp only [modeCoeff] at hftc ⊢
    linarith
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  rw [abs_div, abs_of_nonneg (sq_nonneg w)]
  have h3 : |modeCoeff n u''| / w ^ 2 ≤ M / w ^ 2 := by gcongr
  have h4 : 3 * M / w ^ 2 = M / w ^ 2 + M / w ^ 2 + M / w ^ 2 := by ring
  linarith

/-- For real values on both edges the coefficients are bounded by the inverse square of the mode,
decaying in time. -/
theorem exists_coeffAt_bound (hf : IsRapid f)
    (h : ∀ t, (f (0, t)).im = 0 ∧ (f (1, t)).im = 0) :
    ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (t : ℝ),
      |coeffAt n f t| ≤ C / (|(n : ℝ)| + 1) ^ 2 * Real.exp (-δ * |t|) := by
  obtain ⟨δ₀, hδ₀, C₀, hC₀, b₀⟩ := hf.exists_bound
  obtain ⟨δ₁, hδ₁, C₁, hC₁, b₁⟩ := hf.dsWithin.exists_bound
  obtain ⟨δ₂, hδ₂, C₂, hC₂, b₂⟩ := hf.dsWithin.dsWithin.exists_bound
  set δ := min δ₀ (min δ₁ δ₂)
  set C := C₀ + C₁ + C₂
  refine ⟨δ, lt_min hδ₀ (lt_min hδ₁ hδ₂), 4 * C, by positivity, fun n t => ?_⟩
  have mono : ∀ {g : ℝ × ℝ → ℂ} {δ' C' : ℝ}, δ ≤ δ' → 0 ≤ C' → C' ≤ C →
      (∀ p ∈ HeegaardFloer.strip, ‖g p‖ ≤ C' * Real.exp (-δ' * |p.2|)) → ∀ s ∈ Icc (0 : ℝ) 1,
      ‖g (s, t)‖ ≤ C * Real.exp (-δ * |t|) := fun hd h0 hle hb s hs => by
    refine (exp_bound_mono hd t (hb _ (mem_strip hs))).trans ?_
    rw [abs_of_nonneg h0]
    gcongr
  have m₀ := mono (min_le_left _ _) hC₀ (by linarith) b₀
  have m₁ := mono ((min_le_right _ _).trans (min_le_left _ _)) hC₁ (by linarith) b₁
  have m₂ := mono ((min_le_right _ _).trans (min_le_right _ _)) hC₂ (by linarith) b₂
  rcases eq_or_ne n 0 with rfl | hn
  · refine (abs_modeCoeff_le_sup m₀ 0).trans ?_
    simp only [Int.cast_zero, abs_zero, zero_add, one_pow, div_one]
    gcongr
    linarith [show 0 ≤ C from by positivity]
  · refine (abs_modeCoeff_le_sq (continuousOn_slice hf.continuousOn t)
      (continuousOn_slice hf.dsWithin.continuousOn t)
      (continuousOn_slice hf.dsWithin.dsWithin.continuousOn t)
      (fun s hs => hasDerivWithinAt_across hf.differentiableOn hs t)
      (fun s hs => hasDerivWithinAt_across hf.dsWithin.differentiableOn hs t)
      (h t).1 (h t).2 m₁ m₂ hn).trans ?_
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
    have h3 : 3 / (π * n) ^ 2 ≤ 4 / (|(n : ℝ)| + 1) ^ 2 := by
      rw [mul_pow, ← sq_abs (n : ℝ), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_gt_three, mul_le_mul hn1 hn1 zero_le_one (abs_nonneg _),
        mul_nonneg (sq_nonneg |(n : ℝ)|) (show (0 : ℝ) ≤ π ^ 2 - 3 by nlinarith [Real.pi_gt_three])]
    calc 3 * (C * Real.exp (-δ * |t|)) / (π * n) ^ 2
        = 3 / (π * n) ^ 2 * (C * Real.exp (-δ * |t|)) := by ring
      _ ≤ 4 / (|(n : ℝ)| + 1) ^ 2 * (C * Real.exp (-δ * |t|)) := by gcongr
      _ = _ := by ring

end FloerAnalysis.Orientation
