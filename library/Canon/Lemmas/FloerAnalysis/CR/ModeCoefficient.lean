/-
The Cauchy-Riemann equation in the coefficients of the modes, for weak derivatives.
-/
import Canon.Lemmas.FloerAnalysis.CR.Modes
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The Cauchy-Riemann equation in the coefficients of the modes

For a map `u` continuous on the closed strip, real on both edges, with weak derivatives in the open
strip, the coefficient of `-i (∂_s u + i ∂_t u)` on a mode `n` is `c' + π n c` in the sense of
distributions, `c` being the coefficient of `u`.

## Main result

* `FloerAnalysis.integral_mode_weak_dbar`.
-/

open Set MeasureTheory Filter HeegaardFloer
open scoped ContDiff Topology ComplexConjugate Real

noncomputable section

namespace FloerAnalysis

/-- The interior of the strip. -/
lemma interior_strip_eq : interior strip = Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
  rw [strip, interior_prod_eq, interior_Icc, interior_univ]

/-- The strip is closed. -/
lemma isClosed_strip' : IsClosed strip := isClosed_Icc.prod isClosed_univ

/-- A continuous compactly supported function times a map continuous on the strip is integrable. -/
lemma integrable_mul_of_continuousOn_strip {W u : ℝ × ℝ → ℂ} (hW : Continuous W)
    (hW' : HasCompactSupport W) (hu : ContinuousOn u strip) :
    Integrable (fun x => W x * u x) (volume.restrict strip) := by
  have h : IntegrableOn (fun x => W x * u x) (strip ∩ tsupport W) volume :=
    ContinuousOn.integrableOn_compact (hW'.isCompact.inter_left isClosed_strip')
      (hW.continuousOn.mul (hu.mono inter_subset_left))
  exact h.of_forall_sdiff_eq_zero isClosed_strip'.measurableSet fun x hx => by
    have : W x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx.2 ⟨hx.1, h⟩
    simp [this]

/-- The derivative along a coordinate is the derivative of the slice. -/
lemma fderiv_apply_slices {W : ℝ × ℝ → ℂ} {x : ℝ × ℝ} (hW : DifferentiableAt ℝ W x) :
    HasDerivAt (fun s => W (s, x.2)) (fderiv ℝ W x (1, 0)) x.1 ∧
      HasDerivAt (fun t => W (x.1, t)) (fderiv ℝ W x (0, 1)) x.2 := by
  constructor
  · exact hW.hasFDerivAt.comp_hasDerivAt_of_eq x.1
      ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)) rfl
  · exact hW.hasFDerivAt.comp_hasDerivAt_of_eq x.2
      ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)) rfl

/-- Weak derivatives on the strip may be tested against complex test functions. -/
lemma integral_complex_test {u g : ℝ × ℝ → ℂ} {v : ℝ × ℝ}
    (hu : ContinuousOn u strip) (hg : LocallyIntegrable g (volume.restrict strip))
    (h : ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ interior strip →
      ∫ x in strip, w x • g x = -∫ x in strip, fderiv ℝ w x v • u x)
    {W : ℝ × ℝ → ℂ} (hW : ContDiff ℝ ∞ W) (hW' : HasCompactSupport W)
    (hsupp : tsupport W ⊆ interior strip) :
    ∫ x in strip, W x * g x = -∫ x in strip, fderiv ℝ W x v * u x := by
  have hre : ContDiff ℝ ∞ fun x => (W x).re := Complex.reCLM.contDiff.comp hW
  have him : ContDiff ℝ ∞ fun x => (W x).im := Complex.imCLM.contDiff.comp hW
  have hre' : HasCompactSupport fun x => (W x).re := hW'.comp_left Complex.zero_re
  have him' : HasCompactSupport fun x => (W x).im := hW'.comp_left Complex.zero_im
  have h1 := h _ hre hre' ((tsupport_comp_subset Complex.zero_re W).trans hsupp)
  have h2 := h _ him him' ((tsupport_comp_subset Complex.zero_im W).trans hsupp)
  simp only [Complex.real_smul] at h1 h2
  have hd : ∀ x, fderiv ℝ W x v =
      (fderiv ℝ (fun y => (W y).re) x v : ℂ) + Complex.I * fderiv ℝ (fun y => (W y).im) x v := by
    intro x
    have hx := (hW.differentiable (by simp) x).hasFDerivAt
    have e1 : fderiv ℝ (fun y => (W y).re) x = Complex.reCLM.comp (fderiv ℝ W x) :=
      (Complex.reCLM.hasFDerivAt.comp x hx).fderiv
    have e2 : fderiv ℝ (fun y => (W y).im) x = Complex.imCLM.comp (fderiv ℝ W x) :=
      (Complex.imCLM.hasFDerivAt.comp x hx).fderiv
    rw [e1, e2]
    simp [mul_comm Complex.I]
  have hWx : ∀ x, W x = ((W x).re : ℂ) + Complex.I * (W x).im := fun x => by
    rw [mul_comm, Complex.re_add_im]
  have hI : ∀ {w : ℝ × ℝ → ℝ}, Continuous w → HasCompactSupport w →
      Integrable (fun x => (w x : ℂ) * g x) (volume.restrict strip) := fun {w} hw hw' => by
    have := hg.integrable_smul_left_of_hasCompactSupport hw hw'
    simpa only [Complex.real_smul] using this
  have hJ : ∀ {w : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ w → HasCompactSupport w →
      Integrable (fun x => (fderiv ℝ w x v : ℂ) * u x) (volume.restrict strip) := fun {w} hw hw' =>
    integrable_mul_of_continuousOn_strip
      (Complex.continuous_ofReal.comp ((hw.continuous_fderiv (by simp)).clm_apply continuous_const))
      ((hw'.fderiv_apply ℝ v).comp_left Complex.ofReal_zero) hu
  calc ∫ x in strip, W x * g x
      = ∫ x in strip, ((W x).re : ℂ) * g x + Complex.I * (((W x).im : ℂ) * g x) := by
        congr 1; funext x; conv_lhs => rw [hWx x]
        ring
    _ = -(∫ x in strip, (fderiv ℝ (fun y => (W y).re) x v : ℂ) * u x) +
        Complex.I * -(∫ x in strip, (fderiv ℝ (fun y => (W y).im) x v : ℂ) * u x) := by
        rw [integral_add (hI hre.continuous hre') ((hI him.continuous him').const_mul _),
          integral_const_mul, h1, h2]
    _ = -∫ x in strip, (fderiv ℝ (fun y => (W y).re) x v : ℂ) * u x +
          Complex.I * ((fderiv ℝ (fun y => (W y).im) x v : ℂ) * u x) := by
        rw [integral_add (hJ hre hre') ((hJ him him').const_mul _), integral_const_mul]
        ring
    _ = -∫ x in strip, fderiv ℝ W x v * u x := by
        congr 2; funext x; rw [hd x]; ring

/-- A smooth cutoff vanishing at distance `1/k` from the ends of the interval, equal to one at
distance `2/k`. -/
def intervalCutoff (k : ℕ) (s : ℝ) : ℝ :=
  Real.smoothTransition ((k : ℝ) * s - 1) * Real.smoothTransition ((k : ℝ) * (1 - s) - 1)

/-- The cutoff is smooth. -/
lemma contDiff_intervalCutoff (k : ℕ) : ContDiff ℝ ∞ (intervalCutoff k) := by
  unfold intervalCutoff
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- The cutoff takes values in the unit interval. -/
lemma abs_intervalCutoff_le (k : ℕ) (s : ℝ) : |intervalCutoff k s| ≤ 1 := by
  rw [intervalCutoff, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The cutoff vanishes off the middle of the interval. -/
lemma intervalCutoff_eq_zero {k : ℕ} {s : ℝ} (h : (k : ℝ) * s ≤ 1 ∨ (k : ℝ) * (1 - s) ≤ 1) :
    intervalCutoff k s = 0 := by
  rcases h with h | h <;>
    simp [intervalCutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]

/-- The cutoff is one on the middle of the interval. -/
lemma intervalCutoff_eq_one {k : ℕ} {s : ℝ} (h : 2 ≤ (k : ℝ) * s) (h' : 2 ≤ (k : ℝ) * (1 - s)) :
    intervalCutoff k s = 1 := by
  simp [intervalCutoff, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (k : ℝ) * s - 1),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ (k : ℝ) * (1 - s) - 1)]

/-- The derivative of the cutoff is of order `k`. -/
lemma exists_abs_deriv_intervalCutoff_le :
    ∃ C, ∀ k : ℕ, ∀ s : ℝ, |deriv (intervalCutoff k) s| ≤ C * k := by
  have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  have hz : ∀ x ∉ Icc (0 : ℝ) 1, deriv Real.smoothTransition x = 0 := fun x hx => by
    rcases not_and_or.1 hx with h | h
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        (eventually_lt_nhds (not_le.1 h)).mono fun y hy =>
          Real.smoothTransition.zero_of_nonpos hy.le
      rw [this.deriv_eq, deriv_const]
    · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
        (eventually_gt_nhds (not_le.1 h)).mono fun y hy =>
          Real.smoothTransition.one_of_one_le hy.le
      rw [this.deriv_eq, deriv_const]
  obtain ⟨C, hC⟩ := (hc.continuous_deriv le_rfl).bounded_above_of_compact_support
    (HasCompactSupport.intro isCompact_Icc hz)
  refine ⟨2 * C, fun k s => ?_⟩
  have hd : Differentiable ℝ Real.smoothTransition := hc.differentiable one_ne_zero
  have h1 : HasDerivAt (fun x => Real.smoothTransition ((k : ℝ) * x - 1))
      (deriv Real.smoothTransition ((k : ℝ) * s - 1) * k) s :=
    (hd _).hasDerivAt.comp s (((hasDerivAt_id s).const_mul (k : ℝ)).sub_const 1 |>.congr_deriv
      (mul_one _))
  have h2 : HasDerivAt (fun x => Real.smoothTransition ((k : ℝ) * (1 - x) - 1))
      (deriv Real.smoothTransition ((k : ℝ) * (1 - s) - 1) * (-k)) s :=
    (hd _).hasDerivAt.comp s ((((hasDerivAt_id s).const_sub 1).const_mul (k : ℝ)).sub_const 1
      |>.congr_deriv (by ring))
  have hC' : ∀ x, |deriv Real.smoothTransition x| ≤ C := hC
  rw [show intervalCutoff k = fun x => Real.smoothTransition ((k : ℝ) * x - 1) *
    Real.smoothTransition ((k : ℝ) * (1 - x) - 1) from rfl, (h1.fun_mul h2).deriv]
  refine (abs_add_le _ _).trans ?_
  rw [two_mul, add_mul]
  refine add_le_add ?_ ?_ <;>
  · simp only [abs_mul, abs_neg, Nat.abs_cast, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    first
    | exact (mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)).trans
        (mul_le_mul_of_nonneg_right (hC' _) (Nat.cast_nonneg k))
    | exact (mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)).trans
        (mul_le_mul_of_nonneg_right (hC' _) (Nat.cast_nonneg k))

/-- A continuous map of the strip vanishing on both edges and off a band of finite height has
small integrals against the derivatives of the cutoffs. -/
lemma tendsto_integral_deriv_cutoff {G : ℝ × ℝ → ℝ} (hG : ContinuousOn G strip)
    (hedge : ∀ t, G (0, t) = 0 ∧ G (1, t) = 0) {R : ℝ} (hR : ∀ x, R < |x.2| → G x = 0) :
    Tendsto (fun k => ∫ x in strip, deriv (intervalCutoff k) x.1 * G x) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_abs_deriv_intervalCutoff_le
  have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 1 0)
  set S : ℝ := max R 0 + 1
  have hS : R < S := by linarith [le_max_left R 0]
  have hS0 : 0 < S := by linarith [le_max_right R 0]
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-S) S
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKs : K ⊆ strip := prod_mono Subset.rfl (subset_univ _)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hG.mono hKs)) (ε / (8 * C * S + 1)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 4 (2 / δ))
  refine ⟨N, fun k hk => ?_⟩
  have hk4 : (4 : ℝ) < k :=
    ((le_max_left _ _).trans_lt hN).trans_le (Nat.cast_le.2 hk)
  have hkδ : 2 / δ < k := ((le_max_right _ _).trans_lt hN).trans_le (Nat.cast_le.2 hk)
  have hk0 : (0 : ℝ) < k := by linarith
  set r : ℝ := 2 / k
  have hr0 : 0 < r := by positivity
  have hrδ : r < δ := by
    rw [div_lt_iff₀ hk0]
    rw [div_lt_iff₀ hδ] at hkδ
    linarith
  have hr1 : r < 1 / 2 := by
    rw [div_lt_iff₀ hk0]; linarith
  set B : Set (ℝ × ℝ) := (Icc 0 r ∪ Icc (1 - r) 1) ×ˢ Icc (-S) S
  have hBK : B ⊆ K := prod_mono (union_subset (Icc_subset_Icc_right (by linarith))
    (Icc_subset_Icc_left (by linarith))) Subset.rfl
  have hzero : ∀ x ∈ strip \ B, deriv (intervalCutoff k) x.1 * G x = 0 := by
    rintro ⟨s, t⟩ ⟨hs, hB⟩
    by_cases ht : t ∈ Icc (-S) S
    · have hs0 : r < s ∧ s < 1 - r := by
        constructor <;> by_contra h' <;> apply hB
        · exact ⟨Or.inl ⟨hs.1.1, not_lt.1 h'⟩, ht⟩
        · exact ⟨Or.inr ⟨not_lt.1 h', hs.1.2⟩, ht⟩
      have he : intervalCutoff k =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hs0.1 hs0.2] with y hy
        have e : (k : ℝ) * r = 2 := mul_div_cancel₀ _ hk0.ne'
        exact intervalCutoff_eq_one (e ▸ (mul_le_mul_of_nonneg_left hy.1.le hk0.le))
          (e ▸ (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hk0.le))
      simp [he.deriv_eq]
    · have : R < |t| := lt_of_lt_of_le hS (not_lt.1 fun h => ht (abs_le.1 h.le))
      simp [hR (s, t) this]
  have hBm : MeasurableSet B :=
    (measurableSet_Icc.union measurableSet_Icc).prod measurableSet_Icc
  have hvol : volume.real B ≤ 2 * r * (2 * S) := by
    rw [Measure.volume_eq_prod, measureReal_prod_prod]
    refine mul_le_mul ((measureReal_union_le _ _).trans ?_) ?_ measureReal_nonneg (by positivity)
    · simp [Real.volume_real_Icc_of_le hr0.le, Real.volume_real_Icc_of_le
        (by linarith : 1 - r ≤ 1), two_mul]
    · rw [Real.volume_real_Icc_of_le (by linarith)]; linarith
  have hBfin : volume B < ⊤ := (measure_mono hBK).trans_lt hK.measure_lt_top
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_strip'.measurableSet
    (hBK.trans hKs) hzero, dist_zero_right]
  refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const (C := C * k * (ε / (8 * C * S + 1)))
    hBfin fun x hx => ?_) ?_
  · rw [norm_mul]
    refine mul_le_mul (hC k x.1) ?_ (norm_nonneg _) (mul_nonneg hC0 hk0.le)
    obtain ⟨s, t⟩ := x
    have hxK := hBK hx
    rcases hx.1 with h | h
    · have h0 : ((0 : ℝ), t) ∈ K := ⟨⟨le_rfl, zero_le_one⟩, hx.2⟩
      have := (hu (s, t) hxK (0, t) h0 (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
          abs_of_nonneg h.1]
        linarith [h.2])).le
      simpa [Real.dist_eq, (hedge t).1, Real.norm_eq_abs] using this
    · have h0 : ((1 : ℝ), t) ∈ K := ⟨⟨zero_le_one, le_rfl⟩, hx.2⟩
      have := (hu (s, t) hxK (1, t) h0 (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_sub_comm,
          abs_of_nonneg (by linarith [h.2])]
        linarith [h.1])).le
      simpa [Real.dist_eq, (hedge t).2, Real.norm_eq_abs] using this
  · calc C * k * (ε / (8 * C * S + 1)) * volume.real B
        ≤ C * k * (ε / (8 * C * S + 1)) * (2 * r * (2 * S)) :=
          mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = 8 * C * S * ε / (8 * C * S + 1) := by
          simp only [r]; field_simp; ring
      _ < ε := by
          rw [div_lt_iff₀ (by positivity)]; linarith

/-- **The equation of a mode.**  Against a test function `φ` of the time, the coefficient of
`-i (∂_s u + i ∂_t u)` on the mode `n` gives that of `u` tested against `π n φ - φ'`. -/
theorem integral_mode_weak_dbar {u us ut : ℝ × ℝ → ℂ} (hu : ContinuousOn u strip)
    (hus : LocallyIntegrable us (volume.restrict strip))
    (hut : LocallyIntegrable ut (volume.restrict strip))
    (h₁ : ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ interior strip →
      ∫ x in strip, w x • us x = -∫ x in strip, fderiv ℝ w x (1, 0) • u x)
    (h₂ : ∀ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ interior strip →
      ∫ x in strip, w x • ut x = -∫ x in strip, fderiv ℝ w x (0, 1) • u x)
    (hreal : ∀ t, (u (0, t)).im = 0 ∧ (u (1, t)).im = 0) (n : ℤ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφ' : HasCompactSupport φ) :
    ∫ x in strip, φ x.2 * ((-Complex.I * (us x + Complex.I * ut x)) * conj (stripMode n x.1)).re =
      ∫ x in strip, (π * n * φ x.2 - deriv φ x.2) * (u x * conj (stripMode n x.1)).re := by
  obtain ⟨R, hR⟩ := hφ'.isCompact.isBounded.subset_closedBall 0
  have hsupp : ∀ t, R < |t| → φ t = 0 ∧ deriv φ t = 0 := fun t ht => by
    have h : t ∉ tsupport φ := fun h => by
      have := mem_closedBall_zero_iff.1 (hR h)
      rw [Real.norm_eq_abs] at this
      linarith
    refine ⟨image_eq_zero_of_notMem_tsupport h, ?_⟩
    have he : φ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.1 h
    rw [he.deriv_eq, deriv_const]
  set K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hmode : ∀ m : ℤ, ContDiff ℝ ∞ fun x : ℝ × ℝ => stripMode m x.1 := fun m =>
    Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (by fun_prop : ContDiff ℝ ∞ fun x : ℝ × ℝ => π * m * x.1)).mul contDiff_const)
  let W : ℕ → ℝ × ℝ → ℂ := fun k x =>
    ((intervalCutoff k x.1 * φ x.2 : ℝ) : ℂ) * stripMode (-n) x.1
  have hWd : ∀ k, ContDiff ℝ ∞ (W k) := fun k =>
    (Complex.ofRealCLM.contDiff.comp (((contDiff_intervalCutoff k).comp contDiff_fst).mul
      (hφ.comp contDiff_snd))).mul (hmode (-n))
  have hWs : ∀ k : ℕ, 0 < k →
      HasCompactSupport (W k) ∧ tsupport (W k) ⊆ interior strip := fun k hk => by
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 hk
    set A : Set (ℝ × ℝ) := Icc (1 / (k : ℝ)) (1 - 1 / (k : ℝ)) ×ˢ Icc (-R) R
    have hz : ∀ x ∉ A, W k x = 0 := fun x hx => by
      by_cases ht : x.2 ∈ Icc (-R) R
      · have h : (k : ℝ) * x.1 ≤ 1 ∨ (k : ℝ) * (1 - x.1) ≤ 1 := by
          rcases not_and_or.1 (fun h => hx ⟨h, ht⟩ : ¬(1 / (k : ℝ) ≤ x.1 ∧
            x.1 ≤ 1 - 1 / (k : ℝ))) with h | h
          · left
            have := (lt_div_iff₀ hk0).1 (not_le.1 h)
            linarith
          · right
            have := (lt_div_iff₀ hk0).1 (by linarith [not_le.1 h] : 1 - x.1 < 1 / (k : ℝ))
            linarith
        simp [W, intervalCutoff_eq_zero h]
      · simp [W, (hsupp x.2 (not_le.1 fun h => ht (abs_le.1 h))).1]
    refine ⟨HasCompactSupport.intro (isCompact_Icc.prod isCompact_Icc) hz, ?_⟩
    refine (closure_minimal (fun x hx => by_contra fun h => Function.mem_support.1 hx (hz x h))
      (isClosed_Icc.prod isClosed_Icc)).trans ?_
    rw [interior_strip_eq]
    have : 0 < 1 / (k : ℝ) := by positivity
    exact prod_mono (fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩) (subset_univ _)
  have hWder : ∀ k x, fderiv ℝ (W k) x (1, 0) =
      ((deriv (intervalCutoff k) x.1 * φ x.2 : ℝ) : ℂ) * stripMode (-n) x.1 +
        ((intervalCutoff k x.1 * φ x.2 : ℝ) : ℂ) *
          ((π * (-n : ℤ) : ℝ) * Complex.I * stripMode (-n) x.1) ∧
      fderiv ℝ (W k) x (0, 1) =
        ((intervalCutoff k x.1 * deriv φ x.2 : ℝ) : ℂ) * stripMode (-n) x.1 := fun k x => by
    obtain ⟨hs, ht⟩ := fderiv_apply_slices (W := W k) (x := x) ((hWd k).differentiable (by simp) x)
    refine ⟨hs.unique ?_, ht.unique ?_⟩
    · exact ((((contDiff_intervalCutoff k).differentiable (by simp) x.1).hasDerivAt.mul_const
        (φ x.2)).ofReal_comp).mul (hasDerivAt_stripMode (-n) x.1)
    · exact (((hφ.differentiable (by simp) x.2).hasDerivAt.const_mul
        (intervalCutoff k x.1)).ofReal_comp).mul_const (stripMode (-n) x.1)
  -- the three integrands
  set F₀ : ℝ × ℝ → ℝ := fun x =>
    φ x.2 * ((-Complex.I * (us x + Complex.I * ut x)) * conj (stripMode n x.1)).re
  set F₁ : ℝ × ℝ → ℝ := fun x =>
    (π * n * φ x.2 - deriv φ x.2) * (u x * conj (stripMode n x.1)).re
  set G : ℝ × ℝ → ℝ := fun x => φ x.2 * (u x * conj (stripMode n x.1)).im
  have hsm : MeasurableSet strip := isClosed_strip'.measurableSet
  have hmeas : ∀ {F : ℝ × ℝ → ℝ}, IntegrableOn F K volume → (∀ x, R < |x.2| → F x = 0) →
      Integrable F (volume.restrict strip) := fun {F} hF hF0 =>
    hF.of_forall_sdiff_eq_zero hsm fun x hx => hF0 x (not_le.1 fun h' => hx.2 ⟨hx.1.1, abs_le.1 h'⟩)
  have hKs : K ⊆ strip := prod_mono Subset.rfl (subset_univ _)
  have hmu : ContinuousOn (fun x : ℝ × ℝ => u x * conj (stripMode n x.1)) K :=
    (hu.mono hKs).mul (by fun_prop)
  have iloc : ∀ {f : ℝ × ℝ → ℂ}, LocallyIntegrable f (volume.restrict strip) →
      IntegrableOn f K volume := fun {f} hf => by
    have h : IntegrableOn f K (volume.restrict strip) := hf.integrableOn_isCompact hK
    rwa [IntegrableOn, Measure.restrict_restrict hK.measurableSet,
      inter_eq_left.2 hKs] at h
  have i0 : Integrable F₀ (volume.restrict strip) := by
    refine hmeas ?_ fun x hx => by simp [F₀, (hsupp x.2 hx).1]
    refine IntegrableOn.continuousOn_mul (hφ.continuous.comp continuous_snd).continuousOn ?_ hK
    have h : IntegrableOn (fun x => -Complex.I * (us x + Complex.I * ut x)) K volume :=
      ((iloc hus).add ((iloc hut).const_mul Complex.I)).const_mul _
    exact (h.mul_continuousOn (by fun_prop) hK).re
  have hφd : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have i1 : Integrable F₁ (volume.restrict strip) := by
    refine hmeas (ContinuousOn.integrableOn_compact hK ?_) fun x hx => by
      simp [F₁, (hsupp x.2 hx).1, (hsupp x.2 hx).2]
    exact (by fun_prop : Continuous fun x : ℝ × ℝ => π * n * φ x.2 - deriv φ x.2).continuousOn.mul
      (Complex.continuous_re.comp_continuousOn hmu)
  have hG : ContinuousOn G strip :=
    (hφ.continuous.comp continuous_snd).continuousOn.mul
      (Complex.continuous_im.comp_continuousOn (hu.mul (by fun_prop)))
  have hη : ∀ k, Continuous fun x : ℝ × ℝ => intervalCutoff k x.1 := fun k =>
    (contDiff_intervalCutoff k).continuous.comp continuous_fst
  have hηd : ∀ k, Continuous fun x : ℝ × ℝ => deriv (intervalCutoff k) x.1 := fun k =>
    ((contDiff_intervalCutoff k).continuous_deriv (by simp)).comp continuous_fst
  have iη : ∀ {F : ℝ × ℝ → ℝ}, Integrable F (volume.restrict strip) → ∀ k,
      Integrable (fun x => intervalCutoff k x.1 * F x) (volume.restrict strip) := fun hF k =>
    hF.bdd_mul (hη k).aestronglyMeasurable
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (abs_intervalCutoff_le k x.1))
  have i2 : ∀ k, Integrable (fun x => deriv (intervalCutoff k) x.1 * G x)
      (volume.restrict strip) := fun k =>
    hmeas (ContinuousOn.integrableOn_compact hK ((hηd k).continuousOn.mul (hG.mono hKs)))
      fun x hx => by simp [G, (hsupp x.2 hx).1]
  have hid : ∀ k : ℕ, 0 < k → ∫ x in strip, intervalCutoff k x.1 * F₀ x =
      (∫ x in strip, intervalCutoff k x.1 * F₁ x) -
        ∫ x in strip, deriv (intervalCutoff k) x.1 * G x := fun k hk => by
    obtain ⟨hc, hs⟩ := hWs k hk
    have e1 := integral_complex_test hu hus h₁ (hWd k) hc hs
    have e2 := integral_complex_test hu hut h₂ (hWd k) hc hs
    have il : ∀ {g : ℝ × ℝ → ℂ}, LocallyIntegrable g (volume.restrict strip) →
        Integrable (fun x => W k x * g x) (volume.restrict strip) := fun {g} hg => by
      simpa [smul_eq_mul] using
        hg.integrable_smul_left_of_hasCompactSupport (hWd k).continuous hc
    have id : ∀ v, Integrable (fun x => fderiv ℝ (W k) x v * u x) (volume.restrict strip) :=
      fun v => integrable_mul_of_continuousOn_strip
        (((hWd k).continuous_fderiv (by simp)).clm_apply continuous_const) (hc.fderiv_apply ℝ v) hu
    have key : ∫ x in strip, W k x * ut x - Complex.I * (W k x * us x) =
        ∫ x in strip, -(fderiv ℝ (W k) x (0, 1) * u x) +
          Complex.I * (fderiv ℝ (W k) x (1, 0) * u x) := by
      rw [integral_sub (il hut) ((il hus).const_mul _), integral_add (id _).fun_neg
        ((id _).const_mul _), integral_const_mul, integral_const_mul, integral_neg, e1, e2]
      ring
    have iR : Integrable (fun x => -(fderiv ℝ (W k) x (0, 1) * u x) +
        Complex.I * (fderiv ℝ (W k) x (1, 0) * u x)) (volume.restrict strip) :=
      (id _).fun_neg.add ((id _).const_mul _)
    have key' := congrArg Complex.re key
    rw [← Complex.reCLM_apply, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm _ ((il hut).sub' ((il hus).const_mul Complex.I)),
      ← ContinuousLinearMap.integral_comp_comm _ iR] at key'
    rw [← integral_sub (iη i1 k) (i2 k)]
    convert key' using 3 with x x
    · simp only [F₀, W, conj_stripMode, Complex.reCLM_apply, Complex.mul_re, Complex.mul_im,
        Complex.sub_re, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · simp only [F₁, G, (hWder k x).1, (hWder k x).2, conj_stripMode, Complex.reCLM_apply,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Int.cast_neg]
      ring
  have hlim : ∀ {F : ℝ × ℝ → ℝ}, Integrable F (volume.restrict strip) →
      Tendsto (fun k => ∫ x in strip, intervalCutoff k x.1 * F x) atTop
        (𝓝 (∫ x in strip, F x)) := fun {F} hF => by
    refine tendsto_integral_of_dominated_convergence (fun x => |F x|)
      (fun k => (iη hF k).aestronglyMeasurable) hF.abs
      (fun k => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_intervalCutoff_le k x.1)
    · have h : ∀ᵐ x ∂(volume.restrict strip), x ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
        have he : (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) =ᵐ[volume] strip := by
          rw [strip, Measure.volume_eq_prod]
          exact Measure.set_prod_ae_eq Ioo_ae_eq_Icc EventuallyEq.rfl
        rw [← Measure.restrict_congr_set he]
        exact ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)
      filter_upwards [h] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
        (max (2 / x.1) (2 / (1 - x.1)))] with k hk
      have h1 := (div_le_iff₀ hx.1.1).1 ((le_max_left _ _).trans hk)
      have h2 := (div_le_iff₀ (sub_pos.2 hx.1.2)).1 ((le_max_right _ _).trans hk)
      rw [intervalCutoff_eq_one h1 h2, one_mul]
  have hlim2 : Tendsto (fun k => ∫ x in strip, deriv (intervalCutoff k) x.1 * G x) atTop (𝓝 0) :=
    tendsto_integral_deriv_cutoff (R := R) hG
      (fun t => by
        have h0 := im_stripMode_left (-n)
        have h1 := im_stripMode_right (-n)
        simp [G, conj_stripMode, Complex.mul_im, (hreal t).1, (hreal t).2, h0, h1])
      fun x hx => by simp [G, (hsupp x.2 hx).1]
  refine tendsto_nhds_unique (hlim i0) ?_
  refine (((hlim i1).sub hlim2).congr' ?_).trans (by rw [sub_zero])
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (hid k hk).symm

end FloerAnalysis
