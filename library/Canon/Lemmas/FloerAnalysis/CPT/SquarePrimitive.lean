/-
Primitives of compactly supported two-forms on a rectangle of the plane.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.FloerAnalysis.CPT.PlanarCurl
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Primitives on a rectangle

A smooth function `h` of the plane that vanishes off a closed rectangle differs from a multiple
of any product bump of the rectangle by the exterior derivative of a one-form vanishing off the
rectangle.  When the rectangle is crossed by the real axis, `h` differs by the exterior
derivative of such a form, which moreover vanishes on the real direction along the axis, from a
function vanishing off two smaller rectangles on either side of the axis.

## Main results

* `FloerAnalysis.CPT.exists_eq_planarCurl_add_bump`: the general rectangle.
* `FloerAnalysis.CPT.exists_eq_planarCurl_add_halves`: a rectangle crossed by the axis.
-/

open Set MeasureTheory
open scoped Topology ContDiff Interval

noncomputable section

namespace FloerAnalysis.CPT

/-- The integral of `h` along the vertical segment from height `a` to the point `z`. -/
def vertPrimitive (a : ℝ) (h : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ t in a..z.im, h ⟨z.re, t⟩

variable {h : ℂ → ℝ} {a : ℝ}

/-- The vertical line through a point is continuous in the height. -/
theorem continuous_vertical (x : ℝ) : Continuous fun t : ℝ => (⟨x, t⟩ : ℂ) := by
  simpa [Complex.equivRealProdCLM_symm_apply] using
    (show Continuous fun t : ℝ => (x : ℂ) + t * Complex.I by fun_prop).congr
      fun t => (Complex.mk_eq_add_mul_I x t).symm

/-- The vertical primitive of a smooth function is smooth. -/
theorem contDiff_vertPrimitive (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (vertPrimitive a h) := by
  have hf : ContDiff ℝ ∞ fun p : ℂ × ℝ =>
      h ((p.1.re : ℂ) + ((p.1.im - a) * p.2 + a : ℝ) * Complex.I) := by
    have h1 : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1.re :=
      Complex.reCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun p : ℂ × ℝ => (p.1.im - a) * p.2 + a :=
      (((Complex.imCLM.contDiff.comp contDiff_fst).sub contDiff_const).mul contDiff_snd).add
        contDiff_const
    exact hh.comp ((Complex.ofRealCLM.contDiff.comp h1).add
      ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const))
  have h3 := ParametricInterval.contDiffOn_integral (a := 0) (b := 1) isOpen_univ
    (hf.contDiffOn (s := univ ×ˢ univ))
  rw [contDiffOn_univ] at h3
  have h4 := (Complex.imCLM.contDiff.sub (contDiff_const (c := a))).mul h3
  refine cast (congrArg (ContDiff ℝ ∞) (funext fun z => ?_)) h4
  simp only [Complex.imCLM_apply, vertPrimitive]
  have := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
    (f := fun t => h ⟨z.re, t⟩) (z.im - a) a
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at this
  rw [← this]
  simp only [Complex.mk_eq_add_mul_I]

/-- The vertical primitive has vertical derivative `h`. -/
theorem fderiv_vertPrimitive_I (hh : ContDiff ℝ ∞ h) (z : ℂ) :
    fderiv ℝ (vertPrimitive a h) z Complex.I = h z := by
  have hc : HasDerivAt (fun t : ℝ => z + t • Complex.I) Complex.I 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const Complex.I).const_add z
  have hd := ((contDiff_vertPrimitive (a := a) hh).differentiable (by simp) z).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => vertPrimitive a h (z + t • Complex.I))
      (fderiv ℝ (vertPrimitive a h) z Complex.I) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (l := vertPrimitive a h) 0 ?_ hc
    simpa using hd
  have hcont : Continuous fun t : ℝ => h ⟨z.re, t⟩ :=
    hh.continuous.comp (continuous_vertical z.re)
  have h2 : HasDerivAt (fun t : ℝ => vertPrimitive a h (z + t • Complex.I)) (h z) 0 := by
    have h3 : HasDerivAt (fun u : ℝ => ∫ t in a..u, h ⟨z.re, t⟩) (h z) (z.im + 0) := by
      simpa using intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt (b := z.im) (a := a)
    simpa [vertPrimitive] using h3.comp_const_add z.im 0
  exact h1.unique h2

/-- The vertical primitive vanishes where the lines carry no value of `h`. -/
theorem vertPrimitive_eq_zero {x : ℝ} (hx : ∀ t, h ⟨x, t⟩ = 0) (y : ℝ) :
    vertPrimitive a h ⟨x, y⟩ = 0 := by
  simp [vertPrimitive, hx]

/-- The integral over the whole of a segment past the support is the integral over the segment. -/
theorem integral_eq_of_eq_zero {f : ℝ → ℝ} (hf : Continuous f) {a b y : ℝ}
    (hz : ∀ t ∈ uIcc b y, f t = 0) : ∫ t in a..y, f t = ∫ t in a..b, f t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a b)
    (hf.intervalIntegrable b y), intervalIntegral.integral_congr (f := f) (g := fun _ => (0 : ℝ)) hz]
  simp

/-- A continuous function vanishing on `(-∞, a)` vanishes on `(-∞, a]`. -/
theorem eq_zero_of_le {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (hz : ∀ t < a, f t = 0) {t : ℝ}
    (ht : t ≤ a) : f t = 0 :=
  (isClosed_eq hf continuous_const).closure_subset_iff.2 (show Iio a ⊆ {t | f t = 0} from hz)
    (show t ∈ closure (Iio a) by rw [closure_Iio]; exact ht)

/-- A continuous function vanishing on `(a, ∞)` vanishes on `[a, ∞)`. -/
theorem eq_zero_of_ge {f : ℝ → ℝ} (hf : Continuous f) {a : ℝ} (hz : ∀ t, a < t → f t = 0) {t : ℝ}
    (ht : a ≤ t) : f t = 0 :=
  (isClosed_eq hf continuous_const).closure_subset_iff.2 (show Ioi a ⊆ {t | f t = 0} from hz)
    (show t ∈ closure (Ioi a) by rw [closure_Ioi]; exact ht)

/-- A smooth bump of the line with support in a given interval and integral one. -/
theorem exists_bump (a b : ℝ) (hab : a < b) : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧
    (∀ t ∉ Icc a b, ρ t = 0) ∧ ∀ a' b', a' ≤ a → b ≤ b' → ∫ t in a'..b', ρ t = 1 := by
  set f : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  have hsupp : Function.support (f.normed volume) ⊆ Ioo a b := by
    rw [f.support_normed_eq, Real.ball_eq_Ioo]
    intro t ht
    have h1 : f.rOut = (b - a) / 4 := rfl
    rw [h1] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨f.normed volume, f.contDiff_normed, fun t ht => ?_, fun a' b' ha' hb' => ?_⟩
  · by_contra hne
    exact ht (Ioo_subset_Icc_self (hsupp hne))
  · rw [intervalIntegral.integral_eq_integral_of_support_subset
      (hsupp.trans fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩), f.integral_normed]

/-- The exterior derivative of the form `A dx + B dy`. -/
theorem planarCurl_reIm {A B : ℂ → ℝ} {z : ℂ} (hA : DifferentiableAt ℝ A z)
    (hB : DifferentiableAt ℝ B z) :
    planarCurl (fun w => A w • Complex.reCLM + B w • Complex.imCLM) z =
      fderiv ℝ B z 1 - fderiv ℝ A z Complex.I := by
  have h1 := ((hA.hasFDerivAt.smul_const Complex.reCLM).add
    (hB.hasFDerivAt.smul_const Complex.imCLM)).fderiv
  simp only [planarCurl]
  rw [show (fun w => A w • Complex.reCLM + B w • Complex.imCLM) =
    ((fun w => A w • Complex.reCLM) + fun w => B w • Complex.imCLM) from rfl, h1]
  simp

/-- A smooth function vanishing off a rectangle is, up to a multiple of a product bump of the
rectangle, the exterior derivative of a one-form vanishing off the rectangle. -/
theorem exists_eq_planarCurl_add_bump {x₀ x₁ y₀ y₁ : ℝ}
    {σ ρ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hρ : ContDiff ℝ ∞ ρ)
    (hσ0 : ∀ t ∉ Icc x₀ x₁, σ t = 0) (hρ0 : ∀ t ∉ Icc y₀ y₁, ρ t = 0)
    (hσ1 : ∫ t in x₀..x₁, σ t = 1) (hρ1 : ∫ t in y₀..y₁, ρ t = 1)
    (hh : ContDiff ℝ ∞ h) (hh0 : ∀ z ∉ Icc x₀ x₁ ×ℂ Icc y₀ y₁, h z = 0) :
    ∃ (L : ℂ → ℂ →L[ℝ] ℝ) (c : ℝ), ContDiff ℝ ∞ L ∧
      (∀ z ∉ Icc x₀ x₁ ×ℂ Icc y₀ y₁, L z = 0) ∧
      ∀ z, h z = planarCurl L z + c * (σ z.re * ρ z.im) := by
  have hσc := hσ.continuous
  have hρc := hρ.continuous
  set H : ℝ → ℝ := fun x => vertPrimitive y₀ h ⟨x, y₁⟩ with hH
  have hHs : ContDiff ℝ ∞ H := by
    simp only [hH, Complex.mk_eq_add_mul_I]
    exact (contDiff_vertPrimitive hh).comp (Complex.ofRealCLM.contDiff.add contDiff_const)
  have hH0 : ∀ x ∉ Icc x₀ x₁, H x = 0 := fun x hx' =>
    vertPrimitive_eq_zero (fun t => hh0 _ fun hm => hx' hm.1) _
  set c := ∫ x in x₀..x₁, H x with hcdef
  set k : ℂ → ℝ := fun z => h z - H z.re * ρ z.im with hk
  have hks : ContDiff ℝ ∞ k :=
    hh.sub ((hHs.comp Complex.reCLM.contDiff).mul (hρ.comp Complex.imCLM.contDiff))
  set A : ℂ → ℝ := fun z => -vertPrimitive y₀ k z
  set G : ℝ → ℝ := fun x => ∫ t in x₀..x, (H t - c * σ t)
  have hGc : Continuous fun t => H t - c * σ t := hHs.continuous.sub (hσc.const_mul c)
  have hGd : ∀ x, HasDerivAt G (H x - c * σ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hGc.intervalIntegrable _ _)
      (hGc.stronglyMeasurableAtFilter _ _) hGc.continuousAt
  have hGs : ContDiff ℝ ∞ G := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun x => (hGd x).differentiableAt, ?_⟩
    rw [show deriv G = fun x => H x - c * σ x from funext fun x => (hGd x).deriv]
    exact hHs.sub (contDiff_const.mul hσ)
  set B : ℂ → ℝ := fun z => G z.re * ρ z.im
  have hAs : ContDiff ℝ ∞ A := (contDiff_vertPrimitive hks).neg
  have hBs : ContDiff ℝ ∞ B :=
    (hGs.comp Complex.reCLM.contDiff).mul (hρ.comp Complex.imCLM.contDiff)
  refine ⟨fun z => A z • Complex.reCLM + B z • Complex.imCLM, c,
    (hAs.smul contDiff_const).add (hBs.smul contDiff_const), fun z hz => ?_, fun z => ?_⟩
  · have hzero : A z = 0 ∧ B z = 0 := by
      simp only [Complex.mem_reProdIm, not_and_or] at hz
      have hkc : Continuous fun t : ℝ => k ⟨z.re, t⟩ :=
        hks.continuous.comp (continuous_vertical z.re)
      by_cases hzx : z.re ∈ Icc x₀ x₁
      · have hzy : z.im ∉ Icc y₀ y₁ := by tauto
        refine ⟨?_, by simp [B, hρ0 _ hzy]⟩
        have hk0 : ∀ t ∉ Icc y₀ y₁, k ⟨z.re, t⟩ = 0 := fun t ht => by
          simp [hk, hρ0 t ht, hh0 ⟨z.re, t⟩ fun hm => ht hm.2]
        have hk0' : ∀ t ≤ y₀, k ⟨z.re, t⟩ = 0 := fun t =>
          eq_zero_of_le hkc fun t ht => hk0 t fun h => absurd h.1 ht.not_ge
        have hk1' : ∀ t, y₁ ≤ t → k ⟨z.re, t⟩ = 0 := fun t =>
          eq_zero_of_ge hkc fun t ht => hk0 t fun h => absurd h.2 ht.not_ge
        simp only [mem_Icc, not_and_or, not_le] at hzy
        simp only [A, vertPrimitive, neg_eq_zero]
        rcases hzy with hlt | hgt
        · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht =>
            hk0' t (by rw [uIcc_of_ge hlt.le] at ht; exact ht.2)]
          simp
        · rw [integral_eq_of_eq_zero hkc (b := y₁) fun t ht =>
            hk1' t (by rw [uIcc_of_le hgt.le] at ht; exact ht.1)]
          simp only [hk]
          rw [intervalIntegral.integral_sub
            ((hh.continuous.comp' (continuous_vertical z.re)).intervalIntegrable _ _)
            ((hρc.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul, hρ1]
          simp [hH, vertPrimitive]
      · refine ⟨?_, ?_⟩
        · have : ∀ t, k ⟨z.re, t⟩ = 0 := fun t => by
            simp [hk, hH0 _ hzx, hh0 ⟨z.re, t⟩ fun hm => hzx hm.1]
          simp [A, vertPrimitive, this]
        · have hg0 : ∀ t ∉ Icc x₀ x₁, H t - c * σ t = 0 := fun t ht => by
            simp [hH0 t ht, hσ0 t ht]
          have hG : G z.re = 0 := by
            simp only [mem_Icc, not_and_or, not_le] at hzx
            simp only [G]
            rcases hzx with hlt | hgt
            · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht =>
                eq_zero_of_le hGc (fun t ht => hg0 t fun h => absurd h.1 ht.not_ge)
                  (by rw [uIcc_of_ge hlt.le] at ht; exact ht.2)]
              simp
            · rw [integral_eq_of_eq_zero hGc (b := x₁) fun t ht =>
                eq_zero_of_ge hGc (fun t ht => hg0 t fun h => absurd h.2 ht.not_ge)
                  (by rw [uIcc_of_le hgt.le] at ht; exact ht.1),
                intervalIntegral.integral_sub (hHs.continuous.intervalIntegrable _ _)
                  ((hσc.const_mul _).intervalIntegrable _ _),
                intervalIntegral.integral_const_mul, hσ1]
              simp [c]
          simp [B, hG]
    simp [hzero.1, hzero.2]
  · have hA' : fderiv ℝ A z Complex.I = -k z := by
      simp [A, fderiv_fun_neg, fderiv_vertPrimitive_I hks z]
    have hB' : fderiv ℝ B z 1 = (H z.re - c * σ z.re) * ρ z.im := by
      have h1 : HasFDerivAt (fun w : ℂ => G w.re) ((H z.re - c * σ z.re) • Complex.reCLM) z :=
        (hGd z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
      have h2 : HasFDerivAt (fun w : ℂ => ρ w.im) (deriv ρ z.im • Complex.imCLM) z :=
        ((hρ.differentiable (by simp) z.im).hasDerivAt).comp_hasFDerivAt z
          Complex.imCLM.hasFDerivAt
      rw [show B = ((fun w : ℂ => G w.re) * fun w : ℂ => ρ w.im) from rfl, (h1.mul h2).fderiv]
      simp [mul_comm]
    rw [planarCurl_reIm (hAs.differentiable (by simp) z) (hBs.differentiable (by simp) z), hA', hB']
    simp [hk]
    ring

/-- A smooth function vanishing off a rectangle crossed by the real axis is the exterior
derivative of a one-form that vanishes off the rectangle, and on real vectors along the axis, up
to a smooth function vanishing off the upper and lower middle thirds. -/
theorem exists_eq_planarCurl_add_halves {x₀ x₁ y₀ y₁ : ℝ} (hy₀ : y₀ < 0) (hy₁ : 0 < y₁)
    (hh : ContDiff ℝ ∞ h) (hh0 : ∀ z ∉ Icc x₀ x₁ ×ℂ Icc y₀ y₁, h z = 0) :
    ∃ (L : ℂ → ℂ →L[ℝ] ℝ) (f : ℂ → ℝ), ContDiff ℝ ∞ L ∧ ContDiff ℝ ∞ f ∧
      (∀ z ∉ Icc x₀ x₁ ×ℂ Icc y₀ y₁, L z = 0) ∧
      (∀ z : ℂ, z.im = 0 → L z 1 = 0) ∧
      (∀ z ∉ Icc x₀ x₁ ×ℂ (Icc (2 * y₀ / 3) (y₀ / 3) ∪ Icc (y₁ / 3) (2 * y₁ / 3)), f z = 0) ∧
      ∀ z, h z = planarCurl L z + f z := by
  obtain ⟨ρp, hρp, hρp0, hρp1⟩ := exists_bump (y₁ / 3) (2 * y₁ / 3) (by linarith)
  obtain ⟨ρm, hρm, hρm0, hρm1⟩ := exists_bump (2 * y₀ / 3) (y₀ / 3) (by linarith)
  have hρm_int : ∫ t in (0 : ℝ)..y₀, ρm t = -1 := by
    rw [intervalIntegral.integral_symm, hρm1 y₀ 0 (by linarith) (by linarith)]
  have hcross : ∀ {y : ℝ} {ρ : ℝ → ℝ}, (∀ t ∈ uIcc 0 y, ρ t = 0) → ∫ t in (0 : ℝ)..y, ρ t = 0 :=
    fun hz => by rw [intervalIntegral.integral_congr hz]; simp
  have hρp_int : ∫ t in (0 : ℝ)..y₀, ρp t = 0 := hcross fun t ht => hρp0 t fun h => by
    rw [uIcc_of_ge hy₀.le] at ht; linarith [ht.2, h.1]
  have hρm_int' : ∫ t in (0 : ℝ)..y₁, ρm t = 0 := hcross fun t ht => hρm0 t fun h => by
    rw [uIcc_of_le hy₁.le] at ht; linarith [ht.1, h.2]
  have hline : ∀ y : ℝ, ContDiff ℝ ∞ fun z : ℂ => vertPrimitive 0 h ⟨z.re, y⟩ := by
    intro y
    simp only [Complex.mk_eq_add_mul_I]
    exact (contDiff_vertPrimitive hh).comp
      ((Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff).add contDiff_const)
  set f : ℂ → ℝ := fun z => vertPrimitive 0 h ⟨z.re, y₁⟩ * ρp z.im -
    vertPrimitive 0 h ⟨z.re, y₀⟩ * ρm z.im with hf
  have hfs : ContDiff ℝ ∞ f :=
    ((hline y₁).mul (hρp.comp Complex.imCLM.contDiff)).sub
      ((hline y₀).mul (hρm.comp Complex.imCLM.contDiff))
  set k : ℂ → ℝ := fun z => h z - f z with hk
  have hks : ContDiff ℝ ∞ k := hh.sub hfs
  have hAs : ContDiff ℝ ∞ fun z => -vertPrimitive 0 k z := (contDiff_vertPrimitive hks).neg
  have hf0 : ∀ z ∉ Icc x₀ x₁ ×ℂ (Icc (2 * y₀ / 3) (y₀ / 3) ∪ Icc (y₁ / 3) (2 * y₁ / 3)),
      f z = 0 := by
    intro z hz
    by_cases hzx : z.re ∈ Icc x₀ x₁
    · have hzy := fun h => hz ⟨hzx, h⟩
      simp [hf, hρp0 _ (fun h => hzy (Or.inr h)), hρm0 _ (fun h => hzy (Or.inl h))]
    · simp [hf, vertPrimitive, fun t : ℝ => hh0 ⟨z.re, t⟩ fun hm => hzx hm.1]
  refine ⟨fun z => (-vertPrimitive 0 k z) • Complex.reCLM, f, hAs.smul contDiff_const, hfs,
    fun z hz => ?_, fun z hz => by simp [vertPrimitive, hz], hf0, fun z => ?_⟩
  · suffices hA : vertPrimitive 0 k z = 0 by simp [hA]
    have hkc : Continuous fun t : ℝ => k ⟨z.re, t⟩ :=
      hks.continuous.comp (continuous_vertical z.re)
    have hk0 : ∀ t, (⟨z.re, t⟩ : ℂ) ∉ Icc x₀ x₁ ×ℂ Icc y₀ y₁ → k ⟨z.re, t⟩ = 0 := by
      intro t ht
      rw [hk]
      simp only [hh0 _ ht, zero_sub, neg_eq_zero]
      refine hf0 _ fun hm => ht ⟨hm.1, ?_⟩
      rcases hm.2 with h' | h' <;> exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
    by_cases hzx : z.re ∈ Icc x₀ x₁
    · have hzy : z.im ∉ Icc y₀ y₁ := fun h => hz ⟨hzx, h⟩
      have hfull : ∀ y, (y = y₀ ∨ y = y₁) → ∫ t in (0 : ℝ)..y, k ⟨z.re, t⟩ = 0 := by
        intro y hy
        have hi1 : IntervalIntegrable (fun t => h ⟨z.re, t⟩) volume 0 y :=
          (hh.continuous.comp' (continuous_vertical z.re)).intervalIntegrable _ _
        have hi2 := (hρp.continuous.const_mul (vertPrimitive 0 h ⟨z.re, y₁⟩)).intervalIntegrable
          (μ := volume) 0 y
        have hi3 := (hρm.continuous.const_mul (vertPrimitive 0 h ⟨z.re, y₀⟩)).intervalIntegrable
          (μ := volume) 0 y
        simp only [hk, hf]
        rw [intervalIntegral.integral_sub hi1 (hi2.sub hi3),
          intervalIntegral.integral_sub hi2 hi3, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
        rcases hy with rfl | rfl
        · simp [hρp_int, hρm_int, vertPrimitive]
        · simp [hρm_int', hρp1 0 y (by linarith) (by linarith), vertPrimitive]
      simp only [mem_Icc, not_and_or, not_le] at hzy
      simp only [vertPrimitive]
      rcases hzy with hlt | hgt
      · rw [integral_eq_of_eq_zero hkc (b := y₀) fun t ht =>
          eq_zero_of_le hkc (fun t ht => hk0 t fun h => absurd h.2.1 ht.not_ge)
            (by rw [uIcc_of_ge hlt.le] at ht; exact ht.2)]
        exact hfull _ (Or.inl rfl)
      · rw [integral_eq_of_eq_zero hkc (b := y₁) fun t ht =>
          eq_zero_of_ge hkc (fun t ht => hk0 t fun h => absurd h.2.2 ht.not_ge)
            (by rw [uIcc_of_le hgt.le] at ht; exact ht.1)]
        exact hfull _ (Or.inr rfl)
    · exact vertPrimitive_eq_zero (fun t => hk0 t fun hm => hzx hm.1) _
  · have hd : DifferentiableAt ℝ (fun z => -vertPrimitive 0 k z) z :=
      hAs.differentiable (by simp) z
    have := planarCurl_reIm hd (differentiableAt_const (0 : ℝ))
    simp only [zero_smul, add_zero] at this
    rw [this, fderiv_fun_neg]
    have h2 := fderiv_vertPrimitive_I (a := 0) hks z
    simp [h2]
    simp [hk]

end FloerAnalysis.CPT
