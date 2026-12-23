/-
Means with exponential weights over a strip.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Weighted means over a strip

We consider nonnegative functions on a strip whose means over lines near the edges and far away are
controlled by means over nearby lines and by a function of the time. Most of the weighted mass of
such a function is in a compact part.

## Main definitions and results

* `FloerAnalysis.NearbyStrips.timeWeight γ t`: the weight `1 / cosh (γ t) ^ 2`.
* `FloerAnalysis.NearbyStrips.exists_lintegral_le`: the compact part.
-/

open MeasureTheory Set
open scoped ENNReal

noncomputable section

namespace FloerAnalysis.NearbyStrips

/-- The weight `1 / cosh (γ t) ^ 2`. -/
def timeWeight (γ t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.cosh (γ * t) ^ 2)⁻¹

/-- The weight is measurable. -/
theorem measurable_timeWeight (γ : ℝ) : Measurable (timeWeight γ) := by
  unfold timeWeight
  fun_prop

/-- The hyperbolic cosine changes slowly. -/
private theorem cosh_le (x y : ℝ) : Real.cosh x ≤ Real.exp |x - y| * Real.cosh y := by
  have h1 := Real.cosh_add (x - y) y
  rw [sub_add_cancel] at h1
  rw [h1, ← Real.cosh_add_sinh, Real.cosh_abs, add_mul]
  refine add_le_add_right ?_ _
  rw [← Real.abs_sinh]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Real.abs_sinh, ← Real.cosh_abs y]
  exact (Real.sinh_lt_cosh _).le

/-- The weight changes slowly. -/
theorem timeWeight_le {γ h k t c : ℝ} (hγ : 0 ≤ γ) (hk : 2 * (γ * h) ≤ k) (ht : |t - c| ≤ h) :
    timeWeight γ t ≤ ENNReal.ofReal (Real.exp k) * timeWeight γ c := by
  rw [timeWeight, timeWeight, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := Real.cosh_pos (γ * t)
  have h2 := Real.cosh_pos (γ * c)
  rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
    one_le_div (by positivity)]
  refine (pow_le_pow_left₀ h2.le (cosh_le (γ * c) (γ * t)) 2).trans ?_
  rw [mul_pow, ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (le_trans ?_ hk)) (sq_nonneg _)
  rw [← mul_sub, abs_mul, abs_of_nonneg hγ, abs_sub_comm, Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_left ht hγ]

/-- The mean over a moving window. -/
private theorem lintegral_lintegral_Icc {k : ℝ} {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ c, ∫⁻ t in Icc (c - k) (c + k), g t = ENNReal.ofReal (2 * k) * ∫⁻ t, g t := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 - k ≤ p.2 ∧ p.2 ≤ p.1 + k} :=
    (measurableSet_le (f := fun p : ℝ × ℝ => p.1 - k) (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (g := fun p : ℝ × ℝ => p.1 + k) (by fun_prop) (by fun_prop))
  have h2 (c : ℝ) : ∫⁻ t in Icc (c - k) (c + k), g t =
      ∫⁻ t, {p : ℝ × ℝ | p.1 - k ≤ p.2 ∧ p.2 ≤ p.1 + k}.indicator (fun p => g p.2) (c, t) := by
    rw [← lintegral_indicator measurableSet_Icc]
    rfl
  have h4 : Measurable fun p : ℝ × ℝ => g p.2 := hg.comp measurable_snd
  simp only [h2]
  rw [lintegral_lintegral_swap (f := fun c t =>
    {p : ℝ × ℝ | p.1 - k ≤ p.2 ∧ p.2 ≤ p.1 + k}.indicator (fun p => g p.2) (c, t))
      (h4.indicator h1).aemeasurable, ← lintegral_const_mul _ hg]
  refine lintegral_congr fun t => ?_
  have h3 :
      (fun c => {p : ℝ × ℝ | p.1 - k ≤ p.2 ∧ p.2 ≤ p.1 + k}.indicator (fun p => g p.2) (c, t)) =
      (Icc (t - k) (t + k)).indicator fun _ => g t := by
    funext c
    by_cases hc : c ∈ Icc (t - k) (t + k)
    · rw [indicator_of_mem hc, indicator_of_mem]
      exact ⟨by linarith [hc.2], by linarith [hc.1]⟩
    · rw [indicator_of_notMem hc, indicator_of_notMem]
      exact fun h => hc ⟨by linarith [h.2], by linarith [h.1]⟩
  rw [h3, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, mul_comm]
  ring_nf

/-- Weighted integrals of functions whose integrals over windows are controlled by those of another
function over larger windows. -/
private theorem lintegral_timeWeight_mul_le {γ h A : ℝ} (hγ : 0 ≤ γ) (hh : 0 < h) (hγh : γ * h ≤ 1)
    {f F : ℝ → ℝ≥0∞} (hf : Measurable f) (hF : Measurable F)
    (H : ∀ c, A ≤ |c| →
      ∫⁻ t in Icc (c - h) (c + h), f t ≤ ∫⁻ t in Icc (c - 3 * h) (c + 3 * h), F t) :
    ∫⁻ t in {t | A + h ≤ |t|}, timeWeight γ t * f t ≤
      ENNReal.ofReal (3 * Real.exp 8) * ∫⁻ t, timeWeight γ t * F t := by
  have hS : MeasurableSet {t : ℝ | A + h ≤ |t|} := measurableSet_le (by fun_prop) (by fun_prop)
  have hwf : Measurable fun t => timeWeight γ t * f t := (measurable_timeWeight γ).mul hf
  have hwF : Measurable fun t => timeWeight γ t * F t := (measurable_timeWeight γ).mul hF
  have h0 : ENNReal.ofReal (2 * h) ≠ 0 := by simpa using hh
  refine (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).1 ?_
  have h1 : ENNReal.ofReal (2 * h) *
      (ENNReal.ofReal (3 * Real.exp 8) * ∫⁻ t, timeWeight γ t * F t) = ENNReal.ofReal (Real.exp 8) *
        ∫⁻ c, ∫⁻ t in Icc (c - 3 * h) (c + 3 * h), timeWeight γ t * F t := by
    rw [lintegral_lintegral_Icc hwF, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  rw [h1, ← lintegral_indicator hS, ← lintegral_lintegral_Icc (hwf.indicator hS),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun c => ?_
  rcases le_or_gt A |c| with hc | hc
  · have h2 (t : ℝ) (ht : t ∈ Icc (c - h) (c + h)) :
        {t : ℝ | A + h ≤ |t|}.indicator (fun t => timeWeight γ t * f t) t ≤
          ENNReal.ofReal (Real.exp 2) * timeWeight γ c * f t :=
      (indicator_le_self _ _ t).trans (mul_le_mul_left (timeWeight_le (h := h) hγ (by linarith)
        (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)) _)
    have h3 (t : ℝ) (ht : t ∈ Icc (c - 3 * h) (c + 3 * h)) :
        ENNReal.ofReal (Real.exp 2) * timeWeight γ c * F t ≤
          ENNReal.ofReal (Real.exp 8) * (timeWeight γ t * F t) := by
      rw [← mul_assoc]
      refine mul_le_mul_left ?_ _
      refine (mul_le_mul_right (timeWeight_le (t := c) (c := t) (h := 3 * h) (k := 6) hγ
        (by linarith) (abs_le.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩)) _).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      norm_num
    refine (setLIntegral_mono' measurableSet_Icc h2).trans ?_
    rw [lintegral_const_mul _ hf]
    refine (mul_le_mul_right (H c hc) _).trans ?_
    rw [← lintegral_const_mul _ hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Icc h3
  · refine (le_of_eq ?_).trans zero_le
    refine setLIntegral_eq_zero measurableSet_Icc fun t ht => ?_
    have h3 : |t - c| ≤ h := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h4 : ¬A + h ≤ |t| := not_le.2 (by linarith [abs_sub_abs_le_abs_sub t c])
    exact indicator_of_notMem (s := {t : ℝ | A + h ≤ |t|}) h4 _

/-- Weighted means over lines near an edge. -/
private theorem lintegral_line_le {γ μ ℓ : ℝ} (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hμ : μ < ℓ / 2)
    (hℓ : 0 < ℓ) {D : ℝ × ℝ → ℝ≥0∞} {E : ℝ → ℝ≥0∞} (hD : Measurable D) (hE : Measurable E)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (H : ∀ T, ∀ r₁ ∈ Ioc μ ℓ, ∀ r ∈ Icc μ r₁, ∫⁻ t in Icc T (T + 1), D (r, t) ≤
      C * ∫⁻ t in Icc (T - 1) (T + 2), (D (r₁, t) + E t + ∫⁻ r in Icc μ r₁, D (r, t)))
    {r : ℝ} (hr : r ∈ Icc μ (ℓ / 2)) :
    ∫⁻ t, timeWeight γ t * D (r, t) ≤ ENNReal.ofReal (3 * Real.exp 8) * C *
      ((∫⁻ t, timeWeight γ t * E t) + ENNReal.ofReal (2 / ℓ + 1) *
        ∫⁻ r in Icc μ ℓ, ∫⁻ t, timeWeight γ t * D (r, t)) := by
  have hw := measurable_timeWeight γ
  have hm (r : ℝ) : Measurable fun t => D (r, t) := hD.comp measurable_prodMk_left
  have hwD : Measurable fun p : ℝ × ℝ => timeWeight γ p.2 * D p := (hw.comp measurable_snd).mul hD
  have hM := hwD.lintegral_prod_right' (ν := volume)
  have hwE : Measurable fun t => timeWeight γ t * E t := hw.mul hE
  set m : ℝ → ℝ≥0∞ := fun r => ∫⁻ t, timeWeight γ t * D (r, t)
  set M := ∫⁻ r in Icc μ ℓ, m r
  set e := ∫⁻ t, timeWeight γ t * E t
  have h1 (r₁ : ℝ) (hr₁ : r₁ ∈ Icc (ℓ / 2) ℓ) :
      m r ≤ ENNReal.ofReal (3 * Real.exp 8) * C * (m r₁ + (e + M)) := by
    have hG : Measurable fun t => ∫⁻ r in Icc μ r₁, D (r, t) := hD.lintegral_prod_left'
    have hF : Measurable fun t => C * (D (r₁, t) + E t + ∫⁻ r in Icc μ r₁, D (r, t)) :=
      (((hm r₁).add hE).add hG).const_mul C
    have h2 := lintegral_timeWeight_mul_le (γ := γ) (h := 1 / 2) (A := -(1 / 2)) hγ (by norm_num)
      (by linarith) (hm r) hF fun c _ => by
        have h3 := H (c - 1 / 2) r₁ ⟨by linarith [hr₁.1], hr₁.2⟩ r ⟨hr.1, hr.2.trans hr₁.1⟩
        rw [← lintegral_const_mul' _ _ hC] at h3
        ring_nf at h3 ⊢
        exact h3
    have h4 : {t : ℝ | -(1 / 2) + 1 / 2 ≤ |t|} = univ :=
      eq_univ_of_forall fun t => by simp
    rw [h4, Measure.restrict_univ] at h2
    refine h2.trans ?_
    simp only [mul_left_comm _ C]
    rw [lintegral_const_mul' _ _ hC, ← mul_assoc]
    refine mul_le_mul_right ?_ _
    simp only [mul_add]
    have hwG : Measurable fun t => timeWeight γ t * ∫⁻ r in Icc μ r₁, D (r, t) := hw.mul hG
    rw [lintegral_add_right _ hwG, lintegral_add_right _ hwE, add_assoc]
    refine add_le_add_right (add_le_add_right ?_ _) _
    have h5 (t : ℝ) : timeWeight γ t * ∫⁻ r in Icc μ r₁, D (r, t) =
        ∫⁻ r in Icc μ r₁, timeWeight γ t * D (r, t) :=
      (lintegral_const_mul _ (hD.comp measurable_prodMk_right)).symm
    simp only [h5]
    rw [lintegral_lintegral_swap (f := fun t r => timeWeight γ t * D (r, t))
      (hwD.comp measurable_swap).aemeasurable]
    exact lintegral_mono_set (Icc_subset_Icc_right hr₁.2)
  -- the mean over `r₁`
  have hℓ2 : ENNReal.ofReal (ℓ / 2) ≠ 0 := by simpa using hℓ
  refine (ENNReal.mul_le_mul_iff_right hℓ2 ENNReal.ofReal_ne_top).1 ?_
  have h2 : ENNReal.ofReal (ℓ / 2) * m r = ∫⁻ _ in Icc (ℓ / 2) ℓ, m r := by
    rw [setLIntegral_const, Real.volume_Icc, mul_comm]
    ring_nf
  refine h2.trans_le ((setLIntegral_mono' measurableSet_Icc h1).trans ?_)
  have hcC : ENNReal.ofReal (3 * Real.exp 8) * C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC
  rw [lintegral_const_mul' _ _ hcC, lintegral_add_right _ measurable_const, setLIntegral_const,
    Real.volume_Icc, mul_left_comm]
  refine mul_le_mul_right ?_ _
  have h3 : ENNReal.ofReal (ℓ / 2) * ENNReal.ofReal (2 / ℓ + 1) = 1 + ENNReal.ofReal (ℓ / 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add zero_le_one (by positivity)]
    congr 1
    field_simp
  rw [mul_add, ← mul_assoc, h3, show ℓ - ℓ / 2 = ℓ / 2 by ring, add_mul, add_mul, one_mul,
    mul_comm e, mul_comm M, add_left_comm]
  exact add_le_add_right (add_le_add_left
    (lintegral_mono_set (Icc_subset_Icc_left hμ.le)) _) _

/-- The integral of a continuous function over an interval. -/
private theorem ofReal_intervalIntegral {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ t, 0 ≤ f t)
    {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal (∫ t in a..b, f t) = ∫⁻ t in Icc a b, ENNReal.ofReal (f t) := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact ofReal_integral_eq_lintegral_ofReal (hf.continuousOn.integrableOn_compact isCompact_Icc)
    (.of_forall h0)

/-- The integral of a continuous function over a rectangle. -/
private theorem ofReal_intervalIntegral_intervalIntegral {f : ℝ → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (h0 : ∀ s t, 0 ≤ f s t) {a b c d : ℝ} (hab : a ≤ b)
    (hcd : c ≤ d) : ENNReal.ofReal (∫ s in a..b, ∫ t in c..d, f s t) =
      ∫⁻ s in Icc a b, ∫⁻ t in Icc c d, ENNReal.ofReal (f s t) := by
  rw [ofReal_intervalIntegral ?_ ?_ hab]
  · exact lintegral_congr fun s => ofReal_intervalIntegral (by fun_prop) (h0 s) hcd
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf c d
  · exact fun s => intervalIntegral.integral_nonneg hcd fun t _ => h0 s t

/-- The weight is at most one. -/
theorem timeWeight_le_one (γ t : ℝ) : timeWeight γ t ≤ 1 := by
  rw [timeWeight, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_cosh _)))

/-- Weighted means over lines near an edge, for continuous functions. -/
private theorem lintegral_edge_le {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (h0 : ∀ s t, 0 ≤ f s t) {E : ℝ → ℝ} (hE : Continuous E) (hE0 : ∀ t, 0 ≤ E t) {C μ ℓ γ : ℝ}
    (hC : 0 ≤ C) (hμ : μ < ℓ / 2) (hℓ : 0 < ℓ) (hγ : γ ∈ Icc 0 1)
    (H : ∀ T, ∀ r₁ ∈ Ioc μ ℓ, ∀ r ∈ Icc μ r₁, ∫ t in T..(T + 1), f r t ≤
      C * ((∫ t in (T - 1)..(T + 2), f r₁ t + E t) +
        ∫ r in μ..r₁, ∫ t in (T - 1)..(T + 2), f r t)) {r : ℝ} (hr : r ∈ Icc μ (ℓ / 2)) :
    ∫⁻ t, timeWeight γ t * ENNReal.ofReal (f r t) ≤
      ENNReal.ofReal (3 * Real.exp 8 * C * (2 / ℓ + 1)) *
        ((∫⁻ t, timeWeight γ t * ENNReal.ofReal (E t)) +
          ∫⁻ r in Icc μ ℓ, ∫⁻ t, timeWeight γ t * ENNReal.ofReal (f r t)) := by
  have h1 := lintegral_line_le (γ := γ) (D := fun p => ENNReal.ofReal (f p.1 p.2))
    (E := fun t => ENNReal.ofReal (E t)) (C := ENNReal.ofReal C) hγ.1 hγ.2 hμ hℓ
    hf.measurable.ennreal_ofReal hE.measurable.ennreal_ofReal ENNReal.ofReal_ne_top
    (fun T r₁ hr₁ r hr => ?_) hr
  · refine h1.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (p := 3 * Real.exp 8 * C) (by positivity),
      mul_assoc (ENNReal.ofReal _)]
    refine mul_le_mul_right ?_ _
    rw [mul_add]
    refine add_le_add_left (le_mul_of_one_le_left' ?_) _
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (by positivity))
  · have h2 := ENNReal.ofReal_le_ofReal (H T r₁ hr₁ r hr)
    have h3 : Continuous fun t => f r₁ t + E t := by fun_prop
    rw [ofReal_intervalIntegral (by fun_prop) (h0 r) (by linarith), ENNReal.ofReal_mul hC,
      ENNReal.ofReal_add (intervalIntegral.integral_nonneg (by linarith) fun t _ =>
        add_nonneg (h0 r₁ t) (hE0 t)) (intervalIntegral.integral_nonneg hr₁.1.le fun s _ =>
          intervalIntegral.integral_nonneg (by linarith) fun t _ => h0 s t),
      ofReal_intervalIntegral h3 (fun t => add_nonneg (h0 r₁ t) (hE0 t)) (by linarith),
      ofReal_intervalIntegral_intervalIntegral hf h0 hr₁.1.le (by linarith)] at h2
    refine h2.trans_eq (congrArg _ ?_)
    rw [lintegral_lintegral_swap hf.measurable.ennreal_ofReal.aemeasurable,
      ← lintegral_add_left h3.measurable.ennreal_ofReal]
    exact lintegral_congr fun t => congrArg (· + _) (ENNReal.ofReal_add (h0 r₁ t) (hE0 t))

/-- Weighted means over the parts of lines that are far away. -/
private theorem lintegral_far_le {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    (h0 : ∀ s t, 0 ≤ f s t) {E : ℝ → ℝ} (hE : Continuous E) (hE0 : ∀ t, 0 ≤ E t) {C μ ν γ T₀ L : ℝ}
    (hC : 0 ≤ C) (hγ : 0 ≤ γ) (hL : 0 < L) (hγL : γ * L ≤ 1) (hμ : μ ≤ ν)
    {s : ℝ} (H : ∀ T, T₀ ≤ |T| → ∫ t in (T - L)..(T + L), f s t ≤
      C * ((∫ t in (T - 2 * L)..(T + 2 * L), E t) +
        L⁻¹ * ∫ s in μ..ν, ∫ t in (T - 2 * L)..(T + 2 * L), f s t)) :
    ∫⁻ t in {t | T₀ + L ≤ |t|}, timeWeight γ t * ENNReal.ofReal (f s t) ≤
      ENNReal.ofReal (3 * Real.exp 8 * C) * ((∫⁻ t, timeWeight γ t * ENNReal.ofReal (E t)) +
        ENNReal.ofReal L⁻¹ * ∫⁻ s in Icc μ ν, ∫⁻ t, timeWeight γ t * ENNReal.ofReal (f s t)) := by
  have hfm := hf.measurable.ennreal_ofReal
  have hEm := hE.measurable.ennreal_ofReal
  have hG : Measurable fun t => ∫⁻ s in Icc μ ν, ENNReal.ofReal (f s t) := hfm.lintegral_prod_left'
  have hF : Measurable fun t => ENNReal.ofReal C * (ENNReal.ofReal (E t) +
      ENNReal.ofReal L⁻¹ * ∫⁻ s in Icc μ ν, ENNReal.ofReal (f s t)) :=
    (hEm.add (hG.const_mul _)).const_mul _
  have h1 := lintegral_timeWeight_mul_le (γ := γ) (h := L) (A := T₀) hγ hL hγL
    (f := fun t => ENNReal.ofReal (f s t)) (by fun_prop) hF fun T hT => ?_
  · refine h1.trans ?_
    have hwE : Measurable fun t => timeWeight γ t * ENNReal.ofReal (E t) :=
      (measurable_timeWeight γ).mul hEm
    have hwf : Measurable fun p : ℝ × ℝ => timeWeight γ p.1 * ENNReal.ofReal (f p.2 p.1) :=
      ((measurable_timeWeight γ).comp measurable_fst).mul (hfm.comp measurable_swap)
    simp only [mul_left_comm _ (ENNReal.ofReal C)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right ?_ _
    simp only [mul_add]
    rw [lintegral_add_left hwE]
    refine add_le_add_right (le_of_eq ?_) _
    simp only [mul_left_comm _ (ENNReal.ofReal L⁻¹)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap
      (f := fun s t => timeWeight γ t * ENNReal.ofReal (f s t))
        (hwf.comp measurable_swap).aemeasurable]
    exact congrArg _ (lintegral_congr fun t =>
      (lintegral_const_mul _ (hfm.comp measurable_prodMk_right)).symm)
  · have h2 := ENNReal.ofReal_le_ofReal (H T hT)
    rw [ofReal_intervalIntegral (by fun_prop) (h0 s) (by linarith), ENNReal.ofReal_mul hC,
      ENNReal.ofReal_add (intervalIntegral.integral_nonneg (by linarith) fun t _ => hE0 t)
        (mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hμ fun s _ =>
          intervalIntegral.integral_nonneg (by linarith) fun t _ => h0 s t)),
      ofReal_intervalIntegral hE hE0 (by linarith), ENNReal.ofReal_mul (by positivity),
      ofReal_intervalIntegral_intervalIntegral hf h0 hμ (by linarith),
      lintegral_lintegral_swap hfm.aemeasurable, ← lintegral_const_mul _ hG,
      ← lintegral_add_left hEm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h2
    exact h2.trans (lintegral_mono_set (Icc_subset_Icc (by linarith) (by linarith)))

/-- The two edges are symmetric. -/
private theorem setLIntegral_one_sub (m : ℝ → ℝ≥0∞) (a b : ℝ) :
    ∫⁻ r in Icc a b, m (1 - r) = ∫⁻ s in Icc (1 - b) (1 - a), m s := by
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_sub_left_eq_self ((Icc (1 - b) (1 - a)).indicator m) 1]
  refine lintegral_congr fun r => ?_
  by_cases hr : r ∈ Icc a b
  · rw [indicator_of_mem hr, indicator_of_mem (show 1 - r ∈ Icc (1 - b) (1 - a) from
      ⟨by linarith [hr.2], by linarith [hr.1]⟩)]
  · rw [indicator_of_notMem hr, indicator_of_notMem]
    exact fun h => hr ⟨by linarith [h.2], by linarith [h.1]⟩

/-- **Most of the mass is in a compact part**, and the lines near the edges have bounded mass. -/
theorem exists_lintegral_le {C ℓ T₀ : ℝ} (hC : 0 ≤ C) (hℓ : 0 < ℓ) (hℓ2 : ℓ ≤ 1 / 2) :
    ∃ K A r₀ ε₀ : ℝ, 0 ≤ K ∧ 0 < r₀ ∧ r₀ ≤ ℓ / 2 ∧ 0 < ε₀ ∧ ∀ μ ∈ Ioo 0 r₀, ∀ γ ∈ Icc 0 ε₀,
      ∀ (f : ℝ → ℝ → ℝ) (E : ℝ → ℝ),
      Continuous (Function.uncurry f) → (∀ s t, 0 ≤ f s t) → Continuous E → (∀ t, 0 ≤ E t) →
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ T, ∀ r₁ ∈ Ioc μ ℓ, ∀ r ∈ Icc μ r₁,
        ∫ t in T..(T + 1), f (1 / 2 + σ * (1 / 2 - r)) t ≤
          C * ((∫ t in (T - 1)..(T + 2), f (1 / 2 + σ * (1 / 2 - r₁)) t + E t) +
            ∫ r in μ..r₁, ∫ t in (T - 1)..(T + 2), f (1 / 2 + σ * (1 / 2 - r)) t)) →
      (∀ L ≥ 1, ∀ T : ℝ, T₀ + 2 * L ≤ |T| → ∀ s ∈ Icc μ (1 - μ), ∫ t in (T - L)..(T + L), f s t ≤
        C * ((∫ t in (T - 2 * L)..(T + 2 * L), E t) +
          L⁻¹ * ∫ s in μ..(1 - μ), ∫ t in (T - 2 * L)..(T + 2 * L), f s t)) →
      let e := ∫⁻ t, timeWeight γ t * ENNReal.ofReal (E t)
      let M := ∫⁻ s in Icc μ (1 - μ), ∫⁻ t, timeWeight γ t * ENNReal.ofReal (f s t)
      (∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ r ∈ Icc μ (ℓ / 2),
        ∫⁻ t, timeWeight γ t * ENNReal.ofReal (f (1 / 2 + σ * (1 / 2 - r)) t) ≤
          ENNReal.ofReal K * (e + M)) ∧
      (e ≤ ENNReal.ofReal ε₀ * M → M ≠ ⊤ →
        M ≤ 2 * ∫⁻ s in Icc r₀ (1 - r₀), ∫⁻ t in Icc (-A) A, ENNReal.ofReal (f s t)) := by
  set K₃ := 3 * Real.exp 8 * C
  have hK₃ : 0 ≤ K₃ := by positivity
  set K₂ := K₃ * (2 / ℓ + 1)
  have hK₂ : 0 ≤ K₂ := by positivity
  set L := 8 * K₃ + 1
  have hL1 : 1 ≤ L := by simp only [L]; linarith
  have hL : 0 < L := one_pos.trans_le hL1
  refine ⟨K₂, T₀ + 2 * L + L, min (ℓ / 2) (1 / (16 * K₂ + 1)), L⁻¹, by positivity,
    by positivity, min_le_left _ _, by positivity, fun μ hμ γ hγ f E hf hf0 hE hE0 H2 H3 => ?_⟩
  intro e M
  have hμℓ : μ < ℓ / 2 := hμ.2.trans_le (min_le_left _ _)
  have hL2 : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL1
  have hγ1 : γ ∈ Icc 0 1 := ⟨hγ.1, hγ.2.trans hL2⟩
  have hwf : Measurable fun p : ℝ × ℝ => timeWeight γ p.2 * ENNReal.ofReal (f p.1 p.2) :=
    ((measurable_timeWeight γ).comp measurable_snd).mul hf.measurable.ennreal_ofReal
  have hm := hwf.lintegral_prod_right' (ν := volume)
  set m : ℝ → ℝ≥0∞ := fun s => ∫⁻ t, timeWeight γ t * ENNReal.ofReal (f s t)
  have h1 (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (r : ℝ) (hr : r ∈ Icc μ (ℓ / 2)) :
      m (1 / 2 + σ * (1 / 2 - r)) ≤ ENNReal.ofReal K₂ * (e + M) := by
    have hc : Continuous (Function.uncurry fun r t => f (1 / 2 + σ * (1 / 2 - r)) t) := by
      fun_prop
    refine (lintegral_edge_le hc (fun r t => hf0 _ t) hE hE0 hC hμℓ hℓ hγ1 (H2 σ hσ) hr).trans ?_
    refine mul_le_mul_right (add_le_add_right ?_ _) _
    rcases hσ with rfl | rfl
    · have h2 (r : ℝ) : 1 / 2 + 1 * (1 / 2 - r) = 1 - r := by ring
      simp only [h2]
      rw [setLIntegral_one_sub m]
      exact lintegral_mono_set (Icc_subset_Icc (by linarith) le_rfl)
    · have h2 (r : ℝ) : 1 / 2 + -1 * (1 / 2 - r) = r := by ring
      simp only [h2]
      exact lintegral_mono_set (Icc_subset_Icc le_rfl (by linarith))
  refine ⟨h1, fun he hM => ?_⟩
  have he1 : ENNReal.ofReal K₂ * (e + M) ≤ ENNReal.ofReal (2 * K₂) * M := by
    rw [mul_comm 2 K₂, ENNReal.ofReal_mul hK₂, mul_assoc, ENNReal.ofReal_ofNat, two_mul]
    exact mul_le_mul_right (add_le_add_left
      (he.trans (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 hL2))) _) _
  set r₀ := min (ℓ / 2) (1 / (16 * K₂ + 1))
  set A := T₀ + 2 * L + L
  set Q := ∫⁻ s in Icc r₀ (1 - r₀), ∫⁻ t in Icc (-A) A, ENNReal.ofReal (f s t)
  have hr₀ : 0 < r₀ := hμ.1.trans hμ.2
  have hr₀ℓ : r₀ ≤ ℓ / 2 := min_le_left _ _
  -- the parts near the edges
  have h2 : ENNReal.ofReal (2 * K₂) * M * volume (Icc μ r₀) ≤ ENNReal.ofReal (1 / 8) * M := by
    rw [mul_right_comm, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h3 : r₀ * (16 * K₂ + 1) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    linarith [mul_nonneg hK₂ hμ.1.le]
  have h3 : ∫⁻ s in Icc μ r₀, m s ≤ ENNReal.ofReal (1 / 8) * M := by
    refine le_trans ?_ h2
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    have h4 := (h1 (-1) (.inr rfl) s ⟨hs.1, hs.2.trans hr₀ℓ⟩).trans he1
    rwa [show 1 / 2 + -1 * (1 / 2 - s) = s by ring] at h4
  have h4 : ∫⁻ s in Icc (1 - r₀) (1 - μ), m s ≤ ENNReal.ofReal (1 / 8) * M := by
    refine le_trans ?_ h2
    rw [← setLIntegral_one_sub m, ← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
    have h5 := (h1 1 (.inl rfl) s ⟨hs.1, hs.2.trans hr₀ℓ⟩).trans he1
    rwa [show 1 / 2 + 1 * (1 / 2 - s) = 1 - s by ring] at h5
  -- the part far away
  have h5 (s : ℝ) (hs : s ∈ Icc r₀ (1 - r₀)) :
      m s ≤ (∫⁻ t in Icc (-A) A, ENNReal.ofReal (f s t)) + ENNReal.ofReal (1 / 4) * M := by
    have h6 := lintegral_far_le (μ := μ) (ν := 1 - μ) (T₀ := T₀ + 2 * L) (γ := γ) hf hf0 hE hE0 hC
      hγ.1 hL ((mul_le_mul_of_nonneg_right hγ.2 hL.le).trans_eq (inv_mul_cancel₀ hL.ne'))
        (by linarith) (H3 L hL1 · · s ⟨by linarith [hμ.2, hs.1], by linarith [hμ.2, hs.2]⟩)
    have h7 : ENNReal.ofReal K₃ * (e + ENNReal.ofReal L⁻¹ * M) ≤ ENNReal.ofReal (1 / 4) * M := by
      refine (mul_le_mul_right (add_le_add_left he _) _).trans ?_
      rw [← two_mul, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hK₃,
        ← ENNReal.ofReal_mul (by positivity)]
      refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
      rw [← div_eq_mul_inv, div_le_iff₀ hL]
      simp only [L]
      linarith
    have h8 : (univ : Set ℝ) ⊆ Icc (-A) A ∪ {t | A ≤ |t|} := fun t _ =>
      (le_total |t| A).imp abs_le.1 id
    calc m s = ∫⁻ t in univ, timeWeight γ t * ENNReal.ofReal (f s t) := by
          rw [Measure.restrict_univ]
      _ ≤ _ := (lintegral_mono_set h8).trans (lintegral_union_le _ _ _)
      _ ≤ _ := add_le_add (lintegral_mono fun t =>
          mul_le_of_le_one_left' (timeWeight_le_one γ t)) (h6.trans h7)
  have h6 : M ≤ ENNReal.ofReal (1 / 8) * M + (Q + ENNReal.ofReal (1 / 4) * M) +
      ENNReal.ofReal (1 / 8) * M := by
    have h7 : Icc μ (1 - μ) ⊆ Icc μ r₀ ∪ Icc r₀ (1 - r₀) ∪ Icc (1 - r₀) (1 - μ) := fun s hs => by
      rcases le_total s r₀ with h | h
      · exact .inl (.inl ⟨hs.1, h⟩)
      · exact (le_total s (1 - r₀)).imp (fun h' => .inr ⟨h, h'⟩) fun h' => ⟨h', hs.2⟩
    refine (lintegral_mono_set h7).trans ((lintegral_union_le _ _ _).trans (add_le_add
      ((lintegral_union_le _ _ _).trans (add_le_add h3 ?_)) h4))
    refine (setLIntegral_mono' measurableSet_Icc h5).trans ?_
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Icc]
    refine add_le_add_right (mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 ?_)) _
    linarith
  have h7 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
      ENNReal.ofReal a * M + ENNReal.ofReal b * M = ENNReal.ofReal (a + b) * M := by
    rw [ENNReal.ofReal_add ha hb, add_mul]
  have h8 : M = ENNReal.ofReal (1 / 2) * M + ENNReal.ofReal (1 / 2) * M := by
    rw [h7 (by norm_num) (by norm_num)]
    norm_num
  have h9 : ENNReal.ofReal (1 / 2) * M ≤ Q := by
    refine (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM)).1
      (h8.symm.trans_le (h6.trans_eq ?_))
    rw [add_left_comm, add_assoc, add_assoc, h7 (by norm_num) (by norm_num),
      h7 (by norm_num) (by norm_num)]
    norm_num
  rw [h8, two_mul]
  exact add_le_add h9 h9

end FloerAnalysis.NearbyStrips
