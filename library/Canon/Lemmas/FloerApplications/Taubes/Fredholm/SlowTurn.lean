/-
Two functions on the line whose squares add up to one and that change slowly.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Slow cut-offs

The cosine and the sine of an angle that grows from `0` to `π / 2` between `T / 3` and `2 T / 3`.
Their derivatives are at most a constant over `T`.

## Main definitions

* `FarFloer.Taubes.slowCos T`, `FarFloer.Taubes.slowSin T`

## Main results

* `FarFloer.Taubes.exists_abs_deriv_slow_le`
-/

open Set Topology
open scoped ContDiff

noncomputable section

namespace FarFloer.Taubes

/-- An angle that grows from `0` to `π / 2` between `T / 3` and `2 T / 3`. -/
def slowAngle (T x : ℝ) : ℝ := Real.pi / 2 * Real.smoothTransition (3 * x / T - 1)

/-- A function that falls slowly from one to zero. -/
def slowCos (T x : ℝ) : ℝ := Real.cos (slowAngle T x)

/-- A function that grows slowly from zero to one. -/
def slowSin (T x : ℝ) : ℝ := Real.sin (slowAngle T x)

theorem contDiff_slowAngle (T : ℝ) : ContDiff ℝ ∞ (slowAngle T) :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem contDiff_slowCos (T : ℝ) : ContDiff ℝ ∞ (slowCos T) :=
  Real.contDiff_cos.comp (contDiff_slowAngle T)

theorem contDiff_slowSin (T : ℝ) : ContDiff ℝ ∞ (slowSin T) :=
  Real.contDiff_sin.comp (contDiff_slowAngle T)

theorem slowCos_sq_add_slowSin_sq (T x : ℝ) : slowCos T x ^ 2 + slowSin T x ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

theorem abs_slowCos_le (T x : ℝ) : |slowCos T x| ≤ 1 := Real.abs_cos_le_one _

theorem abs_slowSin_le (T x : ℝ) : |slowSin T x| ≤ 1 := Real.abs_sin_le_one _

variable {T x : ℝ}

theorem slowAngle_of_le (hT : 0 < T) (h : 3 * x ≤ T) : slowAngle T x = 0 := by
  rw [slowAngle, Real.smoothTransition.zero_of_nonpos, mul_zero]
  rw [sub_nonpos, div_le_one hT]
  exact h

theorem slowAngle_of_ge (hT : 0 < T) (h : 2 * T ≤ 3 * x) : slowAngle T x = Real.pi / 2 := by
  rw [slowAngle, Real.smoothTransition.one_of_one_le, mul_one]
  rw [le_sub_iff_add_le, le_div_iff₀ hT]
  linarith

theorem slowCos_of_le (hT : 0 < T) (h : 3 * x ≤ T) : slowCos T x = 1 := by
  rw [slowCos, slowAngle_of_le hT h, Real.cos_zero]

theorem slowSin_of_le (hT : 0 < T) (h : 3 * x ≤ T) : slowSin T x = 0 := by
  rw [slowSin, slowAngle_of_le hT h, Real.sin_zero]

theorem slowCos_of_ge (hT : 0 < T) (h : 2 * T ≤ 3 * x) : slowCos T x = 0 := by
  rw [slowCos, slowAngle_of_ge hT h, Real.cos_pi_div_two]

theorem slowSin_of_ge (hT : 0 < T) (h : 2 * T ≤ 3 * x) : slowSin T x = 1 := by
  rw [slowSin, slowAngle_of_ge hT h, Real.sin_pi_div_two]

theorem deriv_slow_eq_zero (hT : 0 < T) (h : 3 * x < T ∨ 2 * T < 3 * x) :
    deriv (slowCos T) x = 0 ∧ deriv (slowSin T) x = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, slowAngle T =ᶠ[𝓝 x] fun _ => a := by
    rcases h with h | h
    · refine ⟨0, ?_⟩
      filter_upwards [(isOpen_lt (continuous_const_mul 3) continuous_const).mem_nhds h] with y hy
      exact slowAngle_of_le hT (le_of_lt hy)
    · refine ⟨Real.pi / 2, ?_⟩
      filter_upwards [(isOpen_lt continuous_const (continuous_const_mul 3)).mem_nhds h] with y hy
      exact slowAngle_of_ge hT (le_of_lt hy)
  exact ⟨((ha.fun_comp Real.cos).deriv_eq).trans (deriv_const _ _),
    ((ha.fun_comp Real.sin).deriv_eq).trans (deriv_const _ _)⟩

/-- The slope of the smooth step is bounded. -/
private theorem exists_abs_deriv_smoothTransition_le :
    ∃ C, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hs : HasCompactSupport (deriv Real.smoothTransition) :=
    HasCompactSupport.intro (K := Icc 0 1) isCompact_Icc fun x hx => by
      rcases not_and_or.1 hx with h | h
      · refine ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      · refine ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl)
  exact ⟨C, (norm_nonneg _).trans (hC 0), fun x => by simpa using hC x⟩

/-- **The derivatives** are at most a constant over `T`. -/
theorem exists_abs_deriv_slow_le : ∃ C, 0 ≤ C ∧ ∀ T > 0, ∀ x,
    |deriv (slowCos T) x| ≤ C / T ∧ |deriv (slowSin T) x| ≤ C / T := by
  obtain ⟨C, hC, h⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨Real.pi / 2 * (C * 3), by positivity, fun T hT x => ?_⟩
  have h1 : HasDerivAt (slowAngle T)
      (Real.pi / 2 * (deriv Real.smoothTransition (3 * x / T - 1) * (3 / T))) x := by
    have h2 : HasDerivAt (fun x => 3 * x / T - 1) (3 / T) x := by
      simpa using (((hasDerivAt_id x).const_mul 3).div_const T).sub_const 1
    exact ((Real.smoothTransition.contDiff (n := 1).differentiable one_ne_zero
      _).hasDerivAt.comp x h2).const_mul _
  have h3 : |Real.pi / 2 * (deriv Real.smoothTransition (3 * x / T - 1) * (3 / T))| ≤
      Real.pi / 2 * (C * 3) / T := by
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < 3 / T by positivity),
      abs_of_pos (show 0 < Real.pi / 2 by positivity),
      show Real.pi / 2 * (C * 3) / T = Real.pi / 2 * (C * (3 / T)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (by positivity))
      (by positivity)
  have h4 : ∀ a : ℝ, |a| ≤ 1 →
      |a * (Real.pi / 2 * (deriv Real.smoothTransition (3 * x / T - 1) * (3 / T)))| ≤
        Real.pi / 2 * (C * 3) / T := fun a ha => by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans h3
  refine ⟨?_, ?_⟩
  · rw [show deriv (slowCos T) x = _ from ((Real.hasDerivAt_cos _).comp x h1).deriv]
    exact h4 _ (by rw [abs_neg]; exact Real.abs_sin_le_one _)
  · rw [show deriv (slowSin T) x = _ from ((Real.hasDerivAt_sin _).comp x h1).deriv]
    exact h4 _ (Real.abs_cos_le_one _)

/-- **Cut-offs** on the line: equal to one on longer and longer intervals, of bounded support, with
derivatives that tend to zero. -/
theorem exists_slowCutoff : ∃ φ : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (φ n)) ∧
    (∀ n s, φ n s ∈ Icc (0 : ℝ) 1 ∧ (|s| ≤ n → φ n s = 1) ∧ |deriv (φ n) s| ≤ 1 / (n + 1)) ∧
      ∀ n, ∃ R, ∀ s, R < |s| → φ n s = 0 := by
  obtain ⟨C, hC, h⟩ := exists_abs_deriv_slow_le
  have hT : ∀ n : ℕ, 0 < (2 * C + 3) * (n + 1 : ℝ) := fun n => by positivity
  have h0 : ∀ T x, 0 ≤ slowCos T x := fun T x => by
    have h1 := Real.smoothTransition.nonneg (3 * x / T - 1)
    have h2 := Real.smoothTransition.le_one (3 * x / T - 1)
    exact Real.cos_nonneg_of_mem_Icc ⟨by rw [slowAngle]; nlinarith [Real.pi_pos],
      by rw [slowAngle]; nlinarith [Real.pi_pos]⟩
  refine ⟨fun n s => slowCos ((2 * C + 3) * (n + 1)) s * slowCos ((2 * C + 3) * (n + 1)) (-s),
    fun n => (contDiff_slowCos _).mul ((contDiff_slowCos _).comp contDiff_neg),
    fun n s => ⟨⟨?_, ?_⟩, fun hs => ?_, ?_⟩, fun n => ⟨(2 * C + 3) * (n + 1), fun s hs => ?_⟩⟩
  · exact mul_nonneg (h0 _ _) (h0 _ _)
  · exact mul_le_one₀ (Real.cos_le_one _) (h0 _ _) (Real.cos_le_one _)
  · have h1 : 3 * |s| ≤ (2 * C + 3) * (n + 1) := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    change slowCos _ s * slowCos _ (-s) = 1
    rw [slowCos_of_le (hT n) (by linarith [le_abs_self s]),
      slowCos_of_le (hT n) (by linarith [neg_abs_le s]), one_mul]
  · have h1 : ∀ x, HasDerivAt (slowCos ((2 * C + 3) * (n + 1)))
        (deriv (slowCos ((2 * C + 3) * (n + 1))) x) x := fun x =>
      ((contDiff_slowCos _).differentiable (by simp) x).hasDerivAt
    refine (congrArg abs ((h1 s).mul ((h1 (-s)).comp s (hasDerivAt_neg s))).deriv).trans_le
      ((abs_add_le _ _).trans ?_)
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_one, mul_one]
    refine (add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_slowCos_le _ _))
      (mul_le_of_le_one_left (abs_nonneg _) (abs_slowCos_le _ _))).trans
        ((add_le_add (h _ (hT n) s).1 (h _ (hT n) (-s)).1).trans ?_)
    rw [← two_mul, mul_div_assoc', div_le_div_iff₀ (hT n) (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · change slowCos _ s * slowCos _ (-s) = 0
    have h1 := hT n
    rcases abs_choice s with h2 | h2
    · rw [slowCos_of_ge (x := s) h1 (by linarith), zero_mul]
    · rw [slowCos_of_ge (x := -s) h1 (by linarith), mul_zero]

end FarFloer.Taubes
