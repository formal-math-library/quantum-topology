/-
Clocks from windows.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenLength
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.Integral

/-!
# Clocks from windows

A window reads a map of the strip along one line `s = s₀` during a bounded time by a function of
the time and the value with a continuous derivative in the time.  Its integral depends
continuously on the map and translation moves it at the rate given by the derivative.  So,
normalised at a map that it sees move, it is a clock.

## Main definitions

* `FloerAnalysis.Orbits.windowValue`: the integral.

## Main results

* `FloerAnalysis.Orbits.hasDerivAt_windowValue`: the rate.
* `FloerAnalysis.Orbits.isClock_windowValue`: the clock.
-/

open Metric Set Filter MeasureTheory Function
open scoped Topology unitInterval

noncomputable section

namespace FloerAnalysis.Orbits

variable {X : Type*} [TopologicalSpace X] {ψ ψ' : ℝ → X → ℝ} {R : ℝ}

/-- The reading of a map of the strip in a window on the line `s₀`. -/
def windowValue (ψ : ℝ → X → ℝ) (s₀ : I) (f : C(ℝ × I, X)) : ℝ := ∫ t, ψ t (f (t, s₀))

omit [TopologicalSpace X] in
/-- A moved window is seen in a bounded time. -/
theorem support_window_subset {φ : ℝ → X → ℝ} (hsupp : ∀ t x, R ≤ |t| → φ t x = 0) {B c : ℝ}
    (hB : R + |c| < B) (g : ℝ → X) :
    support (fun t => φ (t - c) (g t)) ⊆ Ioc (-B) B := fun t ht => by
  have h : |t - c| < R := not_le.1 fun h => ht (hsupp _ _ h)
  have h1 := abs_lt.1 h
  have h2 := abs_le.1 (le_refl |c|)
  exact ⟨by linarith, by linarith⟩

variable (hψ : Continuous (uncurry ψ)) (hsupp : ∀ t x, R ≤ |t| → ψ t x = 0)
include hψ hsupp

/-- The reading is continuous. -/
theorem continuous_windowValue (s₀ : I) : Continuous (windowValue ψ s₀) := by
  have he : Continuous fun q : C(ℝ × I, X) × ℝ => q.1 (q.2, s₀) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (f := fun (f : C(ℝ × I, X)) t => ψ t (f (t, s₀)))
    (hψ.comp (continuous_snd.prodMk he))
    (-(R + 1)) (R + 1)).congr fun f => ?_
  exact intervalIntegral.integral_eq_integral_of_support_subset (fun t ht =>
    support_window_subset hsupp (c := 0) (by simp) (fun t => f (t, s₀))
      (by simpa only [mem_support, sub_zero] using ht))

variable (hψ' : Continuous (uncurry ψ')) (hd : ∀ t x, HasDerivAt (fun t => ψ t x) (ψ' t x) t)
  (hsupp' : ∀ t x, R ≤ |t| → ψ' t x = 0)
include hψ' hd hsupp'

/-- **The rate of the reading.** -/
theorem hasDerivAt_windowValue (s₀ : I) (f : C(ℝ × I, X)) (a₀ : ℝ) :
    HasDerivAt (fun a => windowValue ψ s₀ (shiftForm a f))
      (-windowValue ψ' s₀ (shiftForm a₀ f)) a₀ := by
  have hshift : ∀ (φ : ℝ → X → ℝ) a, windowValue φ s₀ (shiftForm a f) =
      ∫ t, φ (t - a) (f (t, s₀)) := fun φ a => by
    rw [windowValue, ← integral_add_right_eq_self (fun t => φ (t - a) (f (t, s₀))) a]
    simp [shiftForm_apply]
  set B := R + |a₀| + 2
  have hsub : ∀ (φ : ℝ → X → ℝ), (∀ t x, R ≤ |t| → φ t x = 0) → ∀ a ∈ closedBall a₀ 1,
      ∫ t in (-B)..B, φ (t - a) (f (t, s₀)) = ∫ t, φ (t - a) (f (t, s₀)) := fun φ hφ a ha =>
    intervalIntegral.integral_eq_integral_of_support_subset (support_window_subset hφ (by
      rw [mem_closedBall, Real.dist_eq] at ha
      linarith [abs_sub_abs_le_abs_sub a a₀]) fun t => f (t, s₀))
  have hg : Continuous fun q : ℝ × ℝ => (q.2 - q.1, f (q.2, s₀)) :=
    (continuous_snd.sub continuous_fst).prodMk
      (f.continuous.comp (continuous_snd.prodMk continuous_const))
  obtain ⟨K, hK⟩ := (isCompact_closedBall a₀ 1).prod (isCompact_uIcc (a := -B) (b := B))
    |>.exists_bound_of_continuousOn (hψ'.comp hg).continuousOn
  have hF : ∀ {φ : ℝ → X → ℝ}, Continuous (uncurry φ) → ∀ a,
      Continuous fun t => φ (t - a) (f (t, s₀)) := fun {φ} hφ a =>
    hφ.comp (hg.comp (Continuous.prodMk_right a))
  have key := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun a t => ψ (t - a) (f (t, s₀))) (F' := fun a t => -ψ' (t - a) (f (t, s₀)))
    (μ := volume) (a := -B) (b := B) (bound := fun _ => K) (closedBall_mem_nhds a₀ one_pos)
    (Eventually.of_forall fun a => (hF hψ a).aestronglyMeasurable)
    ((hF hψ a₀).intervalIntegrable _ _)
    (hF hψ' a₀).neg.aestronglyMeasurable
    (Eventually.of_forall fun t ht a ha => by
      rw [norm_neg]
      exact hK (a, t) ⟨ha, uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun t _ a _ => by
      have h := (hd (t - a) (f (t, s₀))).comp a ((hasDerivAt_id a).const_sub t)
      simpa [Function.comp_def] using h)).2
  rw [intervalIntegral.integral_neg, hsub ψ' hsupp' a₀ (mem_closedBall_self zero_le_one),
    ← hshift] at key
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [closedBall_mem_nhds a₀ one_pos] with a ha
  rw [hshift, hsub ψ hsupp a ha]

/-- **The clock of a window** that sees a map move. -/
theorem isClock_windowValue (s₀ : I) {v : C(closedBall (0 : ℂ) 1, X)}
    (hne : windowValue ψ' s₀ (arcForm v) ≠ 0) :
    IsClock v (fun f => windowValue ψ s₀ f - windowValue ψ s₀ (arcForm v))
      (fun f => -windowValue ψ' s₀ f) where
  continuous := (continuous_windowValue hψ hsupp s₀).sub continuous_const
  continuous_rate := (continuous_windowValue hψ' hsupp' s₀).neg
  hasDerivAt f a := (hasDerivAt_windowValue hψ hsupp hψ' hd hsupp' s₀ f a).sub_const _
  eq_zero := sub_self _
  rate_ne_zero := neg_ne_zero.2 hne

end FloerAnalysis.Orbits
