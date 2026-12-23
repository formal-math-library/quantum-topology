/-
Smooth dependence of an integral on a parameter, Hadamard's lemma, and division of smooth
functions of one real variable.
-/
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Division of smooth functions

If a smooth function `f` of one real variable vanishes at `s₀`, then `f s = (s - s₀) h s` for a
smooth function `h` (Hadamard's lemma); `h` is the mean value of the derivative of `f` over the
segment from `s₀` to `s`, and it is smooth because an integral over a compact interval depends
smoothly on a parameter.  Consequently the quotient `f / g` of two smooth functions extends
smoothly across the zeros of `g`, provided `f` vanishes there and the derivative of `g` does not.

## Main definitions and results

* `SmoothDivision.contDiff_intervalIntegral`: a smooth family of functions has an integral, over a
  compact interval, that is a smooth function of the parameter.
* `SmoothDivision.hadamard f s₀`: the Hadamard quotient of `f` at `s₀`, with
  `SmoothDivision.sub_mul_hadamard` and `SmoothDivision.contDiff_hadamard`.
* `SmoothDivision.quotient f g`: the quotient `f / g`, continued by `f' / g'` to the zeros of `g`,
  with `SmoothDivision.contDiff_quotient` and `SmoothDivision.mul_quotient`.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter

namespace SmoothDivision

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Differentiation under the integral sign for a family of functions on a compact interval
whose derivative in the parameter is jointly continuous. -/
theorem hasDerivAt_intervalIntegral_of_continuous
    {F F' : ℝ → ℝ → E} (hF : ∀ x t, HasDerivAt (fun x => F x t) (F' x t) x)
    (hFc : ∀ x, Continuous (F x))
    (hF' : Continuous (Function.uncurry F')) (a b x₀ : ℝ) :
    HasDerivAt (fun x => ∫ t in a..b, F x t) (∫ t in a..b, F' x₀ t) x₀ := by
  have hcomp : IsCompact (Metric.closedBall x₀ 1 ×ˢ uIcc a b) :=
    (isCompact_closedBall x₀ 1).prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF'.continuousOn
  have hF'c : ∀ x, Continuous (F' x) := fun x =>
    hF'.comp (Continuous.prodMk_right x)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ => C) (s := Metric.ball x₀ 1)
    (Metric.ball_mem_nhds x₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x => (hFc x).aestronglyMeasurable
  · exact (hFc x₀).intervalIntegrable a b
  · exact (hF'c x₀).aestronglyMeasurable
  · refine Eventually.of_forall fun t ht x hx => ?_
    exact hC (x, t) ⟨Metric.ball_subset_closedBall hx, uIoc_subset_uIcc ht⟩
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t _ x _ => hF x t

/-- The integral over a compact interval of a family of functions that depends smoothly on a
real parameter, jointly with the variable of integration, is a smooth function of the
parameter. -/
theorem contDiff_intervalIntegral {φ : ℝ → ℝ → E} (hφ : ContDiff ℝ ∞ (Function.uncurry φ))
    (a b : ℝ) : ContDiff ℝ ∞ fun x => ∫ t in a..b, φ x t := by
  suffices h : ∀ n : ℕ, ∀ φ : ℝ → ℝ → E, ContDiff ℝ ∞ (Function.uncurry φ) →
      ContDiff ℝ n fun x => ∫ t in a..b, φ x t from contDiff_infty.2 fun n => h n φ hφ
  intro n
  induction n with
  | zero =>
    intro φ hφ
    exact contDiff_zero.2
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hφ.continuous a b)
  | succ n ih =>
    intro φ hφ
    set φ' : ℝ → ℝ → E := fun x t => fderiv ℝ (Function.uncurry φ) (x, t) (1, 0) with hφ'
    have hder : ∀ x t, HasDerivAt (fun x => φ x t) (φ' x t) x := by
      intro x t
      have h1 : HasDerivAt (fun x : ℝ => ((x, t) : ℝ × ℝ)) (1, 0) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
      exact ((hφ.differentiable (by simp)) (x, t)).hasFDerivAt.comp_hasDerivAt x h1
    have hφ's : ContDiff ℝ ∞ (Function.uncurry φ') := by
      have h1 : ContDiff ℝ ∞ (fderiv ℝ (Function.uncurry φ)) := hφ.fderiv_right (by simp)
      have h2 : Function.uncurry φ' = fun p => fderiv ℝ (Function.uncurry φ) p (1, 0) := by
        funext p
        rfl
      rw [h2]
      exact h1.clm_apply contDiff_const
    have hcont : ∀ x, Continuous (φ x) := fun x =>
      hφ.continuous.comp (Continuous.prodMk_right x)
    have hD : ∀ x₀, HasDerivAt (fun x => ∫ t in a..b, φ x t) (∫ t in a..b, φ' x₀ t) x₀ :=
      fun x₀ => hasDerivAt_intervalIntegral_of_continuous hder hcont hφ's.continuous a b x₀
    have hderiv : deriv (fun x => ∫ t in a..b, φ x t) = fun x => ∫ t in a..b, φ' x t :=
      funext fun x => (hD x).deriv
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hD x).differentiableAt, ?_, ?_⟩
    · intro h
      exact absurd h (by simp)
    · rw [hderiv]
      exact ih φ' hφ's

/-- The Hadamard quotient of `f` at `s₀`: the mean value over `t` in `[0, 1]` of the derivative of
`f` at `s₀ + t (s - s₀)`.  For smooth `f` it is the smooth function `h` with
`f s - f s₀ = (s - s₀) h s`. -/
noncomputable def hadamard (f : ℝ → ℝ) (s₀ s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, deriv f (s₀ + t * (s - s₀))

/-- The Hadamard quotient of a smooth function is smooth. -/
theorem contDiff_hadamard {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s₀ : ℝ) :
    ContDiff ℝ ∞ (hadamard f s₀) := by
  have h1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have h2 : ContDiff ℝ ∞ (Function.uncurry fun s t : ℝ => deriv f (s₀ + t * (s - s₀))) := by
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => s₀ + p.2 * (p.1 - s₀) :=
      contDiff_const.add (contDiff_snd.mul (contDiff_fst.sub contDiff_const))
    exact h1.comp h3
  exact contDiff_intervalIntegral h2 0 1

/-- The Hadamard quotient at the base point is the derivative there. -/
theorem hadamard_self (f : ℝ → ℝ) (s₀ : ℝ) : hadamard f s₀ s₀ = deriv f s₀ := by
  simp [hadamard]

/-- **Hadamard's lemma**: `f s - f s₀ = (s - s₀) h s` for the Hadamard quotient `h` of a smooth
function `f` at `s₀`. -/
theorem sub_mul_hadamard {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s₀ s : ℝ) :
    (s - s₀) * hadamard f s₀ s = f s - f s₀ := by
  have hd : ∀ x, HasDerivAt f (deriv f x) x := fun x =>
    (hf.differentiable (by simp) x).hasDerivAt
  have h1 : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => f (s₀ + t * (s - s₀)))
      ((s - s₀) * deriv f (s₀ + t * (s - s₀))) t := by
    intro t _
    have h2 : HasDerivAt (fun t : ℝ => s₀ + t * (s - s₀)) (s - s₀) t := by
      simpa using ((hasDerivAt_id t).mul_const (s - s₀)).const_add s₀
    have h3 := (hd (s₀ + t * (s - s₀))).comp t h2
    rw [mul_comm] at h3
    exact h3
  have hcont : Continuous fun t : ℝ => (s - s₀) * deriv f (s₀ + t * (s - s₀)) := by
    have h4 : Continuous (deriv f) := (contDiff_infty_iff_deriv.1 hf).2.continuous
    fun_prop
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hcont.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at h5
  simpa [hadamard] using h5

/-- The quotient `f / g` of two real functions, continued to the zeros of the denominator `g` by
the quotient `f' / g'` of the derivatives. -/
noncomputable def quotient (f g : ℝ → ℝ) (s : ℝ) : ℝ :=
  if g s = 0 then deriv f s / deriv g s else f s / g s

/-- Away from the zeros of the denominator the quotient is the ordinary quotient. -/
theorem quotient_of_ne {f g : ℝ → ℝ} {s : ℝ} (h : g s ≠ 0) : quotient f g s = f s / g s :=
  if_neg h

/-- At a zero of the denominator the quotient is the quotient of the derivatives. -/
theorem quotient_of_eq {f g : ℝ → ℝ} {s : ℝ} (h : g s = 0) :
    quotient f g s = deriv f s / deriv g s :=
  if_pos h

/-- The quotient, multiplied by the denominator, gives back a numerator that vanishes at the
zeros of the denominator. -/
theorem mul_quotient {f g : ℝ → ℝ} (h : ∀ s, g s = 0 → f s = 0) (s : ℝ) :
    g s * quotient f g s = f s := by
  unfold quotient
  by_cases hg : g s = 0
  · simp [hg, h s hg]
  · rw [if_neg hg, mul_div_cancel₀ _ hg]

/-- **Division of smooth functions.**  If the smooth function `f` vanishes at the zeros of the
smooth function `g`, and the derivative of `g` does not vanish there, then the quotient `f / g`,
continued to the zeros of `g` by `f' / g'`, is smooth. -/
theorem contDiff_quotient {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ s, g s = 0 → f s = 0 ∧ deriv g s ≠ 0) : ContDiff ℝ ∞ (quotient f g) := by
  refine contDiff_iff_contDiffAt.2 fun s₀ => ?_
  by_cases h0 : g s₀ = 0
  · obtain ⟨hf0, hg'⟩ := h s₀ h0
    have hF := contDiff_hadamard hf s₀
    have hG := contDiff_hadamard hg s₀
    have hG0 : hadamard g s₀ s₀ ≠ 0 := by rwa [hadamard_self]
    have hev : ∀ᶠ s in 𝓝 s₀, hadamard g s₀ s ≠ 0 :=
      hG.continuous.continuousAt.eventually_ne hG0
    have heq : quotient f g =ᶠ[𝓝 s₀] fun s => hadamard f s₀ s / hadamard g s₀ s := by
      filter_upwards [hev] with s hs
      have e1 := sub_mul_hadamard hf s₀ s
      have e2 := sub_mul_hadamard hg s₀ s
      rw [hf0, sub_zero] at e1
      rw [h0, sub_zero] at e2
      unfold quotient
      by_cases hss : s = s₀
      · subst hss
        rw [if_pos h0, hadamard_self, hadamard_self]
      · have hsub : s - s₀ ≠ 0 := sub_ne_zero.2 hss
        have hgs : g s ≠ 0 := by
          rw [← e2]
          exact mul_ne_zero hsub hs
        rw [if_neg hgs, ← e1, ← e2, mul_div_mul_left _ _ hsub]
    exact (hF.contDiffAt.div hG.contDiffAt hG0).congr_of_eventuallyEq heq
  · have hev : ∀ᶠ s in 𝓝 s₀, g s ≠ 0 := hg.continuous.continuousAt.eventually_ne h0
    have heq : quotient f g =ᶠ[𝓝 s₀] fun s => f s / g s := by
      filter_upwards [hev] with s hs
      unfold quotient
      rw [if_neg hs]
    exact (hf.contDiffAt.div hg.contDiffAt h0).congr_of_eventuallyEq heq

end SmoothDivision
