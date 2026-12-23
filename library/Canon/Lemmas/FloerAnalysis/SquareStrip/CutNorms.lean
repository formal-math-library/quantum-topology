/-
Norms of functions that are cut off on a wide strip.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WideBounds

/-!
# Norms of functions that are cut off

Functions on the plane are paths of functions on an interval. We bound the norms of functions that
are cut off, and those of functions with smaller values.

## Main results

* `FloerAnalysis.IsPlanePath.norm_le`
* `FloerAnalysis.IsPlanePath.integral_norm_cutStrip_sq_le`
-/

open MeasureTheory Set
open FurtherProofs.InstantonKnot (SquarePaths)
open scoped BoundedContinuousFunction ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {α β : ℝ} {f f' : ℂ → EuclideanSpace ℂ (Fin d)}
  {x y : SquarePaths (IntervalFunctions d α β)} {η : Fin d → ℝ → ℝ} {τ : ℂ → ℝ}

/-- Smaller functions have smaller paths. -/
theorem IsPlanePath.norm_le (hx : IsPlanePath f x) (hy : IsPlanePath f' y)
    (h : ∀ z, ‖f' z‖ ≤ ‖f z‖) : ‖y‖ ≤ ‖x‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [hx, hy] with t h1 h2
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [h1, h2] with s h3 h4
  rw [h3, h4]
  exact h _

/-- Sums of functions give sums of paths. -/
theorem IsPlanePath.add (hx : IsPlanePath f x) (hy : IsPlanePath f' y) :
    IsPlanePath (fun z => f z + f' z) (x + y) := by
  filter_upwards [hx, hy, Lp.coeFn_add x y] with t h1 h2 h3
  rw [h3, Pi.add_apply]
  filter_upwards [h1, h2, Lp.coeFn_add (x t) (y t)] with s h4 h5 h6
  rw [h6, Pi.add_apply, h4, h5]

/-- Multiples of functions give multiples of paths. -/
theorem IsPlanePath.smul (hx : IsPlanePath f x) (c : ℝ) : IsPlanePath (c • f) (c • x) := by
  filter_upwards [hx, Lp.coeFn_smul c x] with t h1 h2
  rw [h2, Pi.smul_apply]
  filter_upwards [h1, Lp.coeFn_smul c (x t)] with s h3 h4
  rw [h4, Pi.smul_apply, h3, Pi.smul_apply]

/-- Multiples of functions that are real on the edges. -/
theorem IsStripTest.smul (hf : IsStripTest α β f) (c : ℝ) : IsStripTest α β (c • f) where
  contDiff := hf.contDiff.const_smul c
  hasCompactSupport := hf.hasCompactSupport.smul_left (f := fun _ => c)
  left t := by rw [Pi.smul_apply, map_smul, hf.left]
  right t := by rw [Pi.smul_apply, map_smul, hf.right]

/-- The energy of a function on the strip. -/
theorem IsStripTest.integral_norm_sq_add_le (hf : IsStripTest α β f)
    {S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    {m c : Fin d → ℝ × ℝ →ᵇ ℝ} (hx : IsPlanePath f x) (hy : IsPlanePath (wideOperator S m c f) y) :
    ∫ z in {z : ℂ | z.re ∈ Icc α β}, (‖wideOperator S m c f z‖ ^ 2 + ‖f z‖ ^ 2) ≤
      (‖x‖ + ‖y‖) ^ 2 := by
  have h1 : Integrable fun z => ‖f z‖ ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (hf.contDiff.continuous.norm.pow 2)
      (hf.hasCompactSupport.mono fun z hz h => hz (by simp [h]))
  rw [integral_add (integrable_norm_wideOperator_sq S m c hf.contDiff
      hf.hasCompactSupport).integrableOn h1.integrableOn,
    ← hx.norm_sq_eq hf.contDiff.continuous.aestronglyMeasurable,
    ← hy.norm_sq_eq (aestronglyMeasurable_wideOperator S m c hf.contDiff)]
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- Functions that are cut off have smaller values. -/
theorem norm_cutStrip_le (hη : ∀ j s, η j s ∈ Icc (0 : ℝ) 1) (hτ : ∀ z, τ z ∈ Icc (0 : ℝ) 1)
    (f : ℂ → EuclideanSpace ℂ (Fin d)) (z : ℂ) : ‖cutStrip η τ f z‖ ≤ ‖f z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h1 : ‖cutStrip η τ f z j‖ = (η j z.re * τ z) * ‖f z j‖ := by
    simp [cutStrip, abs_of_nonneg (hη j _).1, abs_of_nonneg (hτ z).1]
  rw [h1]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hη j _).2 (hτ z).1 (hτ z).2)

/-- The norm of a function that is cut off. -/
theorem IsPlanePath.integral_norm_cutStrip_sq_le (hx : IsPlanePath f x)
    (hη : ∀ j s, η j s ∈ Icc (0 : ℝ) 1) (hη0 : ∀ j, ∀ s ∉ Icc α β, η j s = 0)
    (hτ : ∀ z, τ z ∈ Icc (0 : ℝ) 1) (hc : Continuous (cutStrip η τ f))
    (hcc : HasCompactSupport (cutStrip η τ f)) : ∫ z, ‖cutStrip η τ f z‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  obtain ⟨y, hy⟩ := exists_isPlanePath (α := α) (β := β) hc hcc
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {z : ℂ | z.re ∈ Icc α β})
    fun z hz => ?_, ← hy.norm_sq_eq hc.aestronglyMeasurable]
  · exact pow_le_pow_left₀ (norm_nonneg _) (hx.norm_le hy (norm_cutStrip_le hη hτ f)) 2
  · rw [show cutStrip η τ f z = 0 from PiLp.ext fun j => by simp [cutStrip, hη0 j _ hz]]
    simp

/-- Bounds for the path of a function on the strip. -/
theorem IsPlanePath.norm_le_of_integral_le {G : ℂ → ℝ} {E : ℝ} (hE0 : 0 ≤ E)
    (hx : IsPlanePath f x) (hf : Continuous f) (hG : Continuous G) (hGc : HasCompactSupport G)
    (h : ∀ z, ‖f z‖ ^ 2 ≤ 9 * G z) (hE : ∫ z in {z : ℂ | z.re ∈ Icc α β}, G z ≤ E ^ 2) :
    ‖x‖ ≤ 3 * E := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [hx.norm_sq_eq hf.aestronglyMeasurable]
  refine (integral_mono_of_nonneg (.of_forall fun z => sq_nonneg _)
    ((hG.integrable_of_hasCompactSupport hGc).restrict.const_mul 9) (.of_forall h)).trans ?_
  rw [integral_const_mul]
  linarith

end FloerAnalysis
