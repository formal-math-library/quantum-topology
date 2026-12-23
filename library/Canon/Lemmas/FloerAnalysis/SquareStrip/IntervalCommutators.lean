/-
Multiplication with functions on an interval.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalInverse
import Canon.Lemmas.FloerAnalysis.TR.Superposition
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Multiplication with functions on an interval

Let `w` be a function on an interval whose values are complex linear maps, real ones at both ends.
Multiplication with `w` commutes with the derivative up to multiplication with the derivative of
`w`.

## Main results

* `FloerAnalysis.injective_intervalInverse`: the inverse of the derivative is injective.
* `FloerAnalysis.comp_intervalInverse_sub`: **the commutator** with the inverse of the derivative.
-/

open MeasureTheory Set Complex
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {α β : ℝ}

/-- The inverse of the derivative is injective. -/
theorem injective_intervalInverse (hαβ : α < β) :
    Function.Injective (intervalInverse α β : IntervalFunctions d α β →L[ℝ] _) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  have hi : Integrable f (volume.restrict (Icc α β)) := (Lp.memLp f).integrable one_le_two
  have h1 : ∀ᵐ s ∂volume.restrict (Icc α β), s ∈ Ioo α β → f s = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hi.locallyIntegrable.locallyIntegrableOn _) fun g hg hgc hgs => ext_inner_right ℝ fun v => ?_
    have h0 (s : ℝ) (hs : s ∉ Ioo α β) : g s = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hs (hgs h)
    have hg1 (s : ℝ) : HasDerivAt g (deriv g s) s := (hg.differentiable (by simp) s).hasDerivAt
    have hg0 : Continuous g := hg.continuous
    have hg2 : Continuous (deriv g) := hg.continuous_deriv (by simp)
    let F (s : ℝ) : EuclideanSpace ℂ (Fin d) := g s • (intervalMass α β : ℂ) • v - deriv g s • I • v
    have hF : MemLp F 2 (volume.restrict (Icc α β)) := by
      refine Continuous.memLp_of_hasCompactSupport (by fun_prop) ?_
      exact (hgc.smul_right (f' := fun _ => (intervalMass α β : ℂ) • v)).sub
        (hgc.deriv.smul_right (f' := fun _ => I • v))
    have h2 := intervalInverse_eq hαβ subset_rfl (u := fun s => g s • v)
      (u' := fun s => deriv g s • v) (f := hF.toLp F) (by fun_prop) (by fun_prop)
      (fun s _ => (hg1 s).smul_const v) (by simp [h0]) (by simp [h0])
      (((ae_restrict_iff' measurableSet_Icc).1 hF.coeFn_toLp).mono fun s h2 h3 => (h2 h3).trans
        (congrArg₂ (· - ·) (smul_comm _ _ _) (smul_comm _ _ _)))
    have h3 : ⟪f, intervalInverse α β (hF.toLp F)⟫ = 0 :=
      (isSymmetric_intervalInverse hαβ subset_rfl f (hF.toLp F)).symm.trans
        ((congrArg (fun x => ⟪x, hF.toLp F⟫) hf).trans (inner_zero_left _))
    have h4 : Integrable (fun s => g s • f s) (volume.restrict (Icc α β)) :=
      hi.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hg0 hgc
    rw [inner_zero_left, ← h3, L2.inner_def, real_inner_comm, ← integral_inner h4]
    refine integral_congr_ae ?_
    filter_upwards [h2, ae_restrict_mem measurableSet_Icc] with s h5 h6
    rw [h5, indicator_of_mem h6, inner_smul_right, inner_smul_right, real_inner_comm]
  refine Lp.ext ?_
  filter_upwards [h1, Lp.coeFn_zero (EuclideanSpace ℂ (Fin d)) 2 (volume.restrict (Icc α β)),
    ae_restrict_of_ae (s := Icc α β) (Ioo_ae_eq_Icc (a := α) (b := β) (μ := volume)).mem_iff,
    ae_restrict_mem measurableSet_Icc] with s h2 h3 h4 h5
  rw [h2 (h4.2 h5), h3, Pi.zero_apply]

variable {w w' : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}

/-- **The commutator** of a function `w` on the interval with the inverse of the derivative. -/
theorem comp_intervalInverse_sub (hαβ : α < β) (hw : ∀ s, HasDerivAt w (I • w' s) s)
    (hI : ∀ s v, w s (I • v) = I • w s v)
    (hα : ∀ v, conjVector d v = v → conjVector d (w α v) = w α v)
    (hβ : ∀ v, conjVector d v = v → conjVector d (w β v) = w β v) :
    fibreMul _ 2 w ∘L intervalInverse α β - intervalInverse α β ∘L fibreMul _ 2 w =
      intervalInverse α β ∘L fibreMul (volume.restrict (Icc α β)) 2 w' ∘L intervalInverse α β := by
  have h0 := BoundedContinuousFunction.toLp_denseRange (EuclideanSpace ℂ (Fin d))
    (volume.restrict (Icc α β)) ℝ (p := 2) (by simp)
  refine ContinuousLinearMap.ext fun f => h0.induction_on
    (p := fun f : IntervalFunctions d α β =>
      fibreMul _ 2 w (intervalInverse α β f) - intervalInverse α β (fibreMul _ 2 w f) =
        intervalInverse α β (fibreMul _ 2 w' (intervalInverse α β f))) f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun g => ?_
  have hg := BoundedContinuousFunction.coeFn_toLp (p := 2) (𝕜 := ℝ)
    (μ := volume.restrict (Icc α β)) g
  obtain ⟨u, hu, h1, h2, h3⟩ := exists_intervalInverse_eq hαβ subset_rfl g.continuous hg
  generalize (BoundedContinuousFunction.toLp 2 (volume.restrict (Icc α β)) ℝ) g = f at hg h3 ⊢
  have hc : Continuous u := continuous_iff_continuousAt.2 fun s => (hu s).continuousAt
  have h4 (s : ℝ) : HasDerivAt (fun s => w s (u s))
      ((I • w' s) (u s) + w s (I • (g s - (intervalMass α β : ℂ) • u s))) s :=
    (hw s).clm_apply (hu s)
  have h5 := intervalInverse_eq hαβ subset_rfl (u := fun s => w s (u s))
    (u' := fun s => (I • w' s) (u s) + w s (I • (g s - (intervalMass α β : ℂ) • u s)))
    (f := fibreMul _ 2 w f + fibreMul _ 2 w' (intervalInverse α β f)) (by fun_prop) (by fun_prop)
    (fun s _ => h4 s) (hα _ h1) (hβ _ h2) ?_
  · rw [sub_eq_iff_eq_add', ← map_add]
    refine Lp.ext (Filter.EventuallyEq.symm (h5.trans ?_))
    filter_upwards [coeFn_fibreMul w (intervalInverse α β f), h3, ae_restrict_mem measurableSet_Icc]
      with s h6 h7 h8
    rw [h6, h7, indicator_of_mem h8, indicator_of_mem h8]
  · refine ((ae_restrict_iff' measurableSet_Icc).1 ?_)
    filter_upwards [Lp.coeFn_add (fibreMul _ 2 w f) (fibreMul _ 2 w' (intervalInverse α β f)),
      coeFn_fibreMul w f, coeFn_fibreMul w' (intervalInverse α β f), h3, hg,
      ae_restrict_mem measurableSet_Icc] with s h6 h7 h8 h9 h10 h11
    rw [h6, Pi.add_apply, h7, h8, h9, h10, indicator_of_mem h11, hI, map_sub]
    have h12 : w s ((intervalMass α β : ℂ) • u s) = (intervalMass α β : ℂ) • w s (u s) :=
      (w s).map_smul (intervalMass α β) (u s)
    have h13 : (I • w' s) (u s) = I • w' s (u s) := rfl
    rw [h12, h13]
    linear_combination (norm := module)
      I_mul_I • (w' s (u s) + w s (g s) - (intervalMass α β : ℂ) • w s (u s))

end FloerAnalysis
