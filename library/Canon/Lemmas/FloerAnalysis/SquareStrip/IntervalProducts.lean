/-
The derivative on an interval, and products with functions.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalInverse
import Canon.Lemmas.FloerAnalysis.TR.Superposition
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# The derivative on an interval and products with functions

The inverse of the derivative on an interval with real boundary values is injective.  The operator
commutes with the multiplication by a function that is real at the ends, up to a bounded term.

## Main results

* `FloerAnalysis.injective_intervalInverse`: the inverse is injective.
* `FloerAnalysis.intervalInverse_fibreMul`: products with functions.
-/

open MeasureTheory Set Filter Complex
open scoped Topology RealInnerProductSpace BoundedContinuousFunction ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {α β : ℝ}

/-- **The inverse is injective.** -/
theorem injective_intervalInverse (h : α < β) :
    Function.Injective (intervalInverse α β : IntervalFunctions d α β →L[ℝ] _) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  have h0 : IntegrableOn f (Icc α β) := (Lp.memLp f).integrable one_le_two
  have h1 : ∀ᵐ s, s ∈ Ioo α β → f s = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (h0.mono_set Ioo_subset_Icc_self).locallyIntegrableOn fun g hg hgc hgs =>
        ext_inner_right ℝ fun v => ?_
    have hg0 {s : ℝ} (hs : s ∉ Ioo α β) : g s = 0 :=
      image_eq_zero_of_notMem_tsupport (mt (@hgs s) hs)
    have hg' := hg.continuous_deriv (by simp)
    have hgc' : Continuous g := hg.continuous
    have h2 : MemLp (fun s => (intervalMass α β : ℂ) • g s • v - I • deriv g s • v) 2
        (volume.restrict (Icc α β)) := by
      refine Continuous.memLp_of_hasCompactSupport (by fun_prop) ?_
      exact ((hgc.smul_right (f' := fun _ => v)).smul_left
        (f := fun _ => (intervalMass α β : ℂ))).sub
          ((hgc.deriv.smul_right (f' := fun _ => v)).smul_left (f := fun _ => I))
    have h3 := intervalInverse_eq (α := α) (β := β) h subset_rfl (u := fun s => g s • v)
      (u' := fun s => deriv g s • v) (f := h2.toLp _) (by fun_prop) (by fun_prop)
      (fun s _ => (hg.differentiable (by simp) s).hasDerivAt.smul_const v)
      (by rw [hg0 (by simp), zero_smul, map_zero]) (by rw [hg0 (by simp), zero_smul, map_zero])
      ((ae_restrict_iff' measurableSet_Icc).1 h2.coeFn_toLp)
    have h4 := isSymmetric_intervalInverse h subset_rfl f (h2.toLp _)
    change ⟪intervalInverse α β f, _⟫ = ⟪f, intervalInverse α β _⟫ at h4
    rw [hf, inner_zero_left, L2.inner_def] at h4
    have h5 : Integrable (fun s => g s • f s) (volume.restrict (Icc α β)) :=
      h0.continuousOn_smul hgc'.continuousOn isCompact_Icc
    rw [inner_zero_left, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc α β)
      fun s hs => by rw [hg0 (mt (@Ioo_subset_Icc_self _ _ α β s) hs), zero_smul],
      real_inner_comm, ← integral_inner h5, h4]
    refine integral_congr_ae ?_
    filter_upwards [h3, ae_restrict_mem measurableSet_Icc] with s h6 hs
    rw [h6, indicator_of_mem hs, real_inner_smul_right, real_inner_smul_right, real_inner_comm]
  refine Lp.ext ?_
  have h2 : ∀ᵐ s ∂volume.restrict (Icc α β), s ∈ Ioo α β := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ae_restrict_of_ae h1, h2, Lp.coeFn_zero (EuclideanSpace ℂ (Fin d)) 2
    (volume.restrict (Icc α β))] with s h1 h2 h3
  rw [h1 h2, h3, Pi.zero_apply]

/-- **Products with functions.** -/
theorem intervalInverse_fibreMul (h : α < β)
    {b b' c : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    (hb : ∀ s, HasDerivAt b (b' s) s) (hI : ∀ s v, b s (I • v) = I • b s v)
    (hα : ∀ v, conjVector d v = v → conjVector d (b α v) = b α v)
    (hβ : ∀ v, conjVector d v = v → conjVector d (b β v) = b β v)
    (hc : ∀ s v, c s v = -(I • b' s v)) (f : IntervalFunctions d α β) :
    intervalInverse α β (fibreMul _ 2 b f + fibreMul _ 2 c (intervalInverse α β f)) =
      fibreMul _ 2 b (intervalInverse α β f) := by
  have h0 := BoundedContinuousFunction.toLp_denseRange (EuclideanSpace ℂ (Fin d))
    (volume.restrict (Icc α β)) ℝ (p := 2) (by simp)
  refine h0.induction_on (p := fun f => intervalInverse α β (fibreMul _ 2 b f +
    fibreMul _ 2 c (intervalInverse α β f)) = fibreMul _ 2 b (intervalInverse α β f)) f
    (isClosed_eq (by fun_prop) (by fun_prop)) fun g => ?_
  have hg := BoundedContinuousFunction.coeFn_toLp (p := 2) (𝕜 := ℝ)
    (μ := volume.restrict (Icc α β)) g
  obtain ⟨u, hu, hua, hub, hu'⟩ := exists_intervalInverse_eq h subset_rfl g.continuous hg
  have hd (s : ℝ) : HasDerivAt (fun s => b s (u s))
      (b' s (u s) + b s (I • (g s - (intervalMass α β : ℂ) • u s))) s := (hb s).clm_apply (hu s)
  have huc := continuous_iff_continuousAt.2 fun s => (hu s).continuousAt
  have h1 := intervalInverse_eq (α := α) (β := β) h subset_rfl
    (u := fun s => b s (u s)) (f := fibreMul _ 2 b (BoundedContinuousFunction.toLp 2 _ ℝ g) +
      fibreMul _ 2 c (intervalInverse α β (BoundedContinuousFunction.toLp 2 _ ℝ g)))
    (by fun_prop) (by fun_prop) (fun s _ => hd s) (hα _ hua) (hβ _ hub) ?_
  · refine Lp.ext (h1.trans ?_)
    filter_upwards [coeFn_fibreMul b (intervalInverse α β
      (BoundedContinuousFunction.toLp 2 (volume.restrict (Icc α β)) ℝ g)), hu'] with s h2 h3
    rw [h2, h3]
    by_cases hs : s ∈ Icc α β
    · rw [indicator_of_mem hs, indicator_of_mem hs]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, map_zero]
  · refine (ae_restrict_iff' measurableSet_Icc).1 ?_
    filter_upwards [Lp.coeFn_add (fibreMul _ 2 b (BoundedContinuousFunction.toLp 2 _ ℝ g))
      (fibreMul _ 2 c (intervalInverse α β (BoundedContinuousFunction.toLp 2 _ ℝ g))),
      coeFn_fibreMul b (BoundedContinuousFunction.toLp 2 (volume.restrict (Icc α β)) ℝ g),
      coeFn_fibreMul c (intervalInverse α β
        (BoundedContinuousFunction.toLp 2 (volume.restrict (Icc α β)) ℝ g)), hu', hg,
      ae_restrict_mem measurableSet_Icc] with s h2 h3 h4 h5 h6 hs
    have h7 (v : EuclideanSpace ℂ (Fin d)) : b s ((intervalMass α β : ℂ) • v) =
        (intervalMass α β : ℂ) • b s v := by
      rw [Complex.coe_smul, Complex.coe_smul, map_smul]
    rw [h2, Pi.add_apply, h3, h4, h5, h6, indicator_of_mem hs, hc, hI, map_sub, h7, smul_add,
      smul_smul, I_mul_I]
    module

end FloerAnalysis
