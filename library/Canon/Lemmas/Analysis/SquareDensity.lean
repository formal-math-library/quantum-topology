/-
Dense spaces of square-integrable functions.
-/
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Density in the mean square

A space of square-integrable functions with values in a finite-dimensional space is dense if no
square-integrable field of linear forms is orthogonal to it.

## Main result

* `MeasureTheory.exists_integral_norm_sub_sq_le`
-/

open Module

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **Density in the mean square.** A space of square-integrable functions is dense if no field of
linear forms is orthogonal to it. -/
theorem exists_integral_norm_sub_sq_le {N : Submodule ℝ (α → E)} (hN : ∀ v ∈ N, MemLp v 2 μ)
    (h : ∀ w : α → E →L[ℝ] ℝ, MemLp w 2 μ → (∀ v ∈ N, ∫ x, w x (v x) ∂μ = 0) → w =ᵐ[μ] 0)
    {f : α → E} (hf : MemLp f 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v ∈ N, ∫ x, ‖v x - f x‖ ^ 2 ∂μ ≤ ε := by
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := toEuclidean
  let K : Submodule ℝ (Lp (EuclideanSpace ℝ (Fin (finrank ℝ E))) 2 μ) :=
    { carrier := {g | ∃ v ∈ N, g =ᵐ[μ] fun x => e (v x)}
      zero_mem' := ⟨0, N.zero_mem, (Lp.coeFn_zero _ _ _).trans (.of_forall fun x => by simp)⟩
      add_mem' := by
        rintro g g' ⟨v, hv, h1⟩ ⟨v', hv', h2⟩
        exact ⟨v + v', N.add_mem hv hv', (Lp.coeFn_add g g').trans ((h1.add h2).trans
          (.of_forall fun x => (map_add e _ _).symm))⟩
      smul_mem' := by
        rintro c g ⟨v, hv, h1⟩
        exact ⟨c • v, N.smul_mem c hv, (Lp.coeFn_smul c g).trans ((h1.const_smul c).trans
          (.of_forall fun x => (map_smul e _ _).symm))⟩ }
  have hK : Kᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun g hg => ?_
    have hc : Continuous fun v : EuclideanSpace ℝ (Fin (finrank ℝ E)) =>
      (innerSL ℝ v).comp e.toContinuousLinearMap := by fun_prop
    have h1 := h (fun x => (innerSL ℝ (g x)).comp e.toContinuousLinearMap) ?_ ?_
    · refine Lp.eq_zero_iff_ae_eq_zero.2 (h1.mono fun x hx => inner_self_eq_zero (𝕜 := ℝ).1 ?_)
      simpa using congrArg (fun l : E →L[ℝ] ℝ => l (e.symm (g x))) hx
    · refine (Lp.memLp g).of_le_mul (hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g))
        (c := ‖e.toContinuousLinearMap‖) (.of_forall fun x => ?_)
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_eq ?_
      rw [innerSL_apply_norm, mul_comm]
    · intro v hv
      have h2 := e.toContinuousLinearMap.comp_memLp' (hN v hv)
      have h3 := (Submodule.mem_orthogonal' K g).1 hg (h2.toLp _) ⟨v, hv, h2.coeFn_toLp⟩
      rw [L2.inner_def] at h3
      refine Eq.trans (integral_congr_ae ?_) h3
      filter_upwards [h2.coeFn_toLp] with x hx
      rw [hx]
      rfl
  have h1 := e.toContinuousLinearMap.comp_memLp' hf
  set C : ℝ := ‖e.symm.toContinuousLinearMap‖ + 1
  have hC : 0 < C := by positivity
  obtain ⟨g, ⟨v, hv, hg⟩, hgf⟩ := Metric.mem_closure_iff.1
    (show h1.toLp _ ∈ closure (K : Set _) by
      rw [← Submodule.topologicalClosure_coe, Submodule.topologicalClosure_eq_top_iff.2 hK]
      trivial) (√ε / C) (div_pos (Real.sqrt_pos.2 hε) hC)
  refine ⟨v, hv, ?_⟩
  rw [dist_eq_norm, lt_div_iff₀ hC] at hgf
  set u := h1.toLp _ - g
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((L2.integrable_inner (𝕜 := ℝ) u u).mul_const (C ^ 2)) ?_).trans
      ((le_of_eq ?_).trans ((Real.lt_sqrt (by positivity)).1 hgf).le)
  · filter_upwards [Lp.coeFn_sub (h1.toLp _) g, h1.coeFn_toLp, hg] with x hu hx hx'
    rw [real_inner_self_eq_norm_sq, hu, Pi.sub_apply, hx, hx', norm_sub_rev, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have h2 := e.symm.toContinuousLinearMap.le_opNorm (e (f x) - e (v x))
    rw [ContinuousLinearEquiv.coe_coe, map_sub, e.symm_apply_apply, e.symm_apply_apply] at h2
    refine h2.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    simp [C]
  · rw [integral_mul_const, mul_pow, ← real_inner_self_eq_norm_sq, L2.inner_def]

end MeasureTheory
