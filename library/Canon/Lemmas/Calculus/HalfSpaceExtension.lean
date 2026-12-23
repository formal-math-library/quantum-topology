/-
Extension of smooth functions on a half-space.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Smooth functions on half-spaces

A smooth function on an open half-space need not extend to the whole space, but its restriction to
any smaller half-space does.

## Main results

* `ContDiffOn.exists_contDiff_of_lt`: the extension.
-/

open scoped ContDiff Topology

/-- A smooth function on a half-space agrees on any smaller one with a smooth function on the whole
space. -/
theorem ContDiffOn.exists_contDiff_of_lt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (l : E →L[ℝ] ℝ) {S T : ℝ} (hST : S < T) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f {x | S < l x}) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ ∀ x, T ≤ l x → g x = f x := by
  obtain ⟨S', hS, hT⟩ := exists_between hST
  have h0 : 0 < T - S' := sub_pos.2 hT
  refine ⟨fun x => Real.smoothTransition ((l x - S') / (T - S')) • f x,
    contDiff_iff_contDiffAt.2 fun x => ?_, fun x hx => ?_⟩
  · obtain hx | hx := lt_or_ge (l x) S'
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt l.continuous continuous_const).mem_nhds hx] with y hy
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (le_of_lt hy)) h0.le), zero_smul]
    · exact (Real.smoothTransition.contDiff.comp ((l.contDiff.sub contDiff_const).div_const
        _)).contDiffAt.smul (hf.contDiffAt ((isOpen_lt continuous_const l.continuous).mem_nhds
          (hS.trans_le hx)))
  · beta_reduce
    rw [Real.smoothTransition.one_of_one_le ((one_le_div h0).2 (sub_le_sub_right hx _)), one_smul]
