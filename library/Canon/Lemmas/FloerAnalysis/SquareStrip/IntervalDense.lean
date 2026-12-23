/-
Smooth functions on an interval are dense in the square integrable ones.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.IntervalInverse
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Smooth functions on an interval are dense

## Main result

* `FloerAnalysis.dense_intervalTest`: functions with compact support inside the interval.
-/

open MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace FloerAnalysis

variable {d : ℕ} {α β : ℝ}

/-- Smooth functions with compact support inside the interval are dense. -/
theorem dense_intervalTest : Dense {v : IntervalFunctions d α β |
    ∃ w : ℝ → EuclideanSpace ℂ (Fin d), ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
      tsupport w ⊆ Ioo α β ∧ v =ᵐ[volume.restrict (Icc α β)] w} := by
  let D : Submodule ℝ (IntervalFunctions d α β) :=
    { carrier := {v | ∃ w : ℝ → EuclideanSpace ℂ (Fin d), ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧
        tsupport w ⊆ Ioo α β ∧ v =ᵐ[volume.restrict (Icc α β)] w}
      zero_mem' := ⟨0, contDiff_const, .zero, by simp, Lp.coeFn_zero _ _ _⟩
      add_mem' := by
        rintro v v' ⟨w, h1, h2, h3, h4⟩ ⟨w', h1', h2', h3', h4'⟩
        exact ⟨w + w', h1.add h1', h2.add h2', (tsupport_add w w').trans (union_subset h3 h3'),
          (Lp.coeFn_add v v').trans (h4.add h4')⟩
      smul_mem' := by
        rintro x v ⟨w, h1, h2, h3, h4⟩
        exact ⟨x • w, contDiff_const.smul h1, h2.smul_left (f := fun _ => x),
          (closure_mono (Function.support_const_smul_subset x w)).trans h3,
            (Lp.coeFn_smul x v).trans (h4.const_smul x)⟩ }
  refine Submodule.dense_iff_topologicalClosure_eq_top.2
    ((Submodule.topologicalClosure_eq_top_iff (K := D)).2
      ((Submodule.eq_bot_iff _).2 fun z hz => ?_))
  have h0 : IntegrableOn z (Icc α β) := (Lp.memLp z).integrable one_le_two
  have h1 : ∀ᵐ s, s ∈ Ioo α β → z s = 0 :=
    isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (h0.mono_set Ioo_subset_Icc_self).locallyIntegrableOn fun φ hφ hφc hφs => by
        refine ext_inner_left ℝ fun b => ?_
        have h2 : MemLp (fun s => φ s • b) 2 (volume.restrict (Icc α β)) :=
          ((hφ.continuous.smul continuous_const).memLp_of_hasCompactSupport hφc.smul_right)
        have h3 := hz (h2.toLp _) ⟨_, hφ.smul contDiff_const, hφc.smul_right,
          (closure_mono (Function.support_smul_subset_left φ fun _ => b)).trans hφs, h2.coeFn_toLp⟩
        obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hφc
        rw [L2.inner_def] at h3
        rw [inner_zero_right, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc α β)
          fun s hs => ?_, ← integral_inner ?_ b, ← h3]
        · refine integral_congr_ae ?_
          filter_upwards [h2.coeFn_toLp] with s h4
          rw [h4, real_inner_smul_left, real_inner_smul_right]
        · exact h0.bdd_smul C hφ.continuous.aestronglyMeasurable (.of_forall hC)
        · rw [image_eq_zero_of_notMem_tsupport fun h => hs (Ioo_subset_Icc_self (hφs h)), zero_smul]
  rw [← ae_restrict_iff' measurableSet_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Icc] at h1
  exact Lp.ext (Filter.EventuallyEq.trans h1 (Lp.coeFn_zero _ _ _).symm)

end FloerAnalysis
