/-
Norms in mean square of functions on the plane and sums of parts.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlaneFunctions

/-!
# Sums of functions on the plane

## Main results

* `FloerAnalysis.planeMean_le_sum`: the norm in mean square of a sum.
* `FloerAnalysis.planeMean_cutComponents_le_sum`: the norm in terms of parts of the components.
-/

open MeasureTheory

noncomputable section

namespace FloerAnalysis

/-- A function is bounded in mean square by the parts that bound it at each point. -/
theorem planeMean_le_sum {ι E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℂ → E} {g : ι → ℂ → F} (s : Finset ι) (hg : ∀ j ∈ s, MemLp (g j) 2)
    (h : ∀ z, ‖f z‖ ≤ ∑ j ∈ s, ‖g j z‖) : planeMean f ≤ ∑ j ∈ s, planeMean (g j) := by
  classical
  have h1 (t : Finset ι) (ht : t ⊆ s) : MemLp (∑ j ∈ t, fun z => ‖g j z‖) 2 ∧
      planeMean (∑ j ∈ t, fun z => ‖g j z‖) ≤ ∑ j ∈ t, planeMean (g j) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨by simp, by simp [planeMean]⟩
    | insert j t hj ih =>
      obtain ⟨h1, h2⟩ := ih ((Finset.subset_insert j t).trans ht)
      have h3 := (hg j (ht (Finset.mem_insert_self j t))).norm
      rw [Finset.sum_insert hj, Finset.sum_insert hj]
      refine ⟨h3.add h1, (planeMean_add_le h3 h1).trans (add_le_add (le_of_eq ?_) h2)⟩
      simp [planeMean]
  obtain ⟨h2, h3⟩ := h1 s subset_rfl
  refine (planeMean_mono h2 fun z => (h z).trans ?_).trans h3
  rw [Finset.sum_apply]
  exact le_abs_self _

/-- A part of a function with values in `ℂ^d` is bounded by parts of its components. -/
theorem planeMean_cutComponents_le_sum {ι : Type*} {d : ℕ} {k : Fin d → ℂ → ℝ}
    {k' : ι → Fin d → ℂ → ℝ} {f : ℂ → EuclideanSpace ℂ (Fin d)} (s : Finset ι)
    (hf : ∀ j ∈ s, MemLp (cutComponents (k' j) f) 2)
    (h : ∀ i z, |k i z| ≤ ∑ j ∈ s, |k' j i z|) :
    planeMean (cutComponents k f) ≤ ∑ j ∈ s, planeMean (cutComponents (k' j) f) := by
  refine planeMean_le_sum s hf fun z => ?_
  let v (k : Fin d → ℂ → ℝ) : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i => ‖cutComponents k f z i‖
  have h1 (k : Fin d → ℂ → ℝ) : ‖cutComponents k f z‖ = ‖v k‖ := by
    simp [EuclideanSpace.norm_eq, v]
  simp only [h1]
  refine le_trans ?_ (norm_sum_le s fun j => v (k' j))
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  have h2 : (∑ j ∈ s, v (k' j)) i = (∑ j ∈ s, |k' j i z|) * ‖f z i‖ := by
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => norm_smul (k' j i z) (f z i)
  rw [h2, Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_norm]
  refine (norm_smul (k i z) (f z i)).trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (h i z).trans (le_abs_self _)

end FloerAnalysis
