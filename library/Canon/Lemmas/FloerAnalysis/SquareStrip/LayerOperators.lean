/-
Operators on functions on a wide strip with a coefficient of the derivative in the time.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlaneDense
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlanePaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SlowTerms

/-!
# Coefficients of the derivative in the time

The Green operator on a wide strip solves the equation `d/dt a - i d/ds a + m a = f`.  We multiply
the derivative in the time of its values by a bounded function.

## Main definition

* `FloerAnalysis.layerOperator`

## Main result

* `FloerAnalysis.dense_layerOperator`: its values for smooth functions on the strip.
-/

open Complex MeasureTheory FurtherProofs.InstantonKnot
open scoped BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {α β ε : ℝ} {b : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}

/-- The derivative in the time of the solutions of the equation on the strip `[α, β] × ℝ`, with the
coefficient `b`. -/
def layerOperator (α β : ℝ)
    (b : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)) :
    SquarePaths (IntervalFunctions d α β) →L[ℝ] SquarePaths (IntervalFunctions d α β) :=
  fibreMul volume 2 (sliceTerm α β b) ∘L (.id ℝ _ - staticInverse (intervalInverse α β))

theorem layerOperator_apply (f : SquarePaths (IntervalFunctions d α β)) : layerOperator α β b f =
    fibreMul volume 2 (sliceTerm α β b) (f - staticInverse (intervalInverse α β) f) := rfl

/-- The derivative in the time is bounded by the values of the equation. -/
private theorem norm_sub_staticInverse_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {G : H →L[ℝ] H} (hG : G.toLinearMap.IsSymmetric)
    (f : SquarePaths H) : ‖f - staticInverse G f‖ ≤ ‖f‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg f)
  have h1 := norm_add_sq_real (f - staticInverse G f) (staticInverse G f)
  rw [sub_add_cancel, inner_sub_staticInverse hG] at h1
  linarith [sq_nonneg ‖staticInverse G f‖]

/-- The bound of the operators. -/
theorem norm_layerOperator_le (hαβ : α < β) (hε : 0 ≤ ε) (hb : ∀ p, ‖b p‖ ≤ ε)
    (f : SquarePaths (IntervalFunctions d α β)) : ‖layerOperator α β b f‖ ≤ ε * ‖f‖ := by
  have h1 (t : ℝ) : ‖sliceTerm α β b t‖ ≤ ε := by
    rw [sliceTerm_apply]
    exact norm_fibreMul_restrict_le hε fun s _ => hb (s, t)
  rw [layerOperator_apply]
  exact (norm_fibreMul_le h1 _).trans (mul_le_mul_of_nonneg_left
    (norm_sub_staticInverse_le (isSymmetric_intervalInverse hαβ subset_rfl) f) hε)

/-- **Smooth functions on the strip** are solutions on a dense set. -/
theorem dense_layerOperator (hαβ : α < β) :
    Dense {f : SquarePaths (IntervalFunctions d α β) | ∃ a, IsStripTest α β a ∧
      IsPlanePath a (timeGreen (intervalInverse α β) f) ∧
      IsPlanePath (fun z => fderiv ℝ a z I +
        ((intervalMass α β : ℂ) • a z - I • fderiv ℝ a z 1)) f ∧
      ∀ b, IsPlanePath (fun z => b (z.re, z.im) (fderiv ℝ a z I)) (layerOperator α β b f)} := by
  refine (dense_isStripTest hαβ).mono ?_
  rintro x ⟨a, ha, hx⟩
  obtain ⟨u, u', y, hu, hu', hy, h, hG⟩ := ha.exists_path hαβ
  obtain rfl : x = u' + y := by
    refine Lp.ext ?_
    filter_upwards [hx, hu', hy, Lp.coeFn_add u' y] with t h1 h2 h3 h4
    rw [h4, Pi.add_apply]
    refine Lp.ext ?_
    filter_upwards [h1, h2, h3, Lp.coeFn_add (u' t) (y t)] with s h5 h6 h7 h8
    rw [h5, h8, Pi.add_apply, h6, h7]
  have hs := isSymmetric_intervalInverse (d := d) hαβ subset_rfl
  have h1 := h.timeGreen_eq hs hG
  have h2 := isTimeDeriv_timeGreen hs (u' + y)
  rw [h1] at h2
  refine ⟨a, ha, h1.symm ▸ hu, hx, fun b => ?_⟩
  rw [layerOperator_apply, ← HasDerivAt.unique h h2]
  filter_upwards [hu', coeFn_fibreMul (sliceTerm α β b) u'] with t h3 h4
  rw [h4, sliceTerm_apply]
  filter_upwards [h3, coeFn_fibreMul (timeSlice b t) (u' t)] with s h5 h6
  rw [h6, h5, timeSlice_apply]

end FloerAnalysis
