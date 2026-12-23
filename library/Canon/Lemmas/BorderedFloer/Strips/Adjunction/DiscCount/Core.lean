/-
The orders of the self-incidence over small discs of the strip.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalIndices
import Canon.Lemmas.FloerAnalysis.IND.Sections
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# The winding along a circle and the orders inside

* `BorderedFloer.Strips.Adjunction.hasWinding_sum_order_disc`: the winding along a circle is the sum
  of the orders inside.
-/

open Set Filter Metric HeegaardFloer HeegaardFloer.ModelDisk SymmetricProductSpace FloerAnalysis
  FloerAnalysis.IND
open scoped Topology Manifold ContDiff

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- The winding along a circle is the sum of the orders inside. -/
theorem hasWinding_sum_order_disc {G : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r) (Z : Finset ℂ)
    (m : ℂ → ℤ) (hZ : ∀ b ∈ Z, b ∈ ball a r)
    (hG : ∀ z ∈ closedBall a r, z ∉ Z → ContinuousWithinAt G (closedBall a r) z ∧ G z ≠ 0)
    (hm : ∀ b ∈ Z, HasOrder G b (m b)) :
    HasWinding (fun z => G (a + r * z)) (∑ b ∈ Z, m b) := by
  classical
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hback : ∀ b : ℂ, a + r * ((b - a) / r) = b := fun b => by
    rw [mul_div_cancel₀ _ hrc, add_sub_cancel]
  have hin : MapsTo (fun z : ℂ => a + r * z) (closedBall 0 1) (closedBall a r) := fun z hz => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)
  have h := hasWinding_sum_order (Z.image fun b => (b - a) / r) (fun c hc => ?_)
    (fun c => m (a + r * c)) (g := fun z => G (a + r * z)) (fun z hz hzZ => ?_) fun c hc => ?_
  · rw [Finset.sum_image fun b _ b' _ e => sub_left_inj.1 ((div_left_inj' hrc).1 e),
      Finset.sum_congr rfl fun b _ => congrArg m (hback b)] at h
    exact h
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, div_lt_one hr, ← dist_eq_norm]
    exact hZ b hb
  · obtain ⟨h1, h2⟩ := hG _ (hin hz) fun hmem => hzZ (Finset.mem_image.2
      ⟨_, hmem, by rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hrc]⟩)
    exact ⟨h1.comp (f := fun z : ℂ => a + r * z) (by fun_prop) hin, h2⟩
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hc
    simp only [hback b]
    have hlin : HasOrder (fun z : ℂ => a + (r : ℂ) * z - b) ((b - a) / r) 1 := by
      refine ((hasOrder_sub_pow _ 1).const_mul hrc).congr (Eventually.of_forall fun z => ?_)
      field_simp
      ring
    have hc : Continuous fun z : ℂ => a + r * z := by fun_prop
    have := (hm b hb).comp hlin ((hc.tendsto' _ _ (hback b)).mono_left nhdsWithin_le_nhds)
    rwa [mul_one] at this

end BorderedFloer.Strips.Adjunction
