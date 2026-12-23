/-
Closed forms of positive degree on the closed ball are exact.
-/
import Canon.Lemmas.Manifold.DifferentialForm.CylinderHomotopy
import Canon.Manifold.Models.ClosedBall
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The Poincaré lemma on the closed ball

* `Manifold.ClosedBall.exists_extDeriv_eq`: closed forms of positive degree on the closed ball are
  exact.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.ClosedBall

variable {n : ℕ} [NeZero n]

/-- The contraction of the ball to its centre, constant before the time zero and after the time
one. -/
def contraction (p : ClosedBall n × ℝ) : ClosedBall n :=
  mk (Real.smoothTransition p.2 • p.1.val) (by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_one₀ (Real.smoothTransition.le_one _) (norm_nonneg _) p.1.norm_val_le)

theorem contMDiff_contraction :
    ContMDiff ((𝓡∂ n).prod 𝓘(ℝ)) (𝓡∂ n) ∞ (contraction (n := n)) :=
  contMDiff_mk ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd).smul
    (contMDiff_val.comp contMDiff_fst)) _

/-- **The Poincaré lemma on the closed ball.** -/
theorem exists_extDeriv_eq {q : ℕ}
    {η : (x : ClosedBall n) → TangentSpace (𝓡∂ n) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡∂ n) η) (hd : extDeriv (𝓡∂ n) η = 0) :
    ∃ ζ : (x : ClosedBall n) → TangentSpace (𝓡∂ n) x [⋀^Fin q]→L[ℝ] ℝ,
      IsSmoothForm (𝓡∂ n) ζ ∧ extDeriv (𝓡∂ n) ζ = η := by
  obtain ⟨ζ, hζ, h, -⟩ := exists_cylinderPrimitive (hη.pullback contMDiff_contraction)
    (by rw [extDeriv_pullback hη contMDiff_contraction, hd, pullback_zero])
  have hG := contMDiff_contraction (n := n) |>.mdifferentiable (by simp)
  have hs : ∀ t : ℝ, MDifferentiable (𝓡∂ n) ((𝓡∂ n).prod 𝓘(ℝ)) fun y : ClosedBall n => (y, t) :=
    fun t => (contMDiff_slice t).mdifferentiable (by simp)
  have h1 : contraction ∘ (fun y : ClosedBall n => (y, (1 : ℝ))) = id := by
    funext y
    refine ext ?_
    show Real.smoothTransition 1 • y.val = y.val
    rw [Real.smoothTransition.one, one_smul]
  have h0 : contraction ∘ (fun y : ClosedBall n => (y, (0 : ℝ))) = fun _ => mk 0 (by simp) := by
    funext y
    refine ext ?_
    show Real.smoothTransition 0 • y.val = 0
    rw [Real.smoothTransition.zero, zero_smul]
  refine ⟨ζ, hζ, h.trans ?_⟩
  rw [← pullback_comp hG (hs 1), ← pullback_comp hG (hs 0), h1, h0, pullback_id]
  refine sub_eq_self.2 (funext fun x => ?_)
  ext v
  rw [pullback_apply, mfderiv_const]
  exact (η _).toContinuousMultilinearMap.map_coord_zero (0 : Fin (q + 1)) rfl

end Manifold.ClosedBall
