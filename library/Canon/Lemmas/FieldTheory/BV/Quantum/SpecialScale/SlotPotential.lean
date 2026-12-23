/-
Potentials over balls in one place of an array.
-/
import Canon.Lemmas.FieldTheory.BV.Euclidean.Smooth
import Canon.Lemmas.FieldTheory.BV.Quantum.SpecialScale.Flat

/-!
# Potentials over balls in one place of an array

The potentials over balls in one place of a smooth array depend smoothly on the radius and the
points, and tend to zero with the radius.

## Main results

* `BVTheory.tendstoSmoothly_applyAt_ballPotential`: the limit.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Metric Filter FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

variable {n : ℕ} {B : FieldBundle n (Rn n)}

/-- **The potentials in one place of an array tend to zero with the radius.** -/
theorem tendstoSmoothly_applyAt_ballPotential (d : ℤ) {k : ℕ} (i : Fin k) {s : Kernel B k}
    (hs : IsSmoothKernel s) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    TendstoSmoothly (powModel n k)
      (fun j => applyAt d (ballPotential (r j) : FieldOp B) i s) 0 := by
  have := boundaryless_powModel n k
  have hs' := isSmoothKernel_iff_contDiff.1 hs
  let F : ℝ → (Fin k → Rn n) → (Fin k → Fin B.size) → ℝ :=
    fun r => applyAt d (ballPotential r : FieldOp B) i s
  have he : ∀ r x α, F r x α = (-1 : ℝ) ^ (d * ∑ j ∈ Finset.univ.filter (· < i), B.degree (α j)) *
      (r ^ 2 * ∫ p in Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Rn n) 1, (p.1 * ballBump n p.2) •
        s (Function.update x i (x i + (r * p.1) • p.2)) α) := fun r x α => by
    have hc := (hs.contMDiff_slotField i x α).continuous
    have h := congrFun (clm_ballPotential hc r (ContinuousLinearMap.proj (R := ℝ) (α i))) (x i)
    refine congrArg (_ * ·) (h.symm.trans ?_)
    simp [ballPotential, superpose, slotField]
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin B.size) → ℝ) ∞
      fun q : ℝ × (Fin k → Rn n) => F q.1 q.2 := by
    have h : ContDiff ℝ ∞ fun q : ℝ × (Fin k → Rn n) => F q.1 q.2 := contDiff_pi.2 fun α => by
      simp only [he]
      refine contDiff_const.mul ((contDiff_fst.pow 2).mul (contDiff_setIntegral isCompact_cylinder
        continuous_cylinderWeight (f := fun p : (ℝ × (Fin k → Rn n)) × ℝ × Rn n =>
          s (Function.update p.1.2 i (p.1.2 i + (p.1.1 * p.2.1) • p.2.2)) α) ?_))
      refine (contDiff_pi.1 hs' α).comp (contDiff_pi.2 fun j => ?_)
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self]
        fun_prop
      · simp only [Function.update_of_ne hj]
        fun_prop
    exact h.contMDiff.comp (contMDiff_fst.prodMk_space (contMDiff_pow_id.comp contMDiff_snd))
  have h0 : F 0 = 0 := funext₂ fun x α => by simp [he]
  have h := tendstoSmoothly_pi (u := fun j => F (r j)) (v := F 0)
    fun c => tendstoSmoothly_of_family hF hr c
  rwa [h0] at h

end BVTheory
