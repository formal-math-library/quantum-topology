/-
A small circle on the torus.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Skein.SimpleSkein

/-!
# A small circle on the torus

## Main statement

* `ComparisonTheorems.SkeinHermitianForm.isSmoothLoop_smallCircle`: a circle about a point of the torus,
  round in the angles, is a smooth loop.
-/

open scoped Manifold ContDiff
open Set

namespace ComparisonTheorems.SkeinHermitianForm

/-- The parametrisation of the circle by the angle is injective for angles of size at most one. -/
theorem injOn_circleExp : InjOn Circle.exp (Icc (-1) 1) := fun a ha b hb h => by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have h1 : |(m : ℝ)| < 1 := by
    have h2 : |(m : ℝ) * (2 * Real.pi)| ≤ 2 := by
      rw [show (m : ℝ) * (2 * Real.pi) = a - b by linarith]
      exact abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h2
    nlinarith [Real.pi_gt_three, abs_nonneg (m : ℝ)]
  have h3 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  simpa [h3] using hm

/-- The small circle `t ↦ (exp (i cos t), exp (i sin t))` on the torus is a loop. -/
theorem isSmoothLoop_smallCircle : Surface.IsSmoothLoop ((𝓡 1).prod (𝓡 1))
    (range fun t : ℝ => (Circle.exp (Real.cos t), Circle.exp (Real.sin t))) := by
  have hl : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ Circle.exp := Manifold.isLocalDiffeomorph_circleExp
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.cos := Real.contDiff_cos.contMDiff
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Real.sin := Real.contDiff_sin.contMDiff
  have hf : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞
      fun t : ℝ => (Circle.exp (Real.cos t), Circle.exp (Real.sin t)) :=
    (hl.contMDiff.comp hc).prodMk (hl.contMDiff.comp hs)
  refine Surface.isSmoothLoop_range_of_periodic hf (fun t => by simp) (fun t h => ?_)
    (fun u t h => ?_)
  · have key : ∀ {u : ℝ → ℝ} {u' : ℝ}, HasDerivAt u u' t →
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t => Circle.exp (u t)) t = 0 → u' = 0 := fun {u u'} hu h0 => by
      have e := mfderiv_comp (I' := 𝓘(ℝ, ℝ)) t (hl.contMDiff.mdifferentiableAt (by simp))
        hu.differentiableAt.mdifferentiableAt
      have hi := ((hl (u t)).mfderivToContinuousLinearEquiv (by simp)).injective
      have h1 := hi ((congrArg (fun l => l (1 : ℝ)) (e.symm.trans h0)).trans (map_zero _).symm)
      rw [mfderiv_eq_fderiv] at h1
      exact hu.deriv.symm.trans h1
    have hf0 := (hf.mdifferentiableAt (by simp)).hasMFDerivAt (x := t)
    rw [h] at hf0
    have h1 := key (Real.hasDerivAt_cos t)
      (((hasMFDerivAt_fst _).comp t hf0).mfderiv.trans (ContinuousLinearMap.comp_zero _))
    have h2 := key (Real.hasDerivAt_sin t)
      (((hasMFDerivAt_snd _).comp t hf0).mfderiv.trans (ContinuousLinearMap.comp_zero _))
    nlinarith [Real.sin_sq_add_cos_sq t]
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 := injOn_circleExp (Real.cos_mem_Icc _) (Real.cos_mem_Icc _) h1
    have h4 := injOn_circleExp (Real.sin_mem_Icc _) (Real.sin_mem_Icc _) h2
    have h5 : Real.cos (u - t) = 1 := by
      rw [Real.cos_sub, h3, h4]
      nlinarith [Real.sin_sq_add_cos_sq t]
    obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 h5
    exact ⟨k, hk.symm⟩

end ComparisonTheorems.SkeinHermitianForm
