/-
The Gauss linking integrals of the circles of a Hopf link of linking number one and of their
parallels.
-/
import Canon.Lemmas.GordonLitherland.CrosscapLinking
import Canon.Lemmas.Knot.LinkingHomology
import Canon.Lemmas.Manifold.Orientation.EuclideanDet

/-!
# A positive Hopf pair of circles

The circle `t ↦ (cos t, sin t, 0)` and the circle `t ↦ (1 + cos t, 0, -sin t)` have Gauss linking
integral `4π`.  Two curves in the plane `y = 0`, and two curves on different sides of a plane
`x = a`, have integral `0`.  An orientation-preserving embedding of `ℝ³` keeps the integral of
curves in the ball of radius `5`.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Knot

/-- The plane unit circle and the unit circle around `(1, 0, 0)` in the plane `y = 0`, run from
`(2, 0, 0)` towards negative heights, have Gauss linking integral `4π`. -/
theorem linkingIntegral_positiveHopfPair :
    linkingIntegral
      (fun t => (WithLp.toLp 2 ![Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3)))
      (fun t => (WithLp.toLp 2 ![1 + Real.cos t, 0, -Real.sin t] : EuclideanSpace ℝ (Fin 3))) =
      4 * Real.pi := by
  have h0 : (fun t => (WithLp.toLp 2 ![Real.cos t, Real.sin t, 0] : EuclideanSpace ℝ (Fin 3))) =
      hopfCurve 0 := by
    funext t
    simp [hopfCurve]
  have h1 :
      (fun t => (WithLp.toLp 2 ![1 + Real.cos t, 0, -Real.sin t] : EuclideanSpace ℝ (Fin 3))) =
        fun t => hopfCurve 1 (-t) := by
    funext t
    simp [hopfCurve]
  rw [h0, h1, linkingIntegral_comp_neg_right _ (periodic_hopfCurve 1),
    linkingIntegral_hopfCurve (by decide), neg_neg]

/-- Two curves in the plane `y = 0` have Gauss linking integral zero. -/
theorem linkingIntegral_eq_zero_of_apply_one_eq_zero {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ∀ s, c₁ s 1 = 0) (h₂ : ∀ t, c₂ t 1 = 0) : linkingIntegral c₁ c₂ = 0 := by
  have hd : ∀ c : ℝ → EuclideanSpace ℝ (Fin 3), (∀ s, c s 1 = 0) →
      ∀ s, (deriv (fun s => coords3 (c s)) s).2.1 = 0 := by
    intro c hc s
    by_cases hdif : DifferentiableAt ℝ (fun s => coords3 (c s)) s
    · have h := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s
          hdif.hasDerivAt).deriv
      have e : ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) :
          ℝ × ℝ × ℝ → ℝ) ∘ (fun x => coords3 (c x)) = fun _ => (0 : ℝ) := by
        funext x
        simp [coords3_apply, hc x]
      rw [e, deriv_const] at h
      exact h.symm
    · simp [deriv_zero_of_not_differentiableAt hdif]
  have h : ∀ s t, GaussLinking.gaussIntegrand (deriv (fun s => coords3 (c₁ s)) s)
      (deriv (fun t => coords3 (c₂ t)) t) (coords3 (c₁ s) - coords3 (c₂ t)) = 0 := by
    intro s t
    simp only [GaussLinking.gaussIntegrand, GaussLinking.det3, hd c₁ h₁ s, hd c₂ h₂ t]
    simp [coords3_apply, h₁ s, h₂ t]
  simp [linkingIntegral, GaussLinking.gaussLinking, h]

/-- Two closed curves on different sides of a plane `x = a` have Gauss linking integral zero. -/
theorem linkingIntegral_eq_zero_of_apply_zero_lt {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂) (hp₁ : Function.Periodic c₁ (2 * Real.pi))
    (hp₂ : Function.Periodic c₂ (2 * Real.pi)) {a : ℝ} (hlt₁ : ∀ s, c₁ s 0 < a)
    (hlt₂ : ∀ t, a < c₂ t 0) : linkingIntegral c₁ c₂ = 0 := by
  have hs : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have key := linkingIntegral_eq_of_contDiff_family
    (g₁ := fun _ s => c₁ s)
    (g₂ := fun u t => (1 - Real.smoothTransition u) • c₂ t + Real.smoothTransition u • c₂ 0)
    (h₁.comp contDiff_snd)
    (((contDiff_const.sub hs).smul (h₂.comp contDiff_snd)).add (hs.smul contDiff_const))
    (fun _ => hp₁) (fun u t => by simp only [hp₂ t])
    (fun u s t h => by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
      nlinarith [hlt₁ s, hlt₂ t, hlt₂ 0, Real.smoothTransition.nonneg u,
        Real.smoothTransition.le_one u]) 0 1
  simpa [linkingIntegral_const_right] using key

/-- An orientation-preserving embedding of `ℝ³` into itself keeps the Gauss linking integral of
closed curves in the ball of radius `5` about the origin. -/
theorem linkingIntegral_comp_of_preserves {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ) (hinj : Function.Injective φ)
    (hor : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) φ)
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)} (h₁ : ContDiff ℝ 2 c₁) (h₂ : ContDiff ℝ 2 c₂)
    (hp₁ : Function.Periodic c₁ (2 * Real.pi)) (hp₂ : Function.Periodic c₂ (2 * Real.pi))
    (hne : ∀ s t, c₁ s ≠ c₂ t) (hb₁ : ∀ s, c₁ s ∈ ball 0 5) (hb₂ : ∀ t, c₂ t ∈ ball 0 5) :
    linkingIntegral (fun s => φ (c₁ s)) (fun t => φ (c₂ t)) = linkingIntegral c₁ c₂ := by
  have hd : 0 < (fderiv ℝ φ 0).det :=
    Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos.1 (hor 0)
  rw [GordonLitherland.linkingIntegral_comp_of_injOn_ball (contMDiff_iff_contDiff.1 hφ.contMDiff)
    hinj.injOn hd.ne' h₁ h₂ hp₁ hp₂ hne hb₁ hb₂, Real.sign_of_pos hd, one_mul]

end Knot

end
