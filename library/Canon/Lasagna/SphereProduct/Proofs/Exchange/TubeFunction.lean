/-
Functions of the coordinates of a tube, on its image in space.
-/
import Canon.Lemmas.Knot.TubeCoordinates

/-!
# Functions on the image of a tube

A function of a parameter and of the coordinates of a tube of a link of space, periodic in the
circle coordinate, is a function of the parameter and of the points of the image.  It is smooth
where the function is, and its differential is the given one in the coordinates.

## Main definitions

* `Knot.Tube.onImage T j f`: the function on the image.

## Main results

* `Knot.Tube.fderiv_onImage`, `Knot.Tube.contDiffAt_onImage`: differential and smoothness.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {Q E : Type*}

/-- The differential of a tube of a link of space is bijective. -/
theorem bijective_fderiv (T : Tube L) (j : Fin n) (p : ℝ × ℂ) :
    Function.Bijective (fderiv ℝ (T j) p) := by
  have h := T.mfderiv_self_bijective j p
  rwa [mfderiv_eq_fderiv] at h

/-- A function periodic in the circle coordinate has one value at coordinates of one point. -/
theorem apply_eq_of_apply_eq {A : Type*} (T : Tube L) {j : Fin n} {f : ℝ × ℂ → A}
    (hf : ∀ θ z, f (θ + 2 * Real.pi, z) = f (θ, z)) {p p' : ℝ × ℂ} (h : T j p = T j p') :
    f p = f p' := by
  obtain ⟨-, hw, k, hk⟩ := T.injective (show T j (p.1, p.2) = T j (p'.1, p'.2) from h)
  have := Function.Periodic.int_mul (f := fun t => f (t, p'.2)) (fun t => hf t _) k p'.1
  rw [← hk, add_sub_cancel] at this
  exact (congrArg (fun w => f (p.1, w)) hw).trans this

/-- The function of a parameter and of the points of space with the value `f (q, θ, z)` at
`T j (θ, z)`, and zero outside the image. -/
def onImage [Zero E] (T : Tube L) (j : Fin n) (f : Q × ℝ × ℂ → E)
    (y : Q × EuclideanSpace ℝ (Fin 3)) : E :=
  open Classical in if h : ∃ p, T j p = y.2 then f (y.1, h.choose) else 0

variable {T : Tube L} {j : Fin n} {f : Q × ℝ × ℂ → E}

/-- The value at a point of the image. -/
theorem onImage_apply [Zero E] (hf : ∀ q θ z, f (q, θ + 2 * Real.pi, z) = f (q, θ, z)) (q : Q)
    (p : ℝ × ℂ) : T.onImage j f (q, T j p) = f (q, p) := by
  have h : ∃ p', T j p' = T j p := ⟨p, rfl⟩
  rw [onImage, dif_pos h]
  exact T.apply_eq_of_apply_eq (f := fun p => f (q, p)) (hf q) h.choose_spec

variable [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ Q] [NormedSpace ℝ E] in
/-- Near a point of the image the function is the given one after an inverse of the tube. -/
theorem exists_onImage_eventuallyEq (hf : ∀ q θ z, f (q, θ + 2 * Real.pi, z) = f (q, θ, z))
    (q : Q) (p : ℝ × ℂ) : ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ × ℂ, g (T j p) = p ∧
      ContDiffAt ℝ ∞ g (T j p) ∧ T.onImage j f =ᶠ[𝓝 (q, T j p)] fun y => f (y.1, g y.2) := by
  obtain ⟨g, hgp, hg, hgr⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
    ((T.contMDiff_self j) p) (T.mfderiv_self_bijective j p)
  refine ⟨g, hgp, contMDiffAt_iff_contDiffAt.1 hg, ?_⟩
  filter_upwards [(continuous_snd.tendsto (q, T j p)).eventually hgr] with y hy
  rw [← onImage_apply hf y.1 (g y.2), hy]

/-- The function is smooth at the points at which the given one is. -/
theorem contDiffAt_onImage (hf : ∀ q θ z, f (q, θ + 2 * Real.pi, z) = f (q, θ, z)) {q : Q}
    {p : ℝ × ℂ} (h : ContDiffAt ℝ ∞ f (q, p)) : ContDiffAt ℝ ∞ (T.onImage j f) (q, T j p) := by
  obtain ⟨g, hgp, hg, hev⟩ := exists_onImage_eventuallyEq (T := T) (j := j) hf q p
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  refine ContDiffAt.comp (q, T j p) (g := f) ?_
    (contDiffAt_fst.prodMk (hg.comp (q, T j p) contDiffAt_snd))
  exact (congrArg (fun p => (q, p)) hgp) ▸ h

/-- **The differential in the coordinates of the tube.** -/
theorem fderiv_onImage (hf : ∀ q θ z, f (q, θ + 2 * Real.pi, z) = f (q, θ, z)) {q : Q}
    {p : ℝ × ℂ} (h : ContDiffAt ℝ ∞ f (q, p)) (u : Q) (v : ℝ × ℂ) :
    fderiv ℝ (T.onImage j f) (q, T j p) (u, fderiv ℝ (T j) p v) = fderiv ℝ f (q, p) (u, v) := by
  have h1 := ((contDiffAt_onImage (T := T) (j := j) hf h).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Q × ℝ × ℂ => (y.1, T j y.2))
      ((ContinuousLinearMap.fst ℝ Q (ℝ × ℂ)).prod
        ((fderiv ℝ (T j) p).comp (ContinuousLinearMap.snd ℝ Q (ℝ × ℂ)))) (q, p) :=
    hasFDerivAt_fst.prodMk ((((T.contDiff_apply j).differentiable (by simp) p).hasFDerivAt).comp
      (q, p) hasFDerivAt_snd)
  have h3 := h1.comp (q, p) h2
  have he : (T.onImage j f ∘ fun y : Q × ℝ × ℂ => (y.1, T j y.2)) = f :=
    funext fun y => onImage_apply hf y.1 y.2
  rw [he] at h3
  rw [h3.fderiv]
  rfl

end Knot.Tube

end
