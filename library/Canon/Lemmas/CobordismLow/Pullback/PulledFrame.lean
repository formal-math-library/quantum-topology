import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Frames pulled back along an isotopy

## Main definition

* `CobordismLow.pulledFrame`: a family of frames of a normed space, pulled back by a family of
  diffeomorphisms.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ψ θ : ℝ → E → E} {A : ℝ × E → F →L[ℝ] E}

/-- The differential of a member of a smooth family. -/
theorem fderiv_family {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {θ : ℝ × E → G}
    (hθ : ContDiff ℝ ∞ θ) (t : ℝ) (y : E) :
    fderiv ℝ (fun x ↦ θ (t, x)) y = (fderiv ℝ θ (t, y)).comp (.inr ℝ ℝ E) := by
  have h : HasFDerivAt (fun x ↦ θ (t, x)) _ y :=
    ((hθ.differentiable (by simp) (t, y)).hasFDerivAt).comp y
      ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
  rw [h.fderiv]
  rfl

/-- The frames `A` pulled back by the diffeomorphisms `ψ t`, whose inverses are `θ t`. -/
def pulledFrame (ψ θ : ℝ → E → E) (A : ℝ × E → F →L[ℝ] E) (p : ℝ × E) : F →L[ℝ] E :=
  (fderiv ℝ (θ p.1) (ψ p.1 p.2)).comp (A (p.1, ψ p.1 p.2))

/-- Pulled back frames are smooth in the time and the point together. -/
theorem contDiff_pulledFrame (hψ : ContDiff ℝ ∞ fun p : ℝ × E ↦ ψ p.1 p.2)
    (hθ : ContDiff ℝ ∞ fun p : ℝ × E ↦ θ p.1 p.2) (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (pulledFrame ψ θ A) := by
  have h : ContDiff ℝ ∞ fun p : ℝ × E ↦ (p.1, ψ p.1 p.2) := contDiff_fst.prodMk hψ
  have e : pulledFrame ψ θ A = fun p : ℝ × E ↦
      ((fderiv ℝ (fun p : ℝ × E ↦ θ p.1 p.2) (p.1, ψ p.1 p.2)).comp (.inr ℝ ℝ E)).comp
        (A (p.1, ψ p.1 p.2)) := funext fun p ↦ by
    rw [← fderiv_family hθ]
    rfl
  rw [e]
  exact (((hθ.fderiv_right (m := ∞) (by simp)).comp h).clm_comp contDiff_const).clm_comp
    (hA.comp h)

section

variable (hψ : ∀ t, Differentiable ℝ (ψ t)) (hθ : ∀ t, Differentiable ℝ (θ t))

include hψ hθ

/-- The differentials of a diffeomorphism and its inverse are inverse to each other. -/
theorem fderiv_comp_fderiv (h₁ : ∀ t x, θ t (ψ t x) = x) (t : ℝ) (x : E) :
    (fderiv ℝ (θ t) (ψ t x)).comp (fderiv ℝ (ψ t) x) = .id ℝ E := by
  rw [← fderiv_comp x (hθ t _) (hψ t x), show θ t ∘ ψ t = id from funext (h₁ t), fderiv_id]

variable (h₁ : ∀ t x, θ t (ψ t x) = x) (h₂ : ∀ t x, ψ t (θ t x) = x)

include h₁ h₂

/-- Pulled back frames are injective. -/
theorem injective_pulledFrame {p : ℝ × E} (hA : Function.Injective (A (p.1, ψ p.1 p.2))) :
    Function.Injective (pulledFrame ψ θ A p) := by
  have h := fderiv_comp_fderiv hθ hψ h₂ p.1 (ψ p.1 p.2)
  rw [h₁] at h
  have hi : Function.Injective (fderiv ℝ (θ p.1) (ψ p.1 p.2)) :=
    Function.LeftInverse.injective fun v ↦ DFunLike.congr_fun h v
  exact hi.comp hA

/-- The pulled back frame has with the pull-back of a function the relation that the frame has
with the function. -/
theorem fderiv_comp_pulledFrame {g : E → ℝ} (hg : Differentiable ℝ g) (t : ℝ) (x : E) :
    (fderiv ℝ (fun x ↦ g (ψ t x)) x).comp (pulledFrame ψ θ A (t, x)) =
      (fderiv ℝ g (ψ t x)).comp (A (t, ψ t x)) := by
  have h := fderiv_comp_fderiv hθ hψ h₂ t (ψ t x)
  rw [h₁] at h
  rw [show (fun x ↦ g (ψ t x)) = g ∘ ψ t from rfl, fderiv_comp x (hg _) (hψ t x), pulledFrame,
    ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (fderiv ℝ (ψ t) x), h,
    ContinuousLinearMap.id_comp]

end

/-- Where the diffeomorphism is the identity the frames stay. -/
theorem pulledFrame_of_eventuallyEq {t : ℝ} {x : E} (hψ : ψ t x = x) (hθ : θ t =ᶠ[𝓝 x] id) :
    pulledFrame ψ θ A (t, x) = A (t, x) := by
  simp only [pulledFrame, hψ, hθ.fderiv_eq, fderiv_id, ContinuousLinearMap.id_comp]

end CobordismLow
