/-
The velocity of the image of a circle.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Transport

/-!
# The velocity of the image of a circle

A map that is differentiable at a point of a circle takes the velocity there to the velocity of
the image.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.MOV

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

/-- The velocity of the image of a curve under a map differentiable at its point is the image of
its velocity. -/
theorem velocity_comp_at {c : Circle → X}
    (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {φ : X → Y} {s : Circle}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c s)) :
    HeegaardFloer.velocity (φ ∘ c) s =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c s) (HeegaardFloer.velocity c s) := by
  have h0 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c (s * Circle.exp 0)) := by
    rwa [Circle.exp_zero, mul_one]
  rw [velocity_eq_mfderiv (MDifferentiableAt.comp (f := fun θ => c (s * Circle.exp θ)) (g := φ) 0 h0
      (mdifferentiableAt_angle hc s 0)),
    velocity_eq_mfderiv (mdifferentiableAt_angle hc s 0)]
  have h := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (f := fun θ => c (s * Circle.exp θ)) (g := φ) 0 h0
    (mdifferentiableAt_angle hc s 0)
  rw [Circle.exp_zero, mul_one] at h
  exact congrArg (fun L => L (1 : ℝ)) h

end FloerAnalysis.MOV

end
