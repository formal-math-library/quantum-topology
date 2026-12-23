/-
Frames of the torus of a family of circles that are homotopic to the coordinate fields.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.TorusFraming

/-!
# Coordinate frames

The torus of a family of circles is a product of circles, so that its tangent bundle is trivialised
by the velocities.  Frames are called coordinate frames if they are homotopic to constant
combinations of these fields; the parametrisations of the circles are not fixed.

## Main definitions

* `FarFloer.Signs.IsCoordinateFrame`: frames of a torus that are homotopic to the coordinate fields.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis.Orientation
open scoped Manifold ContDiff

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The frames `f` along the torus `T` of a family of smooth circles are *coordinate frames*:
through frames they are joined to constant combinations of the velocities of the circles. -/
def IsCoordinateFrame (T : Set (SymmetricProductSpace S d))
    (f : SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)) : Prop :=
  ∃ c : Fin d → Circle → S, IsCurveFamily c ∧
    (∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ)) ∧
    torus (range ∘ c) = T ∧ ∃ M : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ,
      (∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => M p.1 (fun k => Circle.exp (p.2 k)) i j) ∧
      (∀ t σ, (M t σ).det ≠ 0) ∧ (∀ σ σ', M 0 σ = M 0 σ') ∧
      ∀ σ, f (SymmetricProductSpace.mk fun k => c k (σ k)) = torusFrame c σ (M 1 σ)

/-- Only the frames along the torus matter. -/
theorem IsCoordinateFrame.congr {T : Set (SymmetricProductSpace S d)}
    {f g : SymmetricProductSpace S d → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)} (hf : IsCoordinateFrame T f)
    (h : ∀ x ∈ T, g x = f x) : IsCoordinateFrame T g := by
  obtain ⟨c, hc, hcs, rfl, M, hM, hMd, hM0, hfM⟩ := hf
  exact ⟨c, hc, hcs, rfl, M, hM, hMd, hM0, fun σ =>
    (h _ ⟨_, fun k => mem_range_self (σ k), rfl⟩).trans (hfM σ)⟩

/-- The velocities of the circles, combined by matrices that are homotopic to a constant one, are
coordinate frames. -/
theorem isCoordinateFrame_torusFrame {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    {M : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) =>
      M p.1 (fun k => Circle.exp (p.2 k)) i j)
    (hMd : ∀ t σ, (M t σ).det ≠ 0) (hM0 : ∀ σ σ', M 0 σ = M 0 σ') :
    IsCoordinateFrame (torus (range ∘ c)) fun x =>
      torusFrame c (torusParam c x) (M 1 (torusParam c x)) :=
  ⟨c, hc, hcs, rfl, M, hM, hMd, hM0, fun σ => by simp only [torusParam_apply hc]⟩

end FarFloer.Signs
