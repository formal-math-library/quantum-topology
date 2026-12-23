/-
Transverse circles, read on the line.
-/
import Canon.Lemmas.FloerAnalysis.ISO.GraphSystems
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Transverse circles, read on the line

Two families of smoothly embedded circles on a Riemann surface that cross transversally still do
so when the circles are read as periodic curves on the line.
-/

open Function HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.Isotopy

/-- Circles that cross transversally give transverse periodic curves. -/
theorem isTransverse_comp_exp {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {n m : ℕ} {a : Fin m → Circle → S} {b : Fin n → Circle → S}
    (ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (a i))
    (hb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b i))
    (h : ∀ i j s t, a i s = b j t →
      ((starRingEnd ℂ) (velocity (a i) s) * velocity (b j) t).im ≠ 0) :
    IsTransverse (fun i => a i ∘ Circle.exp) fun i => b i ∘ Circle.exp := by
  intro i j σ θ hst
  show signedArea (curveVelocity (fun u : ℝ => a i (Circle.exp u)) σ)
    (curveVelocity (fun u : ℝ => b j (Circle.exp u)) θ) ≠ 0
  rw [RegionIndex.curveVelocity_comp_exp (((ha i).comp_circleExp (by simp)).1.of_le (by simp)),
    RegionIndex.curveVelocity_comp_exp (((hb j).comp_circleExp (by simp)).1.of_le (by simp))]
  have := h i j _ _ hst
  simp only [signedArea, Complex.mul_im, Complex.conj_re, Complex.conj_im] at this ⊢
  intro h0
  exact this (by linarith)

end FloerAnalysis.Isotopy
