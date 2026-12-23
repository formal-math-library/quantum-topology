/-
The graphic of a fold over a surface.
-/
import Canon.Lemmas.ComplementaryLemmas.GenericMap.FoldForm

/-!
# The graphic of a fold over a surface

The map `(εx₀² + g(x₁, x₂), x₁, x₂)` of space has the surface `y₀ = g(y₁, y₂)` as its graphic, and
its fold points have the index `ε`. These are the folds `GenericMap.foldOver ε g` of the models of
normal coordinate neighbourhoods.
-/

open GenericMap
open scoped Manifold

namespace ComplementaryLemmas.FoldOver

variable {ε : ℤˣ} {g : ℝ → ℝ → ℝ}

/-- The graphic of the fold is its surface. -/
theorem graphic_fold (hg : Differentiable ℝ fun u : ℝ × ℝ => g u.1 u.2) :
    Manifold.graphic 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ)
      (FoldForm.foldF ((ε : ℤ) : ℝ) fun u => g u.1 u.2) = {z | z 0 = g (z 1) (z 2)} :=
  FoldForm.graphic_foldF (fun h => by simp at h) hg

/-- All fold points have the index of the fold. -/
theorem foldGraphic_fold (hg : Differentiable ℝ fun u : ℝ × ℝ => g u.1 u.2) (ε' : ℤˣ) :
    foldGraphic (FoldForm.foldF ((ε : ℤ) : ℝ) fun u => g u.1 u.2) ε' =
      {z | ε' = ε ∧ z 0 = g (z 1) (z 2)} := by
  have h : 0 < ((ε' : ℤ) : ℝ) * ((ε : ℤ) : ℝ) ↔ ε' = ε := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      rcases Int.units_eq_one_or ε' with rfl | rfl <;> norm_num
  refine (FoldForm.foldGraphic_foldF (fun h => by simp at h) hg ε').trans ?_
  simp only [h, and_comm]

end ComplementaryLemmas.FoldOver
