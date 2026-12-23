/-
Smooth functions with positive derivative as open embeddings of the line.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Increasing functions as open embeddings

## Main result

* `exists_openPartialHomeomorph_of_deriv_pos`: the partial homeomorphism.
-/

open scoped ContDiff
open Set

/-- **A smooth function with positive derivative** is an open embedding of the line, with smooth
inverse. -/
theorem exists_openPartialHomeomorph_of_deriv_pos {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hd : ∀ s, 0 < deriv τ s) : ∃ e : OpenPartialHomeomorph ℝ ℝ, e.source = univ ∧ ⇑e = τ ∧
      e.target = range τ ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have h1 : Topology.IsOpenEmbedding τ := .of_continuous_injective_isOpenMap hτ.continuous
    (strictMono_of_deriv_pos hd).injective (isOpenMap_of_hasStrictDerivAt
      (fun s => hτ.contDiffAt.hasStrictDerivAt (by simp)) fun s => (hd s).ne')
  refine ⟨h1.toOpenPartialHomeomorph τ, rfl, rfl, image_univ, fun s hs =>
    ((h1.toOpenPartialHomeomorph τ).contDiffAt_symm_deriv (hd _).ne' hs
      (hτ.differentiable (by simp) _).hasDerivAt hτ.contDiffAt).contDiffWithinAt⟩
