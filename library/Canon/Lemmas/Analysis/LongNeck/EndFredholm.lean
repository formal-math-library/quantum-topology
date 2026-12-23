import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# The Fredholm property from a formal adjoint

A semi-Fredholm operator into a Hilbert space, for instance one on a manifold with a cylindrical
end, is Fredholm when the orthogonal complement of its range is the image of the finite kernel of
a second operator, its formal adjoint; the index is the difference of the dimensions of the two
kernels.

## Main results

* `LongNeck.isFredholm_of_orthogonal_range`: the Fredholm property and the index.
-/

open ContinuousLinearMap (IsFredholm)
open Module

noncomputable section

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


section Fredholm

variable {G H₂ F₂ : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- **Fredholm property and index**: a semi-Fredholm operator into a Hilbert space whose range has
as orthogonal complement the image of the finite kernel of a second operator, its formal
adjoint. -/
theorem isFredholm_of_orthogonal_range [CompleteSpace E] (D : E →L[ℝ] G) (D₂ : H₂ →L[ℝ] F₂)
    (j : H₂ →L[ℝ] G) (hj : Function.Injective j) (hker : FiniteDimensional ℝ D.ker)
    (hclosed : IsClosed (D.range : Set G)) (hker₂ : FiniteDimensional ℝ D₂.ker)
    (horth : (D.range : Submodule ℝ G)ᗮ = D₂.ker.map (j : H₂ →ₗ[ℝ] G)) :
    IsFredholm D ∧
      D.toLinearMap.index = (finrank ℝ D.ker : ℤ) - finrank ℝ D₂.ker := by
  have : CompleteSpace D.range := hclosed.completeSpace_coe
  let q : (G ⧸ (D.range : Submodule ℝ G)) ≃ₗ[ℝ] D₂.ker :=
    ((Submodule.quotientEquivOfIsCompl _ _ (Submodule.isCompl_orthogonal _)).trans
      (LinearEquiv.ofEq _ _ horth)).trans
      (D₂.ker.equivMapOfInjective (j : H₂ →ₗ[ℝ] G) hj).symm
  have hq : FiniteDimensional ℝ (G ⧸ (D.range : Submodule ℝ G)) := q.symm.finiteDimensional
  refine ⟨FloerAnalysis.isFredholm_of_semiFredholm hker hclosed hq, ?_⟩
  rw [LinearMap.index_eq_finrank_sub, q.finrank_eq]

end Fredholm


end LongNeck
