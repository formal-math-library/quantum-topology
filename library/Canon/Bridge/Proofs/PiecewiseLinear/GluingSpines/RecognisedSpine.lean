/-
The dual spine of a recognised gluing realises the recognised spine.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.Realised
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineRealisation

/-!
# Recognised spines

When an injective piecewise affine map carries the dual spine of a gluing, in the second
subdivision, onto a spine, every complex PL homeomorphic to that spine is a realised dual spine
of the gluing.

## Main results

* `TetrahedralGluing.exists_realisation_of_recognised`: the realisation.
-/

noncomputable section

open Set Geometry Canon
open Geometry.SimplicialComplex (PLEquiv)

namespace TetrahedralGluing

variable {σ : Type} {A : TetrahedralGluing σ}
  [Fintype (secondSubdivision A).Vertices] [DecidableEq (secondSubdivision A).Vertices]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {φ : ((secondSubdivision A).Vertices → ℝ) → E} {Q : SimplicialComplex ℝ E}
  {P : SimplicialComplex ℝ F}

/-- A complex PL homeomorphic to the image of the dual spine is a realised dual spine. -/
theorem exists_realisation_of_recognised
    (hφ : IsPiecewiseAffineOn φ A.dualSpineComplex.space)
    (hinj : InjOn φ A.dualSpineComplex.space) (himg : φ '' A.dualSpineComplex.space = Q.space)
    (e : PLEquiv P Q) : ∃ R, A.IsSpineRealisation R P := by
  have h := A.isSpineRealisation_secondWeights
  have hmem : ∀ x ∈ A.spineSet, A.secondWeights x ∈ A.dualSpineComplex.space := fun x hx ↦
    (A.secondWeights_mem_dualSpineComplex_iff x).2 hx
  have hR : A.IsSpineRealisation (φ ∘ A.secondWeights) Q := by
    refine ⟨fun x hx y hy he ↦ h.injOn hx hy (hinj (hmem x hx) (hmem y hy) he), fun t ↦ ?_, ?_⟩
    · refine hφ.comp (h.isPiecewiseAffineOn t) fun x hx ↦ hmem _ ?_
      rw [A.spineSet_eq_iUnion]
      exact mem_iUnion.2 ⟨t, mem_image_of_mem _ hx⟩
    · rw [image_comp, h.image_eq, himg]
  exact hR.exists_of_plEquiv e

end TetrahedralGluing

end
