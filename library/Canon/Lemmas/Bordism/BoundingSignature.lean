/-
Existence of the signatures of bounding 4-manifolds.
-/
import Canon.Lemmas.Bordism.BoundingFundamentalCycle
import Canon.Lemmas.Bordism.BoundingRestrict
import Canon.Lemmas.Manifold.SignatureExistsUnique

/-!
# A bounding 4-manifold has a signature

## Main results

* `BordismB.Bounding.exists_isSignature_restrictOpens`: so has each of its open and closed parts.
-/

open scoped Manifold ContDiff
open Module TopologicalSpace

namespace BordismB.Bounding

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o : Manifold.Orientation I P}

/-- An open and closed part of a bounding 4-manifold has a signature. -/
theorem exists_isSignature_restrictOpens (W : Bounding I P o) (hE : finrank ℝ E = 3)
    (U : Opens W.carrier) (hU : IsClosed (U : Set W.carrier)) :
    ∃ s, Manifold.IsSignature 1 (W.orientation.restrictOpens U) s := by
  obtain ⟨w, hw⟩ := (W.restrict U hU).exists_isFundamentalCycle
  have h : finrank ℝ E + 1 = 2 * 1 + 2 * 1 := by omega
  revert w
  rw [h]
  intro w hw
  obtain ⟨Q, hQ⟩ := Manifold.IntersectionForm.exists_quadraticForm_of_boundary_mem (m := 2 * 1)
      hw.2.1
  exact ⟨_, Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.2 ⟨w, Q, hw, hQ, rfl⟩⟩

end BordismB.Bounding
