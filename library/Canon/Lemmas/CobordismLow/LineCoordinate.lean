import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Sets with a real coordinate

A set which is the image of an open part of the line, with a continuous coordinate as inverse, has
no nonempty compact relatively open part.

## Main results

* `CobordismLow.eq_empty_of_isCompact_coordinate`
-/

open Set

namespace CobordismLow

/-- A set of the plane with a continuous coordinate which is the inverse of a curve over an open
part of the line has no nonempty compact relatively open part. -/
theorem eq_empty_of_isCompact_coordinate {E : Type*} [TopologicalSpace E]
    {M U : Set E} {S : Set ℝ} {P : ℝ → E} {R : E → ℝ} (hR : Continuous R) (hS : IsOpen S)
    (hP : ContinuousOn P S) (hM : ∀ x, x ∈ M ↔ ∃ r ∈ S, P r = x) (hRP : ∀ r ∈ S, R (P r) = r)
    (hU : IsOpen U) (hc : IsCompact (U ∩ M)) : U ∩ M = ∅ := by
  have e : R '' (U ∩ M) = S ∩ P ⁻¹' U := by
    ext r
    refine ⟨?_, fun ⟨hr, hu⟩ ↦ ⟨P r, ⟨hu, (hM _).2 ⟨r, hr, rfl⟩⟩, hRP r hr⟩⟩
    rintro ⟨x, ⟨hu, hx⟩, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (hM x).1 hx
    rw [hRP r hr]
    exact ⟨hr, hu⟩
  have hC : IsCompact (R '' (U ∩ M)) := hc.image hR
  rcases isClopen_iff.1 ⟨hC.isClosed, e ▸ hP.isOpen_inter_preimage hS hU⟩ with h | h
  · exact image_eq_empty.1 h
  · exact absurd (h ▸ hC) (noncompact_univ ℝ)

end CobordismLow
