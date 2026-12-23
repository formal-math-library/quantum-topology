/-
The pieces of a closed-up 3-manifold outside one of its cylinders.
-/
import Canon.Lemmas.Bordism.BoundingRestrict
import Canon.Lemmas.BordismPresentation.Signature.ClosedUp.Rim
import Canon.Lemmas.BordismPresentation.Signature.Parts
import Canon.Lemmas.BordismPresentation.Signature.Wall.ThickeningPieces

/-!
# The outside of a cylinder

In a closed-up 3-manifold the closure of the outside of the cylinder over the bounding surface
of an end is the union of the four other pieces.

## Main results

* `BordismB.CSig.InRim.mem_boundary`: the rim lies in the boundary of the cylinder.
* `BordismB.CSig.TwoHom.closure_compl_range_inclOut`, `closure_compl_range_inclIn`.
-/

open scoped Manifold ContDiff
open Set Function Manifold BordismPresentation.Signature

noncomputable section

namespace BordismB.CSig

variable {A B : Obj}

/-- The rim lies in the boundary of the cylinder. -/
theorem InRim.mem_boundary {q : Icc (0 : ℝ) 1 × B.bounding.carrier} (hq : InRim B q) :
    q ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary (Icc (0 : ℝ) 1 × B.bounding.carrier) := by
  rw [ModelWithCorners.boundary_prod]
  rcases hq with h | h | ⟨y, hy⟩
  · exact Or.inr ⟨by rw [boundary_Icc]; exact Or.inl h, mem_univ _⟩
  · exact Or.inr ⟨by rw [boundary_Icc]; exact Or.inr h, mem_univ _⟩
  · refine Or.inl ⟨mem_univ _, ?_⟩
    rw [B.bounding.boundary_eq, ← hy]
    exact Or.inr ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩

variable {f g : Hom A B} (x : TwoHom f g)

/-- The closure of the outside of the outgoing cylinder is made of the four other pieces. -/
theorem TwoHom.closure_compl_range_inclOut :
    closure (range x.inclOut)ᶜ =
      range x.inclSource ∪ range x.inclIn ∪ range x.inclBordism ∪ range x.inclTarget := by
  obtain ⟨⟨cS, cI, cX, cO, cT⟩, hcov⟩ := x.continuous_incl_and_cover
  refine Subset.antisymm (closure_minimal (fun p hp => ?_) ?_) fun p hp => ?_
  · rcases hcov p with h | h | h | h | h
    exacts [Or.inl (Or.inl (Or.inl h)), Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h),
      absurd h hp, Or.inr h]
  · exact (((isCompact_range cS).union (isCompact_range cI)).union
      (isCompact_range cX)).union (isCompact_range cT) |>.isClosed
  · by_cases hO : p ∈ range x.inclOut
    · obtain ⟨q, rfl⟩ := hO
      have hr : InRim B q := x.isClosedUp.inRim_of_mem_out (by
        rcases hp with ((h | h) | h) | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
          Or.inr (Or.inr (Or.inr h))])
      have h : x.inclOut q ∈ frontier (range x.inclOut) := by
        rw [x.isRetractiblePiece_inclOut.frontier_range x.bounding]
        exact mem_image_of_mem _ hr.mem_boundary
      rw [frontier_eq_closure_inter_closure] at h
      exact h.2
    · exact subset_closure hO

/-- The closure of the outside of the incoming cylinder is made of the four other pieces. -/
theorem TwoHom.closure_compl_range_inclIn :
    closure (range x.inclIn)ᶜ =
      range x.inclSource ∪ range x.inclBordism ∪ range x.inclOut ∪ range x.inclTarget := by
  obtain ⟨⟨cS, cI, cX, cO, cT⟩, hcov⟩ := x.continuous_incl_and_cover
  refine Subset.antisymm (closure_minimal (fun p hp => ?_) ?_) fun p hp => ?_
  · rcases hcov p with h | h | h | h | h
    exacts [Or.inl (Or.inl (Or.inl h)), absurd h hp, Or.inl (Or.inl (Or.inr h)), Or.inl (Or.inr h),
      Or.inr h]
  · exact (((isCompact_range cS).union (isCompact_range cX)).union
      (isCompact_range cO)).union (isCompact_range cT) |>.isClosed
  · by_cases hI : p ∈ range x.inclIn
    · obtain ⟨q, rfl⟩ := hI
      have hr : InRim A q := x.isClosedUp.inRim_of_mem_in (by
        rcases hp with ((h | h) | h) | h
        exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
          Or.inr (Or.inr (Or.inr h))])
      have h : x.inclIn q ∈ frontier (range x.inclIn) := by
        rw [x.isRetractiblePiece_inclIn.frontier_range x.bounding]
        exact mem_image_of_mem _ hr.mem_boundary
      rw [frontier_eq_closure_inter_closure] at h
      exact h.2
    · exact subset_closure hI

end BordismB.CSig
