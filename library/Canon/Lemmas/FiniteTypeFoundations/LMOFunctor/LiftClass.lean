/-
The symmetrised lifts of a series of Jacobi diagrams on a skeleton.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Symmetrized
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.ClosingKernel

/-!
# Lifts are one class modulo link relations

Placing the legs of open diagrams in all orders on a skeleton is onto, and its kernel is spanned by
the link relators at the circles.  So the lifts of a series on the skeleton are one class of series
of open diagrams modulo link relations, and on a skeleton of intervals there is one lift.

## Main results

* `FiniteTypeFoundations.ker_symmetrizeClose`
* `FiniteTypeFoundations.exists_isSymmetrizedLift_iff`
-/

open Jacobi Jacobi.TangleSpace

noncomputable section

namespace FiniteTypeFoundations

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
/-- A skeleton is made of intervals by closing some of them. -/
theorem skeletonKinds_eq_or (closed : X → Bool) (x : X) :
    skeletonKinds closed x = SiteKind.interval ∨
      SiteKind.interval = SiteKind.interval ∧ skeletonKinds closed x = SiteKind.circle := by
  cases h : closed x <;> simp [skeletonKinds, h]

/-- **The kernel of the symmetrisation onto a skeleton** is spanned by the link relators at its
circles. -/
theorem ker_symmetrizeClose (closed : X → Bool) : LinearMap.ker (symmetrizeClose closed) =
    ⨆ s ∈ Finset.univ.filter fun x => closed x = true,
      linkRelators (k := ℚ) (fun _ : X => SiteKind.asterisk) s := by
  have hall (t : X) : t ∈ (Finset.univ : Finset X).toList := Finset.mem_toList.2 (Finset.mem_univ t)
  refine le_antisymm ?_ (iSup₂_le fun s hs R hR => ?_)
  · refine (ker_closeStrands_comp_symmetrization_le _ _ (skeletonKinds fun _ : X => false) _
      (Finset.nodup_toList _) (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (hall t) ht)
      symmetrization_univ_bijective.1 (skeletonKinds_eq_or closed) _ (fun x hx => ?_)
      fun _ _ => rfl).trans (iSup₂_mono fun s _ => Submodule.span_le.2 ?_)
    · cases h : closed x
      · exact absurd (by simp [skeletonKinds, h]) hx
      · simpa using h
    · rintro _ ⟨D, l, rfl⟩
      obtain ⟨t, ht⟩ := D.legs_cover l
      exact Submodule.subset_span ⟨D, t, l, .inl rfl, ht, rfl⟩
  · exact closeStrands_symmetrization_eq_zero_of_mem_linkRelators (Finset.nodup_toList _)
      (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (hall t) ht)
      (skeletonKinds_eq_or closed) (hall s)
      (by simp [skeletonKinds, (Finset.mem_filter.1 hs).2]) hR

/-- **The lifts of a series are one class modulo link relations** at the circles of the skeleton:
there is a lift, and the others are those that differ from it by link relators. -/
theorem exists_isSymmetrizedLift_iff (closed : X → Bool)
    (Z : GradedCompletion.space (degreePart ℚ (skeletonKinds closed))) :
    ∃ G : GradedCompletion.space (degreePart ℚ (fun _ : X => SiteKind.asterisk)),
      ∀ G', IsSymmetrizedLift closed Z G' ↔ ∀ d, G'.1 d - G.1 d ∈
        ⨆ s ∈ Finset.univ.filter fun x => closed x = true,
          linkRelators (fun _ : X => SiteKind.asterisk) s := by
  have hsurj (d : ℕ) : ∃ x ∈ degreePart ℚ (fun _ : X => SiteKind.asterisk) d,
      symmetrizeClose closed x = Z.1 d := by
    have h : degreePart ℚ (skeletonKinds closed) d ≤
        (degreePart ℚ (fun _ : X => SiteKind.asterisk) d).map (symmetrizeClose closed) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨D, hD, rfl⟩
      exact ⟨intervalEquiv.symm (of ℚ _ D),
        intervalEquiv_symm_mem_degreePart (Submodule.subset_span ⟨D, hD, rfl⟩),
        (congrArg (closeStrands ℚ _ _ (skeletonKinds_eq_or closed))
          (intervalEquiv.apply_symm_apply _)).trans (closeStrands_of _ _ _ _ D)⟩
    exact h (Z.2 d)
  choose x hx hxZ using hsurj
  refine ⟨⟨x, hx⟩, fun G' => forall_congr' fun d => ?_⟩
  rw [← ker_symmetrizeClose, LinearMap.mem_ker, map_sub, hxZ, sub_eq_zero]

end FiniteTypeFoundations

end
