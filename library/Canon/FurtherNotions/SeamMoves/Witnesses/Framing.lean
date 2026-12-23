/-
The seams of a fusion and its twisted variant.
-/
import Canon.Lemmas.FurtherNotions.SeamMoves
import Canon.Models.FloerAnalysis.JordanDisc
import Canon.FurtherNotions.SeamMoves.Witnesses.FourHolesCharts
import Canon.FurtherNotions.SeamMoves.Witnesses.LowerHalf
import Canon.FurtherNotions.SeamMoves.Witnesses.TwistedCut

/-!
# A fusion end cannot be twisted about its cut

On the sphere with four holes, the seams before and after a fusion lie together in a disc without
holes.  So the end of a fusion is no longer one when its seams are twisted about the cut.

## Main results

* `FurtherNotions.SeamMoves.exists_log_of_isAssociativityMove`: logarithms on the seams.
* `FurtherNotions.SeamMoves.not_isAssociativityMove_twistedCut`: the twisted marking.
-/

open scoped Manifold
open Metric Set Surface Surface.Planar Surface.FusionWitness FurtherTheory BordismPresentation

noncomputable section

namespace FurtherNotions.SeamMoves

variable {M M' : FurtherTheory.Marking eSurface IsStraightTriangle}

/-- Around no hole do the seams before and after a fusion wind. -/
theorem exists_log_of_isAssociativityMove (hM : M.curves.ncard = 1)
    (h : IsAssociativityMove M M') {w : ℂ} (hw : w ∈ fourHoles) :
    ∃ L : Sphere4 → ℂ, ContinuousOn L (⋃₀ (M.edges ∪ M'.edges)) ∧
      ∀ q ∈ ⋃₀ (M.edges ∪ M'.edges), Complex.exp (L q) = q - w := by
  obtain ⟨φ, h, h', -⟩ := h
  have hc : M.curves \ {φ '' sphere (-1) 2} = ∅ := by
    obtain ⟨c, hc⟩ := ncard_eq_one.1 hM
    rw [hc, ← show φ '' sphere (-1) 2 = c from hc.subset h.2.1, Set.sdiff_self]
  have hφ := hc ▸ h.1
  have hi : InjOn φ (holedDisc 4 fourHoles) := by
    refine injOn_holedDisc (fun x hx => hx.1.resolve_left fun hp => ?_) hφ
    obtain ⟨c, hc, hxc⟩ := M.points_subset hp
    exact disjoint_left.1 (M.disjoint_boundary c hc) hxc hx.2
  have hU := NonAdjacent.eq_of_isCutComponent hφ.2.2.1
  -- all seams lie in the closed lower half
  have hlow : ∀ q ∈ ⋃₀ (M.edges ∪ M'.edges), ∃ z ∈ lowerHalf, φ z = q := by
    rintro q ⟨A, hA | hA, hq⟩
    · obtain ⟨x, hxA, hx⟩ := M.edge_meets A hA
      obtain ⟨s, hs, rfl⟩ := h.exists_image_eq (.inl rfl)
        ⟨hA, x, hxA, hU.superset fun hb => hx (.inl hb)⟩
      exact (image_mono hs) hq
    · obtain ⟨x, hxA, hx⟩ := M'.edge_meets A hA
      obtain ⟨s, hs, rfl⟩ := h'.exists_image_eq (.inr rfl)
        ⟨hA, x, hxA, hU.superset fun hb => hx (.inl hb)⟩
      exact (image_mono hs) hq
  obtain ⟨L, hL, he⟩ := exists_log (f := fun z => (φ z : ℂ) - w)
    ((continuous_subtype_val.comp_continuousOn hφ.1).sub continuousOn_const) fun z _ h =>
      (FusionWitness.carrier_eq.subset (φ z).2).2 (mem_iUnion₂.2 ⟨w, hw, by
        rw [mem_ball_iff_norm, h, norm_zero]
        norm_num⟩)
  refine ⟨fun q => L (Function.invFunOn φ (holedDisc 4 fourHoles) q), hL.comp_continuousOn
    ((Jordan.continuousOn_invFunOn (isCompact_holedDisc _ _) hφ.1 hi).mono fun q hq => ?_),
    fun q hq => ?_⟩ <;> obtain ⟨z, hz, rfl⟩ := hlow q hq
  · exact mem_image_of_mem φ hz.1
  · exact (congrArg (fun z => Complex.exp (L z)) (hi.leftInvOn_invFunOn hz.1)).trans (he z hz)

/-- **The twisted marking is no end of a fusion.** -/
theorem not_isAssociativityMove_twistedCut : ¬ IsAssociativityMove leftCut twistedCut := fun h => by
  obtain ⟨L, hL, he⟩ := exists_log_of_isAssociativityMove (ncard_singleton _) h (w := 2) (by
    simp [fourHoles])
  exact false_of_log hL he

end FurtherNotions.SeamMoves
