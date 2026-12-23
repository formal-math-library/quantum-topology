/-
The spin structures of the two halves of a zigzag.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.SumPullback
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.ZigzagMarks
import Canon.Lemmas.Bordism.Dual

/-!
# The two halves of a zigzag

Four cylinders make one, and the zigzag of a bent cylinder uses the same four pieces: a bent one
beside a straight one, and a straight one beside a bent one.  A spin structure on the glued cylinder
that pulls back to the four pieces pulls back to the two halves.

## Main results

* `BordismB.IsGluing.isPullback_zigzag_left`, `BordismB.IsGluing.isPullback_zigzag_right`
-/

open scoped Manifold ContDiff
open Module Set Function Manifold.OrientedFrameBundle BordismB.ClosedOrientedManifold

noncomputable section

namespace BordismB.IsGluing

variable {M : ClosedOrientedManifold 2} {j₁ j₂ : (cylinder M).carrier → (cylinder M).carrier}
  (h : IsGluing (cylinder M) (cylinder M) (cylinder M) j₁ j₂)
  {q r : Manifold.RigidSpinStructure (cylinder M).orientation}
include h

/-- The first half: the bent cylinder beside the cylinder. -/
theorem isPullback_zigzag_left {p : Manifold.RigidSpinStructure
      ((cylinder M).bendIn.sum (cylinder M)).orientation}
    (hl : q.IsPullback (M' := ((cylinder M).bendIn.sum (cylinder M)).carrier) Sum.inl p univ)
    (hr : q.IsPullback (M' := ((cylinder M).bendIn.sum (cylinder M)).carrier) Sum.inr p univ)
    (k₁ : q.IsPullback (j₂ ∘ j₁) r
      (range (timeFrame M ⟨1, by simp⟩) ∪ range (bentTimeFrame M ⟨0, by simp⟩)))
    (k₂ : q.IsPullback (j₁ ∘ j₁) r
      (range (timeFrame M ⟨0, by simp⟩) ∪ range (timeFrame M ⟨1, by simp⟩))) :
    p.IsPullback (Sum.elim (j₂ ∘ j₁) (j₁ ∘ j₁)) r
      (((cylinder M).bendIn.sum (cylinder M)).relabelOut (sumAssoc M M.reverse M)
        (preserves_sumAssoc M M.reverse M)).endFrames := by
  have hcl : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 j₁ := h.contMDiff_left.of_le (by simp)
  have hcr : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 j₂ := h.contMDiff_right.of_le (by simp)
  have hinl := Manifold.Orientation.preserves_inl (cylinder M).orientation (cylinder M).orientation
  have hinr := Manifold.Orientation.preserves_inr (cylinder M).orientation (cylinder M).orientation
  have hdl : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1
      (Sum.inl : (cylinder M).carrier → (cylinder M).carrier ⊕ (cylinder M).carrier) :=
    ContMDiff.inl
  have hdr : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1
      (Sum.inr : (cylinder M).carrier → (cylinder M).carrier ⊕ (cylinder M).carrier) :=
    ContMDiff.inr
  let A₀ := (cylinder M).bendIn.sum (cylinder M)
  let A := A₀.relabelOut (sumAssoc M M.reverse M) (preserves_sumAssoc M M.reverse M)
  refine hl.sumElim hr (fun x => (h.preserves_right _).comp (h.preserves_left x)
      (hcr.mdifferentiable one_ne_zero _) (hcl.mdifferentiable one_ne_zero _))
    (fun x => (h.preserves_left _).comp (h.preserves_left x)
      (hcl.mdifferentiable one_ne_zero _) (hcl.mdifferentiable one_ne_zero _))
    (h.zigzag h h).preserves_left (hcr.comp hcl) (hcl.comp hcl) k₁ k₂ ?_
  refine Subset.trans (endFrames_subset (S := push hinl hdl ''
      (range (timeFrame M ⟨1, by simp⟩) ∪ range (bentTimeFrame M ⟨0, by simp⟩)) ∪
    push hinr hdr ''
      (range (timeFrame M ⟨0, by simp⟩) ∪ range (timeFrame M ⟨1, by simp⟩))) ?_ ?_) ?_
  · refine exists_isEndFrame_elimCollar (A₀.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp))
      (fun p => isEmptyElim p.1.1) fun p => ?_
    obtain ⟨a, ha, e⟩ := exists_isEndFrame_push A (W := cylinder M)
      (S := range (timeFrame M ⟨0, by simp⟩) ∪ range (timeFrame M ⟨1, by simp⟩)) hinr
      hdr (cylinder M).isLocalDiffeomorph_inCollar.contMDiff
      (fun p => ⟨_, Or.inl ⟨p, rfl⟩, isEndFrame_cylinderFrame_zero p⟩) p
    exact ⟨a, Or.inr ha, e⟩
  · refine exists_isEndFrame_comp_map
      (Manifold.Orientation.Preserves.diffeomorph_symm (preserves_sumAssoc M M.reverse M))
      ((sumAssoc M M.reverse M).symm.contMDiff.of_le (by simp))
      (A₀.isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp)) ?_
    refine exists_isEndFrame_elimCollar
      (A₀.isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp)) (fun p => ?_) fun p => ?_
    · obtain ⟨a, ha, e⟩ := exists_isEndFrame_push A (W := (cylinder M).bendIn)
        (c := (cylinder M).bendIn.outCollar)
        (S := range (timeFrame M ⟨1, by simp⟩) ∪ range (bentTimeFrame M ⟨0, by simp⟩)) hinl
        hdl (cylinder M).bendIn.isLocalDiffeomorph_outCollar.contMDiff
        (exists_isEndFrame_elimCollar
          ((cylinder M).bendIn.isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp))
          (fun p => ⟨_, Or.inl ⟨p, rfl⟩, isEndFrame_cylinderFrame_one p⟩)
          fun p => ⟨_, Or.inr ⟨p, rfl⟩, isEndFrame_bentTimeFrame_zero p⟩) p
      exact ⟨a, Or.inl ha, e⟩
    · obtain ⟨a, ha, e⟩ := exists_isEndFrame_push A (W := cylinder M)
        (S := range (timeFrame M ⟨0, by simp⟩) ∪ range (timeFrame M ⟨1, by simp⟩)) hinr
        hdr (cylinder M).isLocalDiffeomorph_outCollar.contMDiff
        (fun p => ⟨_, Or.inr ⟨p, rfl⟩, isEndFrame_cylinderFrame_one p⟩) p
      exact ⟨a, Or.inr ha, e⟩
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    exacts [Or.inl ⟨x, hx, rfl⟩, Or.inr ⟨x, hx, rfl⟩]

/-- The second half: the cylinder beside the bent cylinder. -/
theorem isPullback_zigzag_right {p : Manifold.RigidSpinStructure
      ((cylinder M).sum (cylinder M).bendOut).orientation}
    (hl : q.IsPullback (M' := ((cylinder M).sum (cylinder M).bendOut).carrier) Sum.inl p univ)
    (hr : q.IsPullback (M' := ((cylinder M).sum (cylinder M).bendOut).carrier) Sum.inr p univ)
    (k₁ : q.IsPullback (j₂ ∘ j₂) r
      (range (timeFrame M ⟨0, by simp⟩) ∪ range (timeFrame M ⟨1, by simp⟩)))
    (k₂ : q.IsPullback (j₁ ∘ j₂) r
      (range (bentTimeFrame M ⟨1, by simp⟩) ∪ range (timeFrame M ⟨0, by simp⟩))) :
    p.IsPullback (Sum.elim (j₂ ∘ j₂) (j₁ ∘ j₂)) r
      ((cylinder M).sum (cylinder M).bendOut).endFrames := by
  have hcl : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 j₁ := h.contMDiff_left.of_le (by simp)
  have hcr : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 j₂ := h.contMDiff_right.of_le (by simp)
  have hinl := Manifold.Orientation.preserves_inl (cylinder M).orientation (cylinder M).orientation
  have hinr := Manifold.Orientation.preserves_inr (cylinder M).orientation (cylinder M).orientation
  have hdl : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1
      (Sum.inl : (cylinder M).carrier → (cylinder M).carrier ⊕ (cylinder M).carrier) :=
    ContMDiff.inl
  have hdr : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1
      (Sum.inr : (cylinder M).carrier → (cylinder M).carrier ⊕ (cylinder M).carrier) :=
    ContMDiff.inr
  let B := (cylinder M).sum (cylinder M).bendOut
  refine hl.sumElim hr (fun x => (h.preserves_right _).comp (h.preserves_right x)
      (hcr.mdifferentiable one_ne_zero _) (hcr.mdifferentiable one_ne_zero _))
    (fun x => (h.preserves_left _).comp (h.preserves_right x)
      (hcl.mdifferentiable one_ne_zero _) (hcr.mdifferentiable one_ne_zero _))
    (h.zigzag h h).preserves_right (hcr.comp hcr) (hcl.comp hcr) k₁ k₂ ?_
  refine Subset.trans (endFrames_subset (S := push hinl hdl ''
      (range (timeFrame M ⟨0, by simp⟩) ∪ range (timeFrame M ⟨1, by simp⟩)) ∪
    push hinr hdr ''
      (range (bentTimeFrame M ⟨1, by simp⟩) ∪ range (timeFrame M ⟨0, by simp⟩))) ?_ ?_) ?_
  · refine exists_isEndFrame_elimCollar (B.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp))
      (fun p => ?_) fun p => ?_
    · obtain ⟨a, ha, e⟩ := exists_isEndFrame_push B (W := cylinder M)
        (S := range (timeFrame M ⟨0, by simp⟩) ∪ range (timeFrame M ⟨1, by simp⟩)) hinl
        hdl (cylinder M).isLocalDiffeomorph_inCollar.contMDiff
        (fun p => ⟨_, Or.inl ⟨p, rfl⟩, isEndFrame_cylinderFrame_zero p⟩) p
      exact ⟨a, Or.inl ha, e⟩
    · obtain ⟨a, ha, e⟩ := exists_isEndFrame_push B (W := (cylinder M).bendOut)
        (c := (cylinder M).bendOut.inCollar)
        (S := range (bentTimeFrame M ⟨1, by simp⟩) ∪ range (timeFrame M ⟨0, by simp⟩)) hinr
        hdr (cylinder M).bendOut.isLocalDiffeomorph_inCollar.contMDiff
        (exists_isEndFrame_elimCollar
          ((cylinder M).bendOut.isLocalDiffeomorph_inCollar.contMDiff.of_le (by simp))
          (fun p => ⟨_, Or.inl ⟨p, rfl⟩, isEndFrame_bentTimeFrame_one p⟩)
          fun p => ⟨_, Or.inr ⟨p, rfl⟩, isEndFrame_cylinderFrame_zero p⟩) p
      exact ⟨a, Or.inr ha, e⟩
  · refine exists_isEndFrame_elimCollar (B.isLocalDiffeomorph_outCollar.contMDiff.of_le (by simp))
      (fun p => ?_) fun p => isEmptyElim p.1.1
    obtain ⟨a, ha, e⟩ := exists_isEndFrame_push B (W := cylinder M)
      (S := range (timeFrame M ⟨0, by simp⟩) ∪ range (timeFrame M ⟨1, by simp⟩)) hinl
      hdl (cylinder M).isLocalDiffeomorph_outCollar.contMDiff
      (fun p => ⟨_, Or.inr ⟨p, rfl⟩, isEndFrame_cylinderFrame_one p⟩) p
    exact ⟨a, Or.inl ha, e⟩
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    exacts [Or.inl ⟨x, hx, rfl⟩, Or.inr ⟨x, hx, rfl⟩]

end BordismB.IsGluing

end
