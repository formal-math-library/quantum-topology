/-
Turns of frames at the seam of a gluing of two cylinders.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Category.BentFrames

/-!
# Turns at a seam

In a gluing of two cylinders over a surface into the cylinder the adapted frames of the outer
ends stay, those of the middle ends have one image, and the turns to the bent frames follow them,
as carrying frames commutes with turning planes.  So when a product structure with trivial turns
is pulled back from a structure of the glued cylinder, the change of marks at a bent frame of an
end is the transport of that structure along the carried turn.

## Main results

* `BordismB.IsGluing.frames_seam`, `BordismB.IsGluing.turn_seam`
* `BordismB.IsBentProduct.exists_marks`
-/

open scoped Manifold ContDiff Topology
open Module Set Function Filter Manifold.OrientedFrameBundle

noncomputable section

namespace BordismB

variable {M : ClosedOrientedManifold 2} {f g : (cylinder M).carrier → (cylinder M).carrier}

/-- Turns follow carried adapted frames. -/
theorem push_turnMap_eq (hf : (cylinder M).orientation.Preserves (cylinder M).orientation f)
    (hg : (cylinder M).orientation.Preserves (cylinder M).orientation g)
    (hc : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 f) (hd : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 g)
    {t t' : Icc (0 : ℝ) 1} {p : Manifold.OrientedFrameBundle M.reverse.orientation}
    (h : Manifold.OrientedFrameBundle.push hf hc (timeFrame M t (reverseFrame M p)) =
      Manifold.OrientedFrameBundle.push hg hd (timeFrame M t' (reverseFrame M p)))
    (s : unitInterval) :
    Manifold.OrientedFrameBundle.push hf hc (turnMap M (s, (t, p))) =
      Manifold.OrientedFrameBundle.push hg hd (turnMap M (s, (t', p))) := by
  refine (DFunLike.congr_fun (pushMap_comp_rotationLoop (hf := hf) (hc := hc) (h := rfl)
    (cylinderFrame M (t, reverseFrame M p)) collarIndex_ne) (Circle.exp (Real.pi * s))).trans
    (Eq.trans ?_ (DFunLike.congr_fun (pushMap_comp_rotationLoop (hf := hg) (hc := hd) (h := rfl)
      (cylinderFrame M (t', reverseFrame M p)) collarIndex_ne) (Circle.exp (Real.pi * s))).symm)
  exact congrArg (fun a => rotationLoop a _ _ (fun e => collarIndex_ne (Fin.cast_injective rfl e))
    (Circle.exp (Real.pi * s))) h

/-- A kept adapted frame keeps its turn. -/
theorem push_turnMap_self (hf : (cylinder M).orientation.Preserves (cylinder M).orientation f)
    (hc : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 f) {t : Icc (0 : ℝ) 1}
    {p : Manifold.OrientedFrameBundle M.reverse.orientation}
    (h : Manifold.OrientedFrameBundle.push hf hc (timeFrame M t (reverseFrame M p)) =
      timeFrame M t (reverseFrame M p)) (s : unitInterval) :
    Manifold.OrientedFrameBundle.push hf hc (turnMap M (s, (t, p))) = turnMap M (s, (t, p)) :=
  (push_turnMap_eq hf (Manifold.Orientation.Preserves.id _) hc contMDiff_id
    (h.trans (push_id _ _ _).symm) s).trans (push_id _ _ _)

namespace IsGluing

variable {j₁ j₂ : (cylinder M).carrier → (cylinder M).carrier}
  (h : IsGluing (cylinder M) (cylinder M) (cylinder M) j₁ j₂)
include h

/-- The frames carried by the first inclusion. -/
abbrev leftFrames : C(Manifold.OrientedFrameBundle (cylinder M).orientation,
    Manifold.OrientedFrameBundle (cylinder M).orientation) :=
  Manifold.OrientedFrameBundle.push h.preserves_left (h.contMDiff_left.of_le (by simp))

/-- The frames carried by the second inclusion. -/
abbrev rightFrames : C(Manifold.OrientedFrameBundle (cylinder M).orientation,
    Manifold.OrientedFrameBundle (cylinder M).orientation) :=
  Manifold.OrientedFrameBundle.push h.preserves_right (h.contMDiff_right.of_le (by simp))

theorem leftFrames_injective : Injective h.leftFrames :=
  (isEmbedding_push h.preserves_left (h.contMDiff_left.of_le (by simp))
    (h.continuous_left.isClosedEmbedding h.injective_left).isEmbedding).injective

theorem rightFrames_injective : Injective h.rightFrames :=
  (isEmbedding_push h.preserves_right (h.contMDiff_right.of_le (by simp))
    (h.continuous_right.isClosedEmbedding h.injective_right).isEmbedding).injective

theorem leftFrames_timeFrame_zero (p : Manifold.OrientedFrameBundle M.orientation) :
    h.leftFrames (timeFrame M ⟨0, by simp⟩ p) = timeFrame M ⟨0, by simp⟩ p :=
  ((isEndFrame_cylinderFrame_zero p).push h.preserves_left (h.contMDiff_left.of_le (by simp))
    (cylinder M).isLocalDiffeomorph_inCollar.contMDiff h.exists_inCollar).eq
      (isEndFrame_cylinderFrame_zero p)

theorem rightFrames_timeFrame_one (p : Manifold.OrientedFrameBundle M.orientation) :
    h.rightFrames (timeFrame M ⟨1, by simp⟩ p) = timeFrame M ⟨1, by simp⟩ p :=
  ((isEndFrame_cylinderFrame_one p).push h.preserves_right (h.contMDiff_right.of_le (by simp))
    (cylinder M).isLocalDiffeomorph_outCollar.contMDiff h.exists_outCollar).eq
      (isEndFrame_cylinderFrame_one p)

/-- **The adapted frames of the two middle ends have one image.** -/
theorem frames_seam (p : Manifold.OrientedFrameBundle M.orientation) :
    h.rightFrames (timeFrame M ⟨0, by simp⟩ p) = h.leftFrames (timeFrame M ⟨1, by simp⟩ p) := by
  obtain ⟨oT, hS⟩ := h.exists_isSeamCover
  obtain ⟨a₂, ha₂, ha⟩ := h.exists_inFrame hS (by simp)
  rw [show timeFrame M ⟨0, by simp⟩ p = a₂ p from
      ((ha₂ p).eq (isEndFrame_cylinderFrame_zero p)).symm,
    show timeFrame M ⟨1, by simp⟩ p = (cylinder M).outFrame (by simp) p from
      (((cylinder M).isEndFrame_outFrame _ p).eq (isEndFrame_cylinderFrame_one p)).symm]
  exact (ha p).symm

/-- The turns at the two middle ends have one image. -/
theorem turn_seam (s : unitInterval) (p : Manifold.OrientedFrameBundle M.reverse.orientation) :
    h.rightFrames (turnMap M (s, (⟨0, by simp⟩, p))) =
      h.leftFrames (turnMap M (s, (⟨1, by simp⟩, p))) :=
  push_turnMap_eq _ _ _ _ (h.frames_seam _) s

theorem leftFrames_turn_zero (s : unitInterval)
    (p : Manifold.OrientedFrameBundle M.reverse.orientation) :
    h.leftFrames (turnMap M (s, (⟨0, by simp⟩, p))) = turnMap M (s, (⟨0, by simp⟩, p)) :=
  push_turnMap_self _ _ (h.leftFrames_timeFrame_zero _) s

theorem rightFrames_turn_one (s : unitInterval)
    (p : Manifold.OrientedFrameBundle M.reverse.orientation) :
    h.rightFrames (turnMap M (s, (⟨1, by simp⟩, p))) = turnMap M (s, (⟨1, by simp⟩, p)) :=
  push_turnMap_self _ _ (h.rightFrames_timeFrame_one _) s

end IsGluing

/-- **The changes of marks of a pull-back of a product with trivial turns.** -/
theorem IsBentProduct.exists_marks {σ : Manifold.RigidSpinStructure M.orientation}
    {q q' : Manifold.RigidSpinStructure (cylinder M).orientation} (hb : IsBentProduct σ q)
    (hf : (cylinder M).orientation.Preserves (cylinder M).orientation f)
    (hc : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) 1 f)
    (hq : q.IsPullback f q' (cylinder M).endFrames) :
    ∃ u : Manifold.OrientedFrameBundle (cylinder M).orientation → ℤˣ,
      (∀ p, u (timeFrame M ⟨0, by simp⟩ p) = 1) ∧ (∀ p, u (timeFrame M ⟨1, by simp⟩ p) = 1) ∧
      q.transport = (q'.transport.comap (Manifold.OrientedFrameBundle.push hf hc)).gauge u ∧
      (∀ p, u (bentTimeFrame M ⟨0, by simp⟩ p) = q'.transport.toFun
        (((turnHomotopy M ⟨0, by simp⟩).evalAt p).map
          (Manifold.OrientedFrameBundle.push hf hc).continuous)) ∧
      ∀ p, u (bentTimeFrame M ⟨1, by simp⟩ p) = q'.transport.toFun
        (((turnHomotopy M ⟨1, by simp⟩).evalAt p).map
          (Manifold.OrientedFrameBundle.push hf hc).continuous) := by
  obtain ⟨u, hu, e⟩ := (Manifold.RigidSpinStructure.isPullback_iff hf hc).1 hq
  have h0 : ∀ p, u (timeFrame M ⟨0, by simp⟩ p) = 1 := fun p =>
    hu _ (Or.inl ⟨p, isEndFrame_cylinderFrame_zero p⟩)
  have h1 : ∀ p, u (timeFrame M ⟨1, by simp⟩ p) = 1 := fun p =>
    hu _ (Or.inr ⟨p, isEndFrame_cylinderFrame_one p⟩)
  have key : ∀ t p, u (timeFrame M t (reverseFrame M p)) = 1 → u (bentTimeFrame M t p) =
      q'.transport.toFun (((turnHomotopy M t).evalAt p).map
        (Manifold.OrientedFrameBundle.push hf hc).continuous) := fun t p ht => by
    have hv : q.transport.toFun ((turnHomotopy M t).evalAt p) = 1 := hb.2 (t, p)
    rw [e, PathTransport.gauge_toFun] at hv
    change (u (timeFrame M t (reverseFrame M p)))⁻¹ * _ * u (bentTimeFrame M t p) = 1 at hv
    rw [ht, inv_one, one_mul] at hv
    rw [← inv_eq_of_mul_eq_one_right hv, Int.units_inv_eq_self]
    rfl
  exact ⟨u, h0, h1, e, fun p => key _ p (h0 _), fun p => key _ p (h1 _)⟩

end BordismB

end
