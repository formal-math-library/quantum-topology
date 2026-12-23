/-
The standard fusion joins two standard markings whose curves differ.
-/
import Canon.BordismPresentation.GenusZero.Witnesses.FourHoles
import Canon.BordismPresentation.GenusZero.Witnesses.FusionChart
import Canon.BordismPresentation.GenusZero.Witnesses.NonAdjacent

/-!
# A fusion which changes the class

An axial chart of the outer piece carries the standard seams exactly onto the seams of the
standard four-holed sphere there, so its two standard markings are standard.  Their curves separate
the holes differently.

* `BordismPresentation.FusionEdge.exists_fusion_changing_curves`: a fusion move between standard
  markings whose curves no homeomorphism fixing the boundary matches.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar Surface.FusionWitness
open BordismPresentation.SeamOrientation

noncomputable section

namespace BordismPresentation.FusionEdge

/-- A chart of the outer piece which carries the standard seams onto the seams there. -/
theorem exists_isPiece_outer :
    ∃ χ : ℂ ≃ₜ ℂ, IsPiece χ outerPiece fusionCurve fusionPoint ∧
      (fun s => χ '' s) '' standardSeams = (fun s => outerChart '' s) '' outerSeams := by
  obtain ⟨χ, hor, -, -, hl, hr, ho, hs⟩ := GenusZero.exists_fusionChart
  have heq : EqOn χ outerChart (openHoledDisc 2 pantsHoles)ᶜ := by
    intro z hz
    rw [mem_compl_iff, mem_openHoledDisc_pants, not_and_or, not_and_or, not_lt, not_lt, not_lt] at hz
    rcases hz with h | h | h
    · rw [ho z h, outerChart_outer h]
    · rw [hl z h, outerChart_left h]
    · rw [hr z h, outerChart_right h]
  have himg : χ '' openHoledDisc 2 pantsHoles = outerPiece := by
    rw [← image_open isPiece_outer, ← compl_inj_iff, ← image_compl_eq χ.bijective,
      ← image_compl_eq outerChart.bijective]
    exact image_congr heq
  have hC : ∀ C ∈ circles 2 pantsHoles, C ⊆ (openHoledDisc 2 pantsHoles)ᶜ := by
    rw [circles_pants]
    rintro C (rfl | rfl | rfl) z hz h <;> rw [mem_openHoledDisc_pants] at h <;>
      simp only [mem_sphere_iff_norm, sub_zero, sub_neg_eq_add] at hz <;> linarith [h.1, h.2.1, h.2.2]
  have hV : vertices 2 pantsHoles ⊆ (openHoledDisc 2 pantsHoles)ᶜ :=
    fun z hz h => (PantsModel.vertices_subset hz).2 (PantsModel.inner_eq ▸ h)
  obtain ⟨v, hv, hvp⟩ := isPiece_outer.2.2.2.2
  refine ⟨χ, ⟨hor, fun z => ?_, fun C h => ?_, fun z hz => ?_, v, hv, by rw [heq (hV hv), hvp]⟩, ?_⟩
  · rw [← himg, χ.injective.mem_set_image]
  · rw [image_congr fun z hz => heq (hC C h hz)]
    exact isPiece_outer.2.2.1 C h
  · rw [heq (hV hz)]
    exact isPiece_outer.2.2.2.1 hz
  · rw [hs, outerSeams, image_image]
    simp [image_image]

/-- The standard marking with curve `|z + 1| = 2` is standard. -/
theorem isStandard_fusionMarking : fusionMarking.IsStandard := by
  obtain ⟨χ, hχ, hs⟩ := exists_isPiece_outer
  exact NonAdjacent.isStandard_markingOf isCut_fusion _ _ isPiece_inner hχ _ _ rfl hs

/-- The standard marking with curve `|z - 1| = 2` is standard. -/
theorem isStandard_mirrorMarking : mirrorMarking.IsStandard := by
  obtain ⟨χ, hχ, hs⟩ := exists_isPiece_outer
  refine NonAdjacent.isStandard_markingOf isCut_mirror _ _ (isPiece_mirror isPiece_inner)
    (isPiece_mirror hχ) _ _ ?_ ?_
  · rw [coe_mirrorHomeo, GenusZero.image_mirror_standardSeams]
  · have key : ∀ (ψ : ℂ ≃ₜ ℂ) (T : Set (Set ℂ)),
        (fun s => ((mirrorHomeo.trans ψ).trans mirrorHomeo) '' s) ''
            ((fun s => mirrorHomeo '' s) '' T) =
          (fun s => mirror '' s) '' ((fun s => ψ '' s) '' T) := by
      intro ψ T
      simp only [image_image]
      refine image_congr fun s _ => image_congr fun z _ => ?_
      exact congrArg (fun w => mirror (ψ w)) (mirror_mirror z)
    conv_lhs => rw [← GenusZero.image_mirror_standardSeams, ← coe_mirrorHomeo]
    rw [key, key, hs]

/-- No homeomorphism fixing the boundary carries one curve to the other. -/
theorem image_curves_ne {k : Sphere4 ≃ₜ Sphere4}
    (hk : k ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Sphere4)) :
    (fun c => k '' c) '' fusionMarking.curves ≠ mirrorMarking.curves := by
  intro h
  change (fun c => k '' c) '' {lift '' fusionCurve} = {lift '' (mirror '' fusionCurve)} at h
  rw [image_singleton, singleton_eq_singleton_iff] at h
  let γ : ℝ → Sphere4 := fun x => lift ((x : ℂ) - Complex.I / 2)
  have hcar : ∀ x ∈ Icc (0 : ℝ) 2, ((x : ℂ) - Complex.I / 2) ∈ sphere4.carrier := fun x hx =>
    FusionWitness.carrier_eq ▸ NonAdjacent.line_mem_holedDisc (by linarith [hx.1]) hx.2
  have hZ : IsPreconnected (γ '' Icc 0 2) :=
    isPreconnected_Icc.image γ (continuousOn_lift.comp (by fun_prop) hcar)
  have hd : Disjoint (γ '' Icc 0 2) (k '' (lift '' fusionCurve)) := by
    rw [h, disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨w, ⟨z, hz, rfl⟩, e⟩
    have hw := sphere4.inner_subset_carrier (mirror_mem_inner.2 (fusionCurve_subset_inner hz))
    have e' := injOn_lift hw (hcar x hx) e
    rw [fusionCurve, mem_sphere_iff_norm, ← mirror_mirror z, e', norm_mirror_sub] at hz
    have h1 : |x - 1| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have := Complex.norm_le_abs_re_add_abs_im ((x : ℂ) - Complex.I / 2 - mirror (-1))
    simp [mirror] at this hz
    linarith
  have hb : ∀ x : ℝ, x = 0 ∨ x = 2 → γ x ∈ (𝓡∂ 2).boundary Sphere4 := by
    intro x hx
    refine eSurface.markedPoints_subset ?_
    show (γ x : ℂ) ∈ vertices 4 fourHoles
    rw [FusionWitness.val_lift (hcar x (by rcases hx with rfl | rfl <;> norm_num)),
      FusionWitness.vertices_eq]
    rcases hx with rfl | rfl
    · exact ⟨2, by simp [vertex, neg_div]⟩
    · exact ⟨3, by simp [vertex]⟩
  have hv : ∀ x ∈ Icc (0 : ℝ) 2, (γ x : ℂ) = (x : ℂ) - Complex.I / 2 := fun x hx =>
    FusionWitness.val_lift (hcar x hx)
  have h2 := NonAdjacent.same_side hk hZ hd (mem_image_of_mem γ (left_mem_Icc.2 zero_le_two))
    (mem_image_of_mem γ (right_mem_Icc.2 zero_le_two)) (hb 0 (Or.inl rfl)) (hb 2 (Or.inr rfl)) (by
      rw [hv 0 (left_mem_Icc.2 zero_le_two)]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by simp; norm_num))
  rw [hv 2 (right_mem_Icc.2 zero_le_two)] at h2
  have h3 := Complex.abs_re_le_norm (((2 : ℝ) : ℂ) - Complex.I / 2 + 1)
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re] at h3
  norm_num at h3
  push_cast at h2
  linarith

/-- A fusion leads from a standard marking to one of another class, with curves that no
homeomorphism fixing the boundary matches. -/
theorem exists_fusion_changing_curves :
    ∃ M N : Marking eSurface, M.IsStandard ∧ N.IsStandard ∧ M.IsFusionMove N ∧
      M.toClass ≠ N.toClass ∧ ∀ k ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Sphere4),
        (fun c => k '' c) '' M.curves ≠ N.curves := by
  refine ⟨fusionMarking, mirrorMarking, isStandard_fusionMarking, isStandard_mirrorMarking,
    FusionWitness.isFusionMove, fun e => ?_, fun k hk => image_curves_ne hk⟩
  obtain ⟨k, hk, i⟩ := PantsMoves.exists_isImage_of_toClass_eq e
  exact image_curves_ne hk i.1.symm

end BordismPresentation.FusionEdge
