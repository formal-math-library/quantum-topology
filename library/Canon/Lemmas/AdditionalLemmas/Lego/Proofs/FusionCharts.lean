/-
Standard charts of the second standard marking of the four-holed sphere.
-/
import Canon.BordismPresentation.GenusZero.Witnesses.FusionEdge
import Canon.Lemmas.BordismPresentation.GenusZero.PantsRotation

/-!
# Standard charts of the four-holed sphere

The standard four-holed sphere is cut along the circle `|z - 1| = 2` into a pair of pants inside,
which is a translate of the standard one, and one outside, whose chart is the mirror image of the
chart of the outer piece of the fusion model.  In both charts the seams are the standard ones.

## Main results

* `AdditionalLemmas.Lego.isStandardChart_inside`, `AdditionalLemmas.Lego.isStandardChart_outside`
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar Surface.FusionWitness

noncomputable section

namespace AdditionalLemmas.Lego

/-- A chart of the outer piece of the fusion model. -/
theorem isPiece_outer_of_eqOn {χ : ℂ ≃ₜ ℂ} (hχ : ∀ z, IsOrientationPreservingAt χ z)
    (hl : ∀ z : ℂ, ‖z + 1‖ ≤ 1 / 2 → χ z = 4 * z + 3)
    (hr : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 2 → χ z = z + 1) (ho : ∀ z : ℂ, 2 ≤ ‖z‖ → χ z = 2 * z) :
    IsPiece χ outerPiece fusionCurve fusionPoint := by
  have heq : EqOn χ outerChart (openHoledDisc 2 pantsHoles)ᶜ := by
    intro z hz
    rw [mem_compl_iff, mem_openHoledDisc_pants, not_and_or, not_and_or, not_lt, not_lt,
      not_lt] at hz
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
      simp only [mem_sphere_iff_norm, sub_zero, sub_neg_eq_add] at hz <;>
      linarith [h.1, h.2.1, h.2.2]
  have hV : vertices 2 pantsHoles ⊆ (openHoledDisc 2 pantsHoles)ᶜ :=
    fun z hz h => (PantsModel.vertices_subset hz).2 (PantsModel.inner_eq ▸ h)
  obtain ⟨v, hv, hvp⟩ := isPiece_outer.2.2.2.2
  refine ⟨hχ, fun z => ?_, fun C h => ?_, fun z hz => ?_, v, hv, by rw [heq (hV hv), hvp]⟩
  · rw [← himg, χ.injective.mem_set_image]
  · rw [image_congr fun z hz => heq (hC C h hz)]
    exact isPiece_outer.2.2.1 C h
  · rw [heq (hV hz)]
    exact isPiece_outer.2.2.2.1 hz

/-- A chart of a piece which carries the standard seams onto the seams there is standard. -/
theorem isStandardChart_markingOf {ψA ψB χ : ℂ ≃ₜ ℂ} {WA WB c : Set ℂ} {p : ℂ}
    (hc : IsCut c p WA WB) (hA : IsPiece ψA WA c p) (hB : IsPiece ψB WB c p) {TA TB : Set (Set ℂ)}
    (hTA : Planar.IsPantsSeams TA) (hTB : Planar.IsPantsSeams TB) :
    (IsPiece χ WA c p → (fun s => χ '' s) '' standardSeams = (fun s => ψA '' s) '' TA →
      (markingOf hc hA hB hTA hTB).IsStandardChart (lift ∘ χ)) ∧
    (IsPiece χ WB c p → (fun s => χ '' s) '' standardSeams = (fun s => ψB '' s) '' TB →
      (markingOf hc hA hB hTA hTB).IsStandardChart (lift ∘ χ)) := by
  have key : ∀ {ψ ψ' : ℂ ≃ₜ ℂ} {W W' : Set ℂ} (hc : IsCut c p W W') (h : IsPiece ψ W c p)
      (h' : IsPiece ψ' W' c p) (hχ : IsPiece χ W c p) {T T' : Set (Set ℂ)},
      Planar.IsPantsSeams T → Planar.IsPantsSeams T' →
      (fun s => χ '' s) '' standardSeams = (fun s => ψ '' s) '' T →
      seamsIn (seams ψ ψ' T T') ((lift ∘ χ) '' openHoledDisc 2 pantsHoles) =
        (fun s => (lift ∘ χ) '' s) '' standardSeams := by
    intro ψ ψ' W W' hc h h' hχ T T' hT hT' e
    have h1 : (lift ∘ χ) '' openHoledDisc 2 pantsHoles =
        (lift ∘ ψ) '' openHoledDisc 2 pantsHoles := by
      rw [image_comp, image_comp, image_open hχ, image_open h]
    rw [h1, seamsIn_eq hc h h' hT hT']
    have h2 := congrArg (fun F => (fun s => lift '' s) '' F) e
    simp only [image_image] at h2 ⊢
    exact h2.symm
  refine ⟨fun hχ e => ⟨isPieceChart hc hχ, key hc hA hB hχ hTA hTB e⟩,
    fun hχ e => ⟨isPieceChart (isCut_symm hc) hχ, ?_⟩⟩
  change seamsIn (seams _ _ _ _) _ = _
  rw [seams_comm]
  exact key (isCut_symm hc) hB hA hχ hTB hTA e

/-- The mirror image of a chart, on the mirror images of seams. -/
theorem image_mirror_comp (ψ : ℂ ≃ₜ ℂ) (T : Set (Set ℂ)) :
    (fun s => ((mirrorHomeo.trans ψ).trans mirrorHomeo) '' s) ''
        ((fun s => mirrorHomeo '' s) '' T) =
      (fun s => mirror '' s) '' ((fun s => ψ '' s) '' T) := by
  simp only [image_image]
  refine image_congr fun s _ => image_congr fun z _ => ?_
  exact congrArg (fun w => mirror (ψ w)) (mirror_mirror z)

/-- **The pair of pants inside** the circle `|z - 1| = 2`. -/
theorem isStandardChart_inside :
    mirrorMarking.IsStandardChart fun z => lift (z + 1) := by
  have h := (isStandardChart_markingOf isCut_mirror (isPiece_mirror isPiece_inner)
    (isPiece_mirror isPiece_outer) (isPantsSeams_mirror Planar.isPantsSeams_standardSeams)
    (isPantsSeams_mirror isPantsSeams_outerSeams)).1 (isPiece_mirror isPiece_inner) (by
      rw [coe_mirrorHomeo, BordismPresentation.GenusZero.image_mirror_standardSeams])
  have e : (fun z => lift (z + 1)) = lift ∘ (mirrorHomeo.trans innerChart).trans mirrorHomeo :=
    funext fun z => congrArg lift (show z + 1 = mirror (mirror z + -1) by simp [mirror, add_comm])
  rw [e]
  exact h

/-- **The pair of pants outside** the circle `|z - 1| = 2`. -/
theorem isStandardChart_outside {χ : ℂ ≃ₜ ℂ} (hχ : ∀ z, IsOrientationPreservingAt χ z)
    (hl : ∀ z : ℂ, ‖z + 1‖ ≤ 1 / 2 → χ z = 4 * z + 3)
    (hr : ∀ z : ℂ, ‖z - 1‖ ≤ 1 / 2 → χ z = z + 1) (ho : ∀ z : ℂ, 2 ≤ ‖z‖ → χ z = 2 * z)
    (hs : (fun A => χ '' A) '' standardSeams = {bent, segment ℝ fusionPoint (-4 * Complex.I),
      segment ℝ (2 - Complex.I / 2) (-4 * Complex.I)}) :
    mirrorMarking.IsStandardChart fun z => lift (mirror (χ (mirror z))) := by
  have h := (isStandardChart_markingOf isCut_mirror (isPiece_mirror isPiece_inner)
    (isPiece_mirror isPiece_outer) (isPantsSeams_mirror Planar.isPantsSeams_standardSeams)
    (isPantsSeams_mirror isPantsSeams_outerSeams)).2
    (isPiece_mirror (isPiece_outer_of_eqOn hχ hl hr ho)) (by
      conv_lhs => rw [← BordismPresentation.GenusZero.image_mirror_standardSeams,
        ← coe_mirrorHomeo]
      rw [image_mirror_comp, image_mirror_comp, hs, outerSeams, image_image]
      simp [image_image])
  exact h

end AdditionalLemmas.Lego
