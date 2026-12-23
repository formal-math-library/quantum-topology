/-
The two pairs of pants in a chart of a sphere with four holes.
-/
import Canon.BordismPresentation.GenusZero.Witnesses.FusionChart
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.ChartCriterion
import Canon.Surface.LegoGraph.Witnesses.FusionMove

/-!
# The two sides of a cut

A chart of a sphere with four holes, in which a cut of a marking runs around two of the holes, gives
charts of the two pairs of pants on the sides of the cut.

## Main results

* `FurtherNotions.SeamMoves.isPieceChart_piece`: the charts.
* `FurtherNotions.SeamMoves.exists_pieces`: maps of the plane which give them.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar Surface.FusionWitness
open BordismPresentation (openHoledDisc_subset)
open BordismPresentation.Markings (mem_region subset_region)
open FurtherTheorems.MaximalMarkings (isPieceChart_of_circles)

noncomputable section

namespace FurtherNotions.SeamMoves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {D : Set (Set S)} {V : Set S} {φ : ℂ → S}

/-- **The charts of the two pairs of pants.** -/
theorem isPieceChart_piece {χ : ℂ ≃ₜ ℂ} {W W' c : Set ℂ} {p : ℂ} (hc : IsCut c p W W')
    (hχ : IsPiece χ W c p) (hφ : IsPieceChart X (D \ {φ '' c}) V 4 fourHoles φ)
    (hD : φ '' c ∈ D) (hp : φ p ∈ V) : IsPieceChart X D V 2 pantsHoles (φ ∘ χ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hφ
  have hcO : c ⊆ openHoledDisc 4 fourHoles := inner_eq ▸ hc.1
  have hWO : W ⊆ openHoledDisc 4 fourHoles \ c := inner_eq ▸ hc.2.2.2.2.2.2.2 ▸ subset_union_left
  have hK : ∀ z ∈ holedDisc 2 pantsHoles, χ z ∈ holedDisc 4 fourHoles := fun z hz => by
    rcases mapsTo_carrier hχ (PantsModel.carrier_eq ▸ hz) with (e | e) | e
    · exact openHoledDisc_subset _ _ (hWO e).1
    · exact openHoledDisc_subset _ _ (hcO e)
    · exact carrier_eq ▸ e.1
  have hWimg : (φ ∘ χ) '' openHoledDisc 2 pantsHoles = φ '' W := by rw [image_comp, image_open hχ]
  have h0 : (0 : ℂ) ∈ openHoledDisc 2 pantsHoles := by
    rw [Planar.mem_openHoledDisc_pants]
    norm_num
  refine isPieceChart_of_circles X two_pos (fun w hw => ?_) (fun z hz w hw hzw => ?_)
    (h1.comp χ.continuous.continuousOn hK)
    (h2.comp χ.injective.injOn fun z hz => (hWO ((hχ.2.1 z).2 hz)).1) ?_ ?_
    (fun c hc h => absurd hc h) h0 ((h4 _ (hWO ((hχ.2.1 0).2 h0)).1).comp_right (hχ.1 0))
    (fun C hC => ?_) (fun z hz => ?_) sdiff_subset
  · simp only [pantsHoles, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> norm_num
  · simp only [pantsHoles, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hz hw
    rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
      first | exact (hzw rfl).elim | norm_num [dist_eq_norm]
  · exact (PantsModel.inner_eq ▸ PantsModel.isPreconnected_inner).image _
      ((h1.comp χ.continuous.continuousOn hK).mono (openHoledDisc_subset _ _))
  · rw [hWimg]
    rintro _ ⟨w, hw, rfl⟩
    have hr := mem_region.1 (subset_region h3 (mem_image_of_mem φ (hWO hw).1))
    refine mem_region.2 ⟨hr.1, fun d hd hwd => ?_⟩
    by_cases e : d = φ '' c
    · obtain ⟨z, hz, hzw⟩ := e ▸ hwd
      exact (hWO hw).2 (h2 (hcO hz) (hWO hw).1 hzw ▸ hz)
    · exact hr.2 d ⟨hd, e⟩ hwd
  · rw [image_comp]
    rcases hχ.2.2.1 C hC with e | e
    · exact ⟨h2.comp χ.injective.injOn fun z hz => hcO (e ▸ mem_image_of_mem χ hz),
        .inl (e ▸ hD)⟩
    · exact ⟨(h5 _ e).1.comp χ.injective.injOn (mapsTo_image χ C), (h5 _ e).2.imp_left fun h => h.1⟩
  · rcases hχ.2.2.2.1 hz with e | e
    · rwa [Function.comp_apply, e]
    · exact h6 e

/-- A chart of a piece may be changed inside the pair of pants. -/
theorem isPiece_of_eqOn {ψ χ : ℂ ≃ₜ ℂ} {W c : Set ℂ} {p : ℂ} (h : IsPiece ψ W c p)
    (ho : ∀ z, IsOrientationPreservingAt χ z) (he : EqOn χ ψ (openHoledDisc 2 pantsHoles)ᶜ) :
    IsPiece χ W c p := by
  have himg : χ '' openHoledDisc 2 pantsHoles = W := by
    rw [← image_open h, ← compl_inj_iff, ← image_compl_eq χ.bijective,
      ← image_compl_eq ψ.bijective]
    exact image_congr he
  have hC : ∀ C ∈ circles 2 pantsHoles, C ⊆ (openHoledDisc 2 pantsHoles)ᶜ := by
    rw [circles_pants]
    rintro C (rfl | rfl | rfl) z hz h <;> rw [mem_openHoledDisc_pants] at h <;>
      simp only [mem_sphere_iff_norm, sub_zero, sub_neg_eq_add] at hz <;>
      linarith [h.1, h.2.1, h.2.2]
  have hV : vertices 2 pantsHoles ⊆ (openHoledDisc 2 pantsHoles)ᶜ :=
    fun z hz h => (PantsModel.vertices_subset hz).2 (PantsModel.inner_eq ▸ h)
  obtain ⟨v, hv, hvp⟩ := h.2.2.2.2
  refine ⟨ho, fun z => ?_, fun C h' => ?_, fun z hz => ?_, v, hv, by rw [he (hV hv), hvp]⟩
  · rw [← himg, χ.injective.mem_set_image]
  · rw [image_congr fun z hz => he (hC C h' hz)]
    exact h.2.2.1 C h'
  · rw [he (hV hz)]
    exact h.2.2.2.1 hz

/-- The standard seams of the sphere with four holes come from the standard seams of the pair of
pants, by charts of the two sides of the cut which keep the upper half plane. -/
theorem exists_pieces_fusion : ∃ χ χ' : ℂ ≃ₜ ℂ,
    IsPiece χ innerPiece fusionCurve fusionPoint ∧ IsPiece χ' outerPiece fusionCurve fusionPoint ∧
      (∀ z : ℂ, 0 < z.im → 0 < (χ z).im ∧ 0 < (χ' z).im) ∧
      (fun s => χ '' s) '' standardSeams ∪ (fun s => χ' '' s) '' standardSeams = fusionSeams := by
  obtain ⟨χ, hor, -, hup, hl, hr, ho, hs⟩ := BordismPresentation.GenusZero.exists_fusionChart
  refine ⟨innerChart, χ, isPiece_inner, isPiece_of_eqOn isPiece_outer hor fun z hz => ?_,
    fun z hz => ⟨by simpa [innerChart] using hz, hup z hz⟩, ?_⟩
  · rw [mem_compl_iff, mem_openHoledDisc_pants, not_and_or, not_and_or, not_lt, not_lt,
      not_lt] at hz
    rcases hz with h | h | h
    · rw [ho z h, outerChart_outer h]
    · rw [hl z h, outerChart_left h]
    · rw [hr z h, outerChart_right h]
  · rw [fusionSeams_eq, hs, outerSeams, image_image (fun s => outerChart '' s)]
    simp [image_image]

/-- The mirror images of such charts. -/
theorem exists_pieces_mirror : ∃ χ χ' : ℂ ≃ₜ ℂ,
    IsPiece χ (mirror '' innerPiece) (mirror '' fusionCurve) (mirror fusionPoint) ∧
      IsPiece χ' (mirror '' outerPiece) (mirror '' fusionCurve) (mirror fusionPoint) ∧
      (∀ z : ℂ, 0 < z.im → 0 < (χ z).im ∧ 0 < (χ' z).im) ∧
      (fun s => χ '' s) '' standardSeams ∪ (fun s => χ' '' s) '' standardSeams =
        (fun s => mirror '' s) '' fusionSeams := by
  obtain ⟨χ, χ', h, h', hup, hs⟩ := exists_pieces_fusion
  have him : ∀ z : ℂ, (mirror z).im = z.im := fun z => by simp [mirror]
  have hstd : (fun s => mirror '' s) '' standardSeams = standardSeams := by
    have e : ∀ p q : ℂ, mirror '' segment ℝ p q = segment ℝ (mirror p) (mirror q) := fun p q =>
      image_segment ℝ ((mirrorEquiv : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ).toAffineMap p q
    simp only [standardSeams, image_insert_eq, image_singleton, e, mirror_leftPoint,
      mirror_rightPoint, mirror_outerPoint]
    rw [segment_symm ℝ rightPoint leftPoint, pair_comm]
  have hc : ∀ χ : ℂ ≃ₜ ℂ, (fun s => ((mirrorHomeo.trans χ).trans mirrorHomeo) '' s) ''
      standardSeams = (fun s => mirror '' s) '' ((fun s => χ '' s) '' standardSeams) := fun χ => by
    conv_rhs => rw [← hstd, image_image, image_image]
    exact image_congr fun s _ => by
      rw [← image_comp, ← image_comp]
      rfl
  refine ⟨_, _, isPiece_mirror h, isPiece_mirror h', fun z hz => ?_, by
    rw [hc, hc, ← image_union, hs]⟩
  have h := hup (mirror z) ((him z).symm ▸ hz)
  exact ⟨(him _).symm ▸ h.1, (him _).symm ▸ h.2⟩

/-- The two pairs of pants on the sides of the cut around two neighbouring holes have charts which
keep the upper half plane. -/
theorem exists_pieces {b : ℂ} (hb : b = -1 ∨ b = 1) :
    ∃ (W W' : Set ℂ) (χ χ' : ℂ ≃ₜ ℂ), IsCut (sphere b 2) (b - 2 * Complex.I) W W' ∧
      IsPiece χ W (sphere b 2) (b - 2 * Complex.I) ∧
      IsPiece χ' W' (sphere b 2) (b - 2 * Complex.I) ∧
      ∀ z : ℂ, 0 < z.im → 0 < (χ z).im ∧ 0 < (χ' z).im := by
  rcases hb with rfl | rfl
  · obtain ⟨χ, χ', h, h', hup, -⟩ := exists_pieces_fusion
    exact ⟨_, _, χ, χ', isCut_fusion, h, h', hup⟩
  · have hc : mirror '' fusionCurve = sphere 1 2 := by
      rw [fusionCurve, mirror_image_sphere]
      simp [mirror]
    have hp : mirror fusionPoint = 1 - 2 * Complex.I := by
      apply Complex.ext <;> simp [mirror, fusionPoint]
    obtain ⟨χ, χ', h, h', hup, -⟩ := exists_pieces_mirror
    exact ⟨_, _, χ, χ', hc ▸ hp ▸ isCut_mirror, hc ▸ hp ▸ h, hc ▸ hp ▸ h', hup⟩

end FurtherNotions.SeamMoves
