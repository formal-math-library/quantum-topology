/-
The rotation of the pair of pants and its seams.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.PantsRotation
import Canon.Lemmas.BordismPresentation.GenusZero.Planar.Piece
import Canon.Lemmas.AdditionalLemmas.Lego.TorusArcs

/-!
# The rotation of the pair of pants on paths

A symmetry of the standard pair of pants turns the three circles into each other, and the three
seams too.

## Main results

* `AdditionalLemmas.Lego.exists_rotationMap`: the symmetry, and what it does to the seams.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Surface Surface.Planar
open BordismPresentation BordismPresentation.GenusZero
open StableMappingClass (mapClass)
open Path.Homotopic.Quotient (mk)

noncomputable section

namespace AdditionalLemmas.Lego

open PantsPaths hiding arc

/-- Standard seams are determined by their ends. -/
theorem eq_seam_of_mem {s : Set ℂ} (hs : s ∈ standardSeams) :
    (outerPoint ∈ s → rightPoint ∈ s → s = segment ℝ rightPoint outerPoint) ∧
      (leftPoint ∈ s → rightPoint ∈ s → s = segment ℝ leftPoint rightPoint) := by
  have h1 : outerPoint ∉ segment ℝ leftPoint rightPoint := fun h => by
    have : -1 ≤ outerPoint.im := (convex_halfSpace_im_ge (-1)).segment_subset
      (by simp [leftPoint]; norm_num) (by simp [rightPoint]; norm_num) h
    norm_num [outerPoint] at this
  have h2 : rightPoint ∉ segment ℝ leftPoint outerPoint := fun h => by
    have : rightPoint.re ≤ 0 := (convex_halfSpace_re_le 0).segment_subset
      (by simp [leftPoint]) (by simp [outerPoint]) h
    norm_num [rightPoint] at this
  have h3 : leftPoint ∉ segment ℝ rightPoint outerPoint := fun h => by
    have : 0 ≤ leftPoint.re := (convex_halfSpace_re_ge 0).segment_subset
      (by simp [rightPoint]) (by simp [outerPoint]) h
    norm_num [leftPoint] at this
  rcases hs with rfl | rfl | rfl
  · exact ⟨fun h => absurd h h1, fun _ _ => rfl⟩
  · exact ⟨fun _ h => absurd h h2, fun _ h => absurd h h2⟩
  · exact ⟨fun _ _ => rfl, fun h => absurd h h3⟩

/-- Points of a straight seam. -/
theorem exists_seam_eq {p q : closedPants} (h : IsPantsArc (segment ℝ (p : ℂ) q) p q)
    {z : closedPants} (hz : (z : ℂ) ∈ segment ℝ (p : ℂ) q) : z ∈ range (PantsPaths.seam h) := by
  rw [← Path.range_segment] at hz
  obtain ⟨t, ht⟩ := hz
  refine ⟨t, Subtype.ext ?_⟩
  rw [seam_apply, ← ht]
  simp [AffineMap.lineMap_apply]
  ring

theorem seam_mem {p q : closedPants} (h : IsPantsArc (segment ℝ (p : ℂ) q) p q) (t : I) :
    (PantsPaths.seam h t : ℂ) ∈ segment ℝ (p : ℂ) q := by
  rw [seam_apply]
  exact ⟨1 - t, t, by linarith [t.2.2], t.2.1, by ring, by simp⟩

theorem injective_seam {p q : closedPants} (h : IsPantsArc (segment ℝ (p : ℂ) q) p q) :
    Injective (PantsPaths.seam h) := by
  have hpq : (q : ℂ) - p ≠ 0 := sub_ne_zero.2 fun e => by
    obtain ⟨γ, hγ, -, h0, h1, -⟩ := h
    exact zero_ne_one (hγ.injective (h0.trans (e.symm.trans h1.symm)))
  intro s t hst
  have := congrArg Subtype.val hst
  rw [seam_apply, seam_apply] at this
  refine Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ hpq ?_))
  push_cast at this
  linear_combination this

/-- A map which carries one seam into another. -/
theorem mapClass_seam {R : C(closedPants, closedPants)} {p q p' q' : closedPants}
    (h : IsPantsArc (segment ℝ (p : ℂ) q) p q) (h' : IsPantsArc (segment ℝ (p' : ℂ) q') p' q')
    (hR : ∀ z : closedPants, (z : ℂ) ∈ segment ℝ (p : ℂ) q → (R z : ℂ) ∈ segment ℝ (p' : ℂ) q') :
    (∀ (hp : R p = p') (hq : R q = q'), mapClass R hp hq (mk (PantsPaths.seam h)) =
        mk (PantsPaths.seam h')) ∧
      ∀ (hp : R p = q') (hq : R q = p'), mapClass R hp hq (mk (PantsPaths.seam h)) =
        (mk (PantsPaths.seam h')).symm := by
  constructor
  · exact mapClass_eq_of_mem_range (injective_seam h') fun t =>
      exists_seam_eq h' (hR _ (seam_mem h t))
  · rw [← Path.Homotopic.Quotient.mk_symm]
    refine mapClass_eq_of_mem_range (fun s t e =>
      unitInterval.symm_bijective.injective (injective_seam h' e)) fun t => ?_
    rw [Path.symm_range]
    exact exists_seam_eq h' (hR _ (seam_mem h t))

/-- **The rotation of the pair of pants** as a map, and what it does to the seams. -/
theorem exists_rotationMap : ∃ (ρ : ℂ → ℂ) (R : C(closedPants, closedPants)) (hl : R left = outer)
    (hr : R right = left) (ho : R outer = right), (∀ z, (R z : ℂ) = ρ z) ∧
      mapClass R hl ho (mk leftOuter) = (mk rightOuter).symm ∧
      mapClass R hr ho (mk rightOuter) = mk leftRight ∧
      ρ '' Metric.sphere 0 2 = Metric.sphere 1 (1 / 2) ∧
      ρ '' Metric.sphere 1 (1 / 2) = Metric.sphere (-1) (1 / 2) ∧
      ρ '' Metric.sphere (-1) (1 / 2) = Metric.sphere 0 2 ∧
      ∀ {M : Marking OneHoledTorus.eSurface} {φ : ℂ → OneHoledTorus.Body},
        M.IsStandardChart φ → M.IsStandardChart (φ ∘ ρ) := by
  obtain ⟨ρ, hc, hb, hbo, ho, h0, h1, h2, v0, v1, v2, hs⟩ := exists_pantsRotation
  refine ⟨ρ, ⟨hb.mapsTo.restrict, hc.mapsToRestrict hb.mapsTo⟩, Subtype.ext v2, Subtype.ext v1,
    Subtype.ext v0, fun z => rfl, ?_, ?_, h0, h1, h2, ?_⟩
  · have hmem := hs.subset (mem_image_of_mem _ (.inr (.inl rfl) :
      segment ℝ leftPoint outerPoint ∈ standardSeams))
    have he := (eq_seam_of_mem hmem).1 ⟨_, left_mem_segment ℝ _ _, v2⟩
      ⟨_, right_mem_segment ℝ _ _, v0⟩
    exact (mapClass_seam _ isPantsArc_rightOuter
      fun z hz => he.subset (mem_image_of_mem ρ hz)).2 _ _
  · have hmem := hs.subset (mem_image_of_mem _ (.inr (.inr rfl) :
      segment ℝ rightPoint outerPoint ∈ standardSeams))
    have he := (eq_seam_of_mem hmem).2 ⟨_, left_mem_segment ℝ _ _, v1⟩
      ⟨_, right_mem_segment ℝ _ _, v0⟩
    exact (mapClass_seam _ isPantsArc_leftRight fun z hz => he.subset (mem_image_of_mem ρ hz)).1 _ _
  · have hC : ∀ C ∈ circles 2 pantsHoles, ρ '' C ∈ circles 2 pantsHoles := fun C hC => by
      rcases mem_pantsCircles.1 hC with rfl | rfl | rfl
      · exact h0 ▸ mem_pantsCircles.2 (Or.inr (Or.inr rfl))
      · exact h2 ▸ mem_pantsCircles.2 (Or.inl rfl)
      · exact h1 ▸ mem_pantsCircles.2 (Or.inr (Or.inl rfl))
    have hv : MapsTo ρ (vertices 2 pantsHoles) (vertices 2 pantsHoles) := by
      rw [PantsModel.vertices_eq]
      rintro z (rfl | rfl | rfl) <;> simp [v0, v1, v2]
    intro M φ hφ
    exact isStandardChart_comp_symmetry hφ hc hb hbo ho hC hv hs

end AdditionalLemmas.Lego
