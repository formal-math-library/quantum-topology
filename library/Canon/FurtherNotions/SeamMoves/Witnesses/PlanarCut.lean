/-
The sphere with four holes has no S-move.
-/
import Canon.Lemmas.FurtherNotions.SeamMoves
import Canon.FurtherNotions.SeamMoves.Witnesses.FourHoles
import Canon.FurtherNotions.SeamMoves.Witnesses.FourHolesCharts

/-!
# No S-move on the sphere with four holes

The cut of a sphere with four holes has different pairs of pants on its two sides, and each of them
has two boundary circles of the surface.  So no S-move starts there.

## Main result

* `FurtherNotions.SeamMoves.not_isSMove_leftCut`
-/

open scoped Manifold
open Metric Set Surface Surface.Planar Surface.FusionWitness FurtherTheory BordismPresentation
open BordismPresentation.Markings (chart_seam eq_connectedComponentIn_of_mem)

noncomputable section

namespace FurtherNotions.SeamMoves

/-- Both pairs of pants of this marking have two marked points of the boundary of the surface. -/
theorem exists_markedPoints {U : Set Sphere4} (hU : IsCutComponent (𝓡∂ 2) leftCut.curves U) :
    ∃ p ∈ eSurface.markedPoints, ∃ q ∈ eSurface.markedPoints, p ≠ q ∧ p ∈ closure U ∧
      q ∈ closure U := by
  obtain ⟨x, hx, hU⟩ := hU
  have hm : ∀ {z}, z ∈ vertices 4 fourHoles →
      z ∈ sphere4.carrier ∧ lift z ∈ eSurface.markedPoints := fun {z} hz => by
    have hc : z ∈ sphere4.carrier := by
      obtain ⟨k, rfl⟩ := vertices_eq ▸ hz
      exact vertex_mem_carrier k
    exact ⟨hc, mem_preimage.2 (by rwa [val_lift hc])⟩
  have key : ∀ {ψ : ℂ ≃ₜ ℂ} {W W' : Set ℂ}, IsCut fusionCurve fusionPoint W W' →
      IsPiece ψ W fusionCurve fusionPoint → (x : ℂ) ∈ W → ∀ {u v : ℂ},
        segment ℝ u v ∈ standardSeams → ψ u ∈ vertices 4 fourHoles → ψ v ∈ vertices 4 fourHoles →
          ψ u ≠ ψ v → ∃ p ∈ eSurface.markedPoints, ∃ q ∈ eSurface.markedPoints, p ≠ q ∧
            p ∈ closure U ∧ q ∈ closure U := by
    intro ψ W W' hc h hxW u v huv hu hv hne
    have hφ := isPieceChart hc h
    have hxφ : x ∈ (lift ∘ ψ) '' openHoledDisc 2 pantsHoles := by
      rwa [image_comp, image_open h, lift_image (subset_carrier hc)]
    have hs := (chart_seam hφ ((eq_connectedComponentIn_of_mem hφ.2.2.1 hxφ).trans hU.symm)
      isPantsSeams_standardSeams huv).2.1.trans (closure_mono inter_subset_right)
    exact ⟨_, (hm hu).2, _, (hm hv).2, fun e => hne (injOn_lift (hm hu).1 (hm hv).1 e),
      hs (mem_image_of_mem _ (left_mem_segment ℝ u v)),
      hs (mem_image_of_mem _ (right_mem_segment ℝ u v))⟩
  have hx' : x ∈ Subtype.val ⁻¹' (innerPiece ∪ outerPiece) := by
    rw [← inner_diff_fusionCurve, ← cut_complement fusionCurve_subset_inner]
    exact hx
  have hl : innerChart leftPoint = -2 - Complex.I / 2 := by
    rw [innerChart, Homeomorph.coe_addRight, leftPoint]
    ring
  have hr : innerChart rightPoint = -Complex.I / 2 := by
    rw [innerChart, Homeomorph.coe_addRight, rightPoint]
    ring
  rcases hx' with hx' | hx'
  · refine key isCut_fusion isPiece_inner hx' (u := leftPoint) (v := rightPoint)
      (by simp [standardSeams]) ?_ ?_ (innerChart.injective.ne ?_)
    · simp [vertices_four, hl]
    · simp [vertices_four, hr]
    · intro h
      have := congrArg Complex.re h
      norm_num [leftPoint, rightPoint] at this
  · refine key (isCut_symm isCut_fusion) isPiece_outer hx' (u := rightPoint) (v := outerPoint)
      (by simp [standardSeams]) ?_ ?_ (outerChart.injective.ne ?_)
    · simp [vertices_four, outerChart_rightPoint]
    · simp [vertices_four, outerChart_outerPoint]
    · exact fun h => by simpa [outerPoint, rightPoint] using congrArg Complex.re h

/-- **There is no S-move** from the marking with the cut around the first two holes. -/
theorem not_isSMove_leftCut (M : FurtherTheory.Marking eSurface IsStraightTriangle) :
    ¬ IsSMove leftCut M := by
  rintro ⟨c, hc, -, -, φ, -, ⟨hφ, -⟩, hl, hr, -⟩
  have hcl := image_circle_eq hφ hc (.inr ⟨-1, by simp [pantsHoles], rfl⟩) (z := leftPoint)
    (by simp [leftPoint, sub_eq_add_neg, add_comm (-1 : ℂ)]) hl
  have hcr := image_circle_eq hφ hc (.inr ⟨1, by simp [pantsHoles], rfl⟩) (z := rightPoint)
    (by simp [rightPoint]) hr
  obtain ⟨p, hp, q, hq, hpq, hpU, hqU⟩ := exists_markedPoints hφ.2.2.1
  -- both lie on the outer circle, which is one boundary circle
  have hoff : ∀ {p}, p ∈ eSurface.markedPoints → ∀ c ∈ leftCut.curves, p ∉ c := fun hp c hc hpc =>
    disjoint_left.1 (leftCut.disjoint_boundary c hc) hpc (eSurface.markedPoints_subset hp)
  have key : ∀ {p}, p ∈ eSurface.markedPoints → p ∈ closure (φ '' openHoledDisc 2 pantsHoles) →
      p ∈ φ '' sphere 0 2 := by
    intro p hp hpU
    obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono (openHoledDisc_subset _ _))
      ((isCompact_holedDisc _ _).image_of_continuousOn hφ.1).isClosed hpU
    rcases Markings.mem_openHoledDisc_or_mem_circle hz with hz | ⟨C, hC, hz⟩
    · exact absurd (eSurface.markedPoints_subset hp)
        (Markings.mem_region.1 (Markings.subset_region hφ.2.2.1 (mem_image_of_mem φ hz))).1
    · rw [circles_pants] at hC
      rcases hC with rfl | rfl | rfl
      · exact mem_image_of_mem φ hz
      · exact absurd (hcl ▸ mem_image_of_mem φ hz) (hoff hp c hc)
      · exact absurd (hcr ▸ mem_image_of_mem φ hz) (hoff hp c hc)
  have hB := (hφ.2.2.2.2.1 _ (mem_insert _ _)).2.resolve_left fun h => hoff hp _ h (key hp hpU)
  exact hpq (eq_of_marked hB hp (key hp hpU) hq (key hq hqU))

end FurtherNotions.SeamMoves
