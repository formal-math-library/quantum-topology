/-
The figure of a drawing without ends is the image of the figure of its diagram.
-/
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.RibbonGraph.SpaceDrawing

/-!
# The figure of a drawing without ends

## Main results

* `DefectTQFT.HandlebodyModel.figure_eq_image`: a drawing without ends lies in the open cube, so
  that its figure is the image of the whole figure of its diagram.
-/

open scoped Manifold
open BordismB CategoryTheory Set RibbonGraphB DGGPR

noncomputable section

universe v u

namespace DefectTQFT.HandlebodyModel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A drawing without ends has the image of its figure as the figure of its graph. -/
theorem figure_eq_image {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
    (T : CobordismGraph W) (hb : T.bottom.pts = ∅) (ht : T.top.pts = ∅)
    {φ : ℝ × ℝ × ℝ → W.carrier} (hφ : ∀ h, T.chart h = φ) :
    T.figure = Figure.image (𝓡∂ (2 + 1)) φ T.diagram.figure := by
  have hsub : T.diagram.support ⊆ openCube := support_subset_openCube_of_pts_eq_empty _ hb ht
  have h1 : ∀ z ∈ T.diagram.figure.1, z.1 ∈ T.diagram.support := fun z hz =>
    (T.diagram.support_eq_figure).symm ▸ Or.inl ⟨z, hz, rfl⟩
  rcases T.nhd.eq_empty_or_nonempty with he | hne
  · have hs : T.diagram.support = ∅ := subset_empty_iff.1 fun p hp =>
      he.le (T.support_subset_nhd ⟨hp, hsub hp⟩)
    have e₁ : T.diagram.figure.1 = ∅ :=
      eq_empty_of_forall_notMem fun z hz => by simpa [hs] using h1 z hz
    have e₂ : T.diagram.figure.2 = ∅ := eq_empty_of_forall_notMem fun w hw => by
      have : w.1 ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩ ∈ T.diagram.support := by
        rw [T.diagram.support_eq_figure]
        exact Or.inr (mem_biUnion hw ⟨_, rfl⟩)
      simp [hs] at this
    have : IsEmpty T.nhd.Nonempty := ⟨fun h => not_nonempty_empty (he ▸ h)⟩
    rw [CobordismGraph.figure, iSup_of_empty]
    refine Prod.ext ?_ ?_
    · simp [Figure.image, e₁]
    · simp [Figure.image, e₂]
  · rw [CobordismGraph.figure, iSup_pos hne, hφ hne]
    exact congrArg (fun F => Figure.image (𝓡∂ (2 + 1)) φ (F, T.diagram.figure.2))
      (sep_eq_self_iff_mem_true.2 fun z hz => hsub (h1 z hz))

end DefectTQFT.HandlebodyModel
