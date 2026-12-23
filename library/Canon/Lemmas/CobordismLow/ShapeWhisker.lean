import Canon.CobordismLow.Framed.DisjointUnion
import Canon.CobordismLow.Framed.Whiskering
import Canon.Lemmas.CobordismLow.Padding
import Canon.Lemmas.CobordismLow.Profiles

/-!
# Shape cylinders under whiskering and disjoint union

The cylinder between two bordisms with one surface stays of this kind when a bordism is put
before it, when a sheet is put after it, and in disjoint unions.

## Main results

* `CobordismLow.FramedTwoBordism.isWhiskerLeft_shape`: whiskering a shape cylinder on the left.
* `CobordismLow.FramedTwoBordism.isWhiskerRight_shape`: whiskering a shape cylinder on the right
  by a sheet.
* `CobordismLow.FramedTwoBordism.shape_disjUnion`: unions of shape cylinders.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

open FramedSurface

variable {W X X' Y Y' Z : FramedPoints}

namespace FramedBordism

/-- A composite sees only the surface of its second factor. -/
theorem toSurface_comp_congr (A : FramedBordism W X) {M M' : FramedBordism X Y}
    (h : M.toSurface = M'.toSurface) : (A.comp M).toSurface = (A.comp M').toSurface :=
  eq_of_agreeOn_univ fun q _ ↦ by
    rcases le_or_gt q.2.1 A.length with hq | hq
    · exact ((A.agreeOn_comp_of_le M).trans (A.agreeOn_comp_of_le M').symm) q hq
    · exact ((h ▸ A.agreeOn_comp_of_gt M).trans (A.agreeOn_comp_of_gt M').symm) q hq

/-- Following a bordism by a sheet does not change its surface. -/
theorem toSurface_comp_sheet (M : FramedBordism X Y) {C : FramedBordism Y Y}
    (hC : C.toSurface = Y.sheet) : (M.comp C).toSurface = M.toSurface := by
  have h : (M.comp C).toSurface = (M.comp (FramedBordism.id Y)).toSurface :=
    M.toSurface_comp_congr hC
  rw [h, M.comp_id]

/-- Bordisms with one surface have one union of surfaces with another such pair. -/
theorem toSurface_disjUnion_congr {M M' : FramedBordism X Y} {N N' : FramedBordism X' Y'}
    (h : M.toSurface = M'.toSurface) (h' : N.toSurface = N'.toSurface) :
    (M.disjUnion N).toSurface = (M'.disjUnion N').toSurface :=
  congrArg₂ FramedSurface.disjUnion h h'

end FramedBordism

namespace FramedTwoBordism

open FramedBordism

variable {M M' : FramedBordism X Y}

/-- A shape cylinder whiskered on the left is the shape cylinder of the composites. -/
theorem isWhiskerLeft_shape (A : FramedBordism W X) (h : M.toSurface = M'.toSurface) :
    IsWhiskerLeft A (shape M M' h)
      (shape (A.comp M) (A.comp M') (A.toSurface_comp_congr h)) :=
  A.exists_agreeOn_comp M

/-- A shape cylinder whiskered on the right by a sheet is the shape cylinder of the
composites. -/
theorem isWhiskerRight_shape {C : FramedBordism Y Y} (hC : C.toSurface = Y.sheet)
    (h : M.toSurface = M'.toSurface) :
    IsWhiskerRight (shape M M' h) C (shape (M.comp C) (M'.comp C)
      ((M.toSurface_comp_sheet hC).trans (h.trans (M'.toSurface_comp_sheet hC).symm))) := by
  obtain ⟨δ, hδ, -, hY⟩ := M.exists_collar
  obtain ⟨δ', hδ', -, hY'⟩ := M'.exists_collar
  obtain ⟨c, hc, hcl, hcr, -, -, -, hcb⟩ := exists_profile (L := M.length) (L' := M'.length)
    (le_refl (0 : ℝ)) (le_max_left _ _) (le_max_right _ _)
  set η := min δ δ'
  have hright : AgreeOn (rightOfCurve fun s ↦ c s - η) M.toSurface Y.sheet := fun q hq ↦ by
    have hq' : c q.1 - η < q.2.1 := hq
    rcases min_choice M.length M'.length with e | e
    · exact hY q (show M.length - δ < q.2.1 by linarith [(hcb q.1).1, min_le_left δ δ'])
    · exact h ▸ hY' q (show M'.length - δ' < q.2.1 by linarith [(hcb q.1).1, min_le_right δ δ'])
  refine ⟨c, fun _ ↦ 0, η, lt_min hδ hδ', ⟨hc, fun s ↦ (le_min M.length_nonneg
    M'.length_nonneg).trans (hcb s).1, 1, fun s hs ↦ hcl s (by linarith),
    fun s hs ↦ hcr s (by linarith)⟩, contDiff_const, fun _ _ ↦ rfl, hright, ?_, fun q hq ↦ ?_⟩
  · change AgreeOn _ (M.comp C).toSurface M.toSurface
    rw [M.toSurface_comp_sheet hC]
    exact .refl _ _
  · change (q ∈ (M.comp C).toSurface.carrier ↔ _) ∧ (M.comp C).toSurface.frame q = _
    rw [M.toSurface_comp_sheet hC]
    refine ⟨(hright q hq).1.trans ?_, (hright q hq).2.trans ?_⟩
    · rw [hC]
      exact Iff.rfl
    · funext i
      simp [shearFrame, hC, unshear, FramedPoints.sheet]

/-- A disjoint union of shape cylinders is the shape cylinder of the unions. -/
theorem shape_disjUnion {N N' : FramedBordism X' Y'} (h : M.toSurface = M'.toSurface)
    (h' : N.toSurface = N'.toSurface) :
    (shape M M' h).disjUnion (shape N N' h') =
      shape (M.disjUnion N) (M'.disjUnion N') (toSurface_disjUnion_congr h h') :=
  FramedTwoBordism.ext rfl

end FramedTwoBordism

end CobordismLow
