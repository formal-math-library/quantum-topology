/-
Two unit intervals glued to the unit interval.
-/
import Canon.FieldTheory.BVBFV.BoundaryGluing
import Canon.Lemmas.FieldTheory.BVBFV.IntervalHalves
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Two unit intervals glued to the unit interval

The first piece becomes the half below `1/2`, the second the half above.  The seam is a positive
point: it is the right end of the first piece and the left end of the second.
-/

open Set Function Topology Module Manifold
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.IntervalModel

/-- The unit interval, a manifold of dimension `0 + 1`. -/
local instance : ChartedSpace (EuclideanHalfSpace (0 + 1)) unitInterval :=
  instIccChartedSpace 0 1

local instance : IsManifold (𝓡∂ (0 + 1)) ∞ unitInterval :=
  instIsManifoldIcc 0 1

/-- Two unit intervals glued to the unit interval, with the right end of the first in the
`B`-representation and the left end of the second in the `A`-representation. -/
def halves (s₁ s₂ : Set Ends) (h₁ : Sum.inr 0 ∉ s₁) (h₂ : Sum.inl 0 ∈ s₂) :
    BoundaryGluing (interval s₁) (interval s₂) (interval (gluedPart s₁ s₂)) where
  S := EuclideanSpace ℝ (Fin 0)
  seamOrientation := Manifold.Orientation.euclidean 0
  seam₁ := Sum.inr
  seam₁_spec := ⟨ContMDiff.inr, IsEmbedding.inr, Manifold.Orientation.preserves_inr _ _,
    isClopen_range_inr, by rintro _ ⟨u, rfl⟩; rwa [Subsingleton.elim u 0]⟩
  seam₂ := Sum.inl
  seam₂_spec := ⟨ContMDiff.inl, IsEmbedding.inl, by
      have h := Manifold.Orientation.preserves_inl (Manifold.Orientation.euclidean 0)
        (-Manifold.Orientation.euclidean 0)
      intro x
      obtain ⟨A, hA, hA'⟩ := h x
      exact ⟨A, hA, hA'.trans (neg_neg _).symm⟩,
    isClopen_range_inl, by rintro _ ⟨u, rfl⟩; rwa [Subsingleton.elim u 0]⟩
  seam := fun _ => middle
  fold := Sum.elim lower upper
  isCutAlong := isCutAlong_halves
  preserves_fold := (Manifold.Orientation.preserves_sum_iff _ _ _ _).2
    ⟨preserves_halfMap 0 ⟨le_rfl, by norm_num⟩, preserves_halfMap (1 / 2) ⟨by norm_num, le_rfl⟩⟩
  outer := outerEnds
  outer_spec := by
    refine ⟨(ContMDiff.inl (M := Ends) (M' := Ends)).comp (ContMDiff.inl
      (M := EuclideanSpace ℝ (Fin 0)) (M' := EuclideanSpace ℝ (Fin 0))) |>.sumElim
      ((ContMDiff.inr (M := Ends) (M' := Ends)).comp (ContMDiff.inr
        (M := EuclideanSpace ℝ (Fin 0)) (M' := EuclideanSpace ℝ (Fin 0)))), ?_, ?_, ?_, rfl⟩
    · rintro (u | u) (v | v) h
      all_goals first
        | exact congrArg _ (Subsingleton.elim u v)
        | exact absurd h (by simp [outerEnds])
    · ext x
      constructor
      · rintro ⟨u | u, rfl⟩
        · exact Or.inl ⟨Sum.inl u, fun ⟨_, h⟩ => (nomatch h), rfl⟩
        · exact Or.inr ⟨Sum.inr u, fun ⟨_, h⟩ => (nomatch h), rfl⟩
      · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩) <;> rcases e with u | u
        · exact ⟨Sum.inl u, rfl⟩
        · exact absurd ⟨u, rfl⟩ he
        · exact absurd ⟨u, rfl⟩ he
        · exact ⟨Sum.inr u, rfl⟩
    · rintro (u | u)
      · exact lower_zero.symm
      · exact upper_one.symm

end BVBFV.IntervalModel

end
