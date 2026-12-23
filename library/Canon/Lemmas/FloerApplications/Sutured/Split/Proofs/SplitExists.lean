/-
Outer stabilisations are split.
-/
import Canon.Lemmas.FloerApplications.Sutured.Split.SplitData
import Canon.Lemmas.FloerApplications.Sutured.Split.Structure

/-!
# Outer stabilisations are split

The stabilised diagram of an outer stabilisation has a diffeomorphic one with a complex structure
that agrees with that of the first diagram outside the ball.  The stabilisation to it is split.

## Main results

* `FarFloer.Sutured.IsOuterStabilisation.exists_isSplitStabilisation`: the split stabilisation.
-/

open scoped Manifold ContDiff
open Set Sutured Sutured.BalancedDiagram

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **Outer stabilisations are split.**  Up to a diffeomorphism of the stabilised diagram, an outer
stabilisation of an admissible diagram is a split one with a relatively compact piece. -/
theorem IsOuterStabilisation.exists_isSplitStabilisation {D D' : BalancedDiagram γ}
    (h : IsOuterStabilisation D D') (hD : D.IsAdmissible) :
    ∃ (D₁ : BalancedDiagram γ) (e : OpenPartialHomeomorph D.Surface D₁.Surface)
      (W : Set D₁.Surface) (σ τ : Option (Fin D.size) ≃ Fin D₁.size) (c : D₁.Surface),
      D'.AreDiffeomorphic D₁ ∧ D₁.IsAdmissible ∧ IsSplitStabilisation D D₁ e W σ τ c ∧
        IsCompact (closure W) := by
  obtain ⟨h', B, hB, hd, hP, a, b, hold, hnew⟩ := h.exists_ball
  obtain ⟨D₁, h₁, hdiff, -, hd₁, hold₁, hnew₁, j, hjs, hjt, hjι, hj, hj', c, φ, hφ⟩ :=
    exists_splitStructure (h := h') hB hd hold hnew
  obtain ⟨e, W, σ, τ, hsplit, hW⟩ := exists_isSplitStabilisation_of_overlap (h := h₁) hB hd₁ hP
    hold₁ hnew₁ hjs hjt hjι hj hj' hφ
  exact ⟨D₁, e, W, σ, τ, c, hdiff,
    IsStabilisation.isAdmissible ⟨h₁, B, hB, hd₁, a, b, hold₁, hnew₁⟩ hD, hsplit, hW⟩

end FarFloer.Sutured

end
