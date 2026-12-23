import Canon.Bridge.Proofs.Knot.Movie.SaddleSquare
import Canon.Bridge.Proofs.Knot.Movie.SaddleStepShape
import Canon.Bridge.Proofs.Knot.Movie.SquarePlaces

/-!
# The shape of the saddle of a step between frames

In coordinates of the square the cobordism of a saddle step has the shape of a saddle, upright
near its ends. Every free loop of either frame has a point off the square, and at most two places
of either frame are over it.

## Main results

* `Knot.IsSaddleStep.exists_saddleShape`.
-/

noncomputable section

open scoped Manifold
open Set Diagram Canon

namespace Knot

variable {X Y : Σ P : PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

/-- The cobordism of a saddle step has the shape of a saddle over a parallelogram, over which each
frame has at most two places and no component lies wholly. -/
theorem IsSaddleStep.exists_saddleShape (hs : IsSaddleStep F G E s) :
    ∃ (e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ) (h τ σ : ℝ) (γ : ℝ → ℝ → ℝ),
      E.toSlab.IsSaddleShape e h τ σ γ ∧ E.toSlab.IsUprightNearEnds ∧
      (∀ i, ∃ t, F.link.toPeriodOne.shadow i t ∉ e.symm ⁻¹' profileSquare) ∧
      (∀ i, ∃ t, G.link.toPeriodOne.shadow i t ∉ e.symm ⁻¹' profileSquare) ∧
      (∃ R : Finset ((Fin X.1.numCrossings × Fin 4) ⊕ Fin X.1.loops),
        R.card ≤ 2 ∧ ∀ p, F.toDrawing.MeetsOver (e.symm ⁻¹' profileSquare) p →
          ∃ r ∈ R, (X.1.toLinkDiagram X.2).SamePlace r p) ∧
      ∃ R : Finset ((Fin Y.1.numCrossings × Fin 4) ⊕ Fin Y.1.loops),
        R.card ≤ 2 ∧ ∀ p, G.toDrawing.MeetsOver (e.symm ⁻¹' profileSquare) p →
          ∃ r ∈ R, (Y.1.toLinkDiagram Y.2).SamePlace r p := by
  obtain ⟨e, h, τ, σ, γ, hS⟩ := hs.exists_isSaddleShape
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  obtain ⟨hτ0, hτ1⟩ := hS.time_mem
  have hzero : ∀ x, x ∈ F.link.toPeriodOne.image ↔ (x, (0 : ℝ)) ∈ E.toSlab.carrier := fun x =>
    (Set.ext_iff.1 E.toSlab.slice_zero.1 x).symm
  have hone : ∀ x, x ∈ G.link.toPeriodOne.image ↔ (x, (1 : ℝ)) ∈ E.toSlab.carrier := fun x =>
    (Set.ext_iff.1 E.toSlab.slice_one.1 x).symm
  refine ⟨e, h, τ, σ, γ, hS, E.isUprightNearEnds_toSlab,
    hS.exists_notMem_square h0 hτ0.ne hzero, hS.exists_notMem_square h1 hτ1.ne' hone, ?_, ?_⟩
  · exact hS.exists_two_places (left_mem_Icc.2 zero_le_one) hτ0.ne
      hzero F.toDrawing
  · exact hS.exists_two_places (right_mem_Icc.2 zero_le_one) hτ1.ne'
      hone G.toDrawing

end Knot

end
