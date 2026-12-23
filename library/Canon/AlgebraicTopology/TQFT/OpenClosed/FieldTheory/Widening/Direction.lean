import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory
import Canon.Lemmas.Skein.BoundarySegment

/-!
The direction of a piece of the boundary of an oriented surface is determined by the piece, for
the tests of open-closed topological field theories.

* `OpenClosedTopologicalFieldTheory.HasDirection.false_of_true_of_false`: no piece runs both
  along the boundary orientation and against it.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace OpenClosedTopologicalFieldTheory

open OpenClosedBorderedSurface Skein Skein.HalfPlaneBoundary

/-- No piece runs along the boundary both in the direction of the boundary orientation and
against it. -/
theorem HasDirection.false_of_true_of_false {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 2) W} {p : Piece W} (h : HasDirection o true p)
    (h' : HasDirection o false p) : False := by
  rcases p with ⟨P, δ | ⟨x, y⟩⟩
  · have e1 : δ = true := h
    have e2 : δ = false := h'
    rw [e1] at e2
    exact Bool.noConfusion e2
  · obtain ⟨ψ, hψ, hr, h0, h1⟩ := h
    obtain ⟨ψ', hψ', hr', h0', -⟩ := h'
    have key := (BoundaryDirection.eq_of_range_eq hψ hψ' (hr.trans hr'.symm)).1
    have hxy : x = y := (h0.symm.trans key).trans h0'
    have hinj : bpt 0 = bpt (-1) := by
      refine hψ.2.2.1 (bpt_mem_standardHalfDisc (by norm_num))
        (bpt_mem_standardHalfDisc (by norm_num)) ?_
      exact (h0.trans hxy).trans h1.symm
    have h2 : (bpt 0).1 1 = (bpt (-1)).1 1 := by rw [hinj]
    rw [bpt_val_one, bpt_val_one] at h2
    norm_num at h2

/-- The direction of a piece is determined by the piece. -/
theorem HasDirection.eq {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanHalfSpace 2) W] [IsManifold (𝓡∂ 2) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 2) W} {p : Piece W} {ε ε' : Bool} (h : HasDirection o ε p)
    (h' : HasDirection o ε' p) : ε = ε' := by
  cases ε <;> cases ε'
  · rfl
  · exact (HasDirection.false_of_true_of_false h' h).elim
  · exact (HasDirection.false_of_true_of_false h h').elim
  · rfl

end OpenClosedTopologicalFieldTheory

end
