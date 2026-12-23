/-
The edge of a piece of a boundary.
-/
import Canon.Lemmas.BordismPresentation.Signature.Wall.ThickeningPieces
import Mathlib.Order.CompletePartialOrder

/-!
# The edge of a piece of a boundary

A piece of the boundary of a bounding manifold has its edge in the closure of the outside.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace AlgebraicTopology CategoryTheory Bicategory
open BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

/-- A piece of the boundary of a bounding manifold has its edge in the closure of the outside. -/
theorem IsRetractiblePiece.mapsTo_closure_compl {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {P : Type} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
    {F : Type} [TopologicalSpace F] [ChartedSpace H' F] {e : F → P}
    {o : Manifold.Orientation I P} (h : IsRetractiblePiece J I e) (W : Bounding I P o) :
    MapsTo e (J.boundary F) (closure (range e)ᶜ) := fun y hy => by
  have hy' : e y ∈ frontier (range e) := (h.frontier_range W).ge ⟨y, hy, rfl⟩
  rw [frontier_eq_closure_inter_closure] at hy'
  exact hy'.2

end BordismPresentation.Signature
