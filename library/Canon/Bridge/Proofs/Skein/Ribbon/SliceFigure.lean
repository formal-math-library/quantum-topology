import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureCouponNest
import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureMoves
import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureTurn

/-!
# Straight slices move to the figures of their expressions

Each straight slice can be moved in its slab until it shows the figure of its expression: this is
proved for each kind of elementary tangle, and gathered here.

## Main results

* `RibbonSkein.OtherBridge.exists_showsFigure_slice`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation SlicedTangle)
open Canon.Skein (IsPositiveEmbedding columnBox)
open RibbonDiagramB.OtherBridge (sliceExpression)

universe u v w

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Canon.RibbonCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {a b : ℝ}
  {x : SlicedTangle.Slice V (CouponColour V)}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}

/-- **A straight slice is moved to the figure of its expression.** -/
theorem exists_showsFigure_slice (hab : a < b) (hφ : IsPositiveEmbedding o φ)
    (hT : IsStraightSlice φ T x a b) (hc : CouponsShown φ T (columnBox a b)) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ ShowsFigure φ a b T' (sliceExpression x).figure := by
  rcases hx : x.gen with ⟨p, q, f⟩ | ⟨k, _ | _⟩ | ⟨k, _ | _⟩ | box
  · exact exists_showsFigure_crossing hab hx hφ hT hc
  · exact exists_showsFigure_cupTurn hab hx hφ hT hc
  · exact exists_showsFigure_cup hab hx hφ hT hc
  · exact exists_showsFigure_cap hab hx hφ hT hc
  · exact exists_showsFigure_capTurn hab hx hφ hT hc
  · exact exists_showsFigure_couponSlice hab hx hφ hT hc

end RibbonSkein.OtherBridge
