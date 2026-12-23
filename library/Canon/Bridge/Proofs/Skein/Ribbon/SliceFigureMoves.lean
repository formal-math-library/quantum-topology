import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureArcs
import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureCrossing
import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove

/-!
# Moving a straight slice to its figure

A middle part without coupons that has the cores of the figure gives arcs to which a straight slice
can be moved, and the moved graph shows the figure. Crossings, and cups and caps directed against
their arcs, have such middle parts. So does a plain arc of either direction between its slides.

## Main results

* `RibbonSkein.OtherBridge.IsMiddle.exists_showsFigure`.
* `RibbonSkein.OtherBridge.exists_showsFigure_crossing`, `exists_showsFigure_cup`,
  `exists_showsFigure_cap`, `exists_showsFigure_plainCup`, `exists_showsFigure_plainCap`.
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation SlicedTangle)
open Canon.Skein (IsPositiveEmbedding columnBox)
open RibbonDiagramB.OtherBridge (sliceExpression nestPair)
open RibbonGraphB (squeeze)

universe u v w

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Canon.RibbonCategory V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {a b : ℝ}
  {x : SlicedTangle.Slice V (CouponColour V)}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}

omit [BraidedCategory V] [Canon.RibbonCategory V] in
/-- **A middle part without coupons** that has the cores of a placed figure gives a move to this
figure between strands. -/
theorem IsMiddle.exists_showsFigure {ι : Type*} [Finite ι] {c : ι → ℝ → ℝ × ℝ × ℝ}
    {J : ι → Set ℝ} {σ : ι → ℝ} {k : ι → V} (h : IsMiddle x a b c J σ k ∅) (hab : a < b)
    {G : RibbonGraphB.Figure V}
    (hmid : figureCores (placedFigure (1 / 2) (1 / 4) x.left.length x.left.length x.gen.src
        x.gen.tgt G) = (⋃ i, arcCores (c i) (J i) (σ i) (k i)) ∧
      IsFramedByFirst (placedFigure (1 / 2) (1 / 4) x.left.length x.left.length x.gen.src
        x.gen.tgt G) ∧
      (placedFigure (1 / 2) (1 / 4) x.left.length x.left.length x.gen.src x.gen.tgt G).2 = ∅)
    (hφ : IsPositiveEmbedding o φ) (hT : IsStraightSlice φ T x a b)
    (hc : CouponsShown φ T (columnBox a b)) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧
      ShowsFigure φ a b T' (paddedFigure x.left x.gen.src x.gen.tgt x.right G) := by
  obtain ⟨T', hmove, hset, hcoup, hT'⟩ := exists_isMovedIn_sliceTarget hφ hT hc
    (h.isSliceTarget hab) fun _ he => absurd he (notMem_empty _)
  exact ⟨T', hmove, h.showsFigure hab hmid.1 hmid.2.1 hmid.2.2 hφ hT' hset hcoup⟩

/-- A straight slice with a crossing is moved to its figure. -/
theorem exists_showsFigure_crossing (hab : a < b) {p q : TangleEnd V} {f : Bool}
    (hx : x.gen = .crossing p q f) (hφ : IsPositiveEmbedding o φ) (hT : IsStraightSlice φ T x a b)
    (hc : CouponsShown φ T (columnBox a b)) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ ShowsFigure φ a b T' (sliceExpression x).figure := by
  rw [figure_sliceExpression]
  exact (isMiddle_crossing hab hx).exists_showsFigure hab (figureCores_middle_crossing hx) hφ hT hc

/-- A straight slice with a cup directed against its arc is moved to its figure. -/
theorem exists_showsFigure_cup (hab : a < b) {k : V} (hx : x.gen = .cup (k, true))
    (hφ : IsPositiveEmbedding o φ) (hT : IsStraightSlice φ T x a b)
    (hc : CouponsShown φ T (columnBox a b)) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ ShowsFigure φ a b T' (sliceExpression x).figure := by
  rw [figure_sliceExpression]
  exact (isMiddle_bend hab true true k hx).exists_showsFigure hab (figureCores_middle_cup hx) hφ hT
    hc

/-- A straight slice with a cap directed against its arc is moved to its figure. -/
theorem exists_showsFigure_cap (hab : a < b) {k : V} (hx : x.gen = .cap (k, false))
    (hφ : IsPositiveEmbedding o φ) (hT : IsStraightSlice φ T x a b)
    (hc : CouponsShown φ T (columnBox a b)) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ ShowsFigure φ a b T' (sliceExpression x).figure := by
  rw [figure_sliceExpression]
  exact (isMiddle_bend hab false false k hx).exists_showsFigure hab (figureCores_middle_cap hx) hφ
    hT hc

omit [BraidedCategory V] [Canon.RibbonCategory V] in
/-- A straight slice with a cup is moved to the figure of a plain arc between its slides. -/
theorem exists_showsFigure_plainCup (hab : a < b) {k : V} {d : Bool} (hx : x.gen = .cup (k, d))
    (hφ : IsPositiveEmbedding o φ) (hT : IsStraightSlice φ T x a b)
    (hc : CouponsShown φ T (columnBox a b)) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ ShowsFigure φ a b T'
      (paddedFigure x.left [] [(k, d), (k, !d)] x.right
        ((RibbonDiagramB.struct (𝟙 FreeMonoidalCategory.unit) :
            RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit).figure.map
              (squeeze false) ⊔
          ((RibbonGraphB.Boundary.arcsFigure true 0 (RibbonDiagramB.point (k, d))).map
              (squeeze false) ⊔
            (RibbonDiagramB.struct (nestPair (k, d) (k, !d)).inv :
              RibbonDiagramB V _ _).figure.map (squeeze true)).map (squeeze true))) := by
  have hs : x.gen.src = [] := by rw [hx]; rfl
  have ht : x.gen.tgt = [(k, d), (k, !d)] := by rw [hx]; rfl
  have key := (isMiddle_bend hab true d k hx).exists_showsFigure hab
    (by rw [hs, ht]; exact figureCores_placed_cup x.left.length k d) hφ hT hc
  rwa [hs, ht] at key

omit [BraidedCategory V] [Canon.RibbonCategory V] in
/-- A straight slice with a cap is moved to the figure of a plain arc between its slides. -/
theorem exists_showsFigure_plainCap (hab : a < b) {k : V} {d : Bool} (hx : x.gen = .cap (k, d))
    (hφ : IsPositiveEmbedding o φ) (hT : IsStraightSlice φ T x a b)
    (hc : CouponsShown φ T (columnBox a b)) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ ShowsFigure φ a b T'
      (paddedFigure x.left [(k, d), (k, !d)] [] x.right
        ((RibbonDiagramB.struct (nestPair (k, d) (k, !d)).hom :
            RibbonDiagramB V _ _).figure.map (squeeze false) ⊔
          ((RibbonGraphB.Boundary.arcsFigure false 0 (RibbonDiagramB.point (k, !d))).map
              (squeeze false) ⊔
            (RibbonDiagramB.struct (𝟙 FreeMonoidalCategory.unit) :
              RibbonDiagramB V FreeMonoidalCategory.unit FreeMonoidalCategory.unit).figure.map
                (squeeze true)).map (squeeze true))) := by
  have hs : x.gen.src = [(k, d), (k, !d)] := by rw [hx]; rfl
  have ht : x.gen.tgt = [] := by rw [hx]; rfl
  have key := (isMiddle_bend hab false d k hx).exists_showsFigure hab
    (by rw [hs, ht]; exact figureCores_placed_cap x.left.length k d) hφ hT hc
  rwa [hs, ht] at key

end RibbonSkein.OtherBridge
