import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureTurn.Figure
import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureTurn.Shown

/-!
# The figure of a slice with a cup or cap against its direction

A straight slice with a cup or cap against its direction is moved to the plain middle between the
strands, and then turned. The turned graph shows the figure of the slice: the arc, the crossing,
the twist and the slides have the turned middle as cores and the turned normals as normals.

## Main results

* `RibbonSkein.OtherBridge.isPieces_middle_cupTurn`, `isPieces_middle_capTurn`.
* `RibbonSkein.OtherBridge.exists_showsFigure_cupTurn`, `exists_showsFigure_capTurn`.
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory RibbonGraphB
open scoped Manifold ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph CouponColour ManifoldOrientation SlicedTangle)
open Canon.Skein (IsPositiveEmbedding columnBox)
open RibbonDiagramB.OtherBridge (nest sliceExpression generatorExpression nestPair)

universe u v w

variable {V : Type u} [Category.{v} V]

variable [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V] [Canon.RibbonCategory V]
  {x : SlicedTangle.Slice V (CouponColour V)} {k : V}

omit [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V] [Canon.RibbonCategory V] in
/-- Four stretches of heights of the arms and the arc make the turned middle. -/
theorem union_turnBack (top : Bool) {l m n p : ℝ}
    (h : turnArmRange top = Icc l m ∪ Icc m n ∪ Icc n p ∪
      bif top then Icc p 1 else Icc 0 l) :
    Icc (-11 : ℝ) 12 = Icc 0 1 ∪ ((⋃ i, turnBack top i '' Icc l m) ∪
      (⋃ i, turnBack top i '' Icc m n) ∪ (⋃ i, turnBack top i '' Icc n p) ∪
        ⋃ i, turnBack top i '' bif top then Icc p 1 else Icc 0 l) := by
  rw [image_turnBack top, h]
  simp only [image_union, iUnion_union_distrib]

/-- The middle part of the figure of a cup against its direction. -/
theorem isPieces_middle_cupTurn (hx : x.gen = .cup (k, false)) :
    IsPieces (middleFigure x) (fun _ : Unit => turnMoved true x.left.length)
      (fun _ => turnNormal true) (fun _ => Icc (-11) 12) (fun _ => outward true) fun _ => k := by
  set L := x.left.length
  have hS : IsPieces ((RibbonDiagramB.struct (nestPair (k, false) (k, true)).inv :
        RibbonDiagramB V _ _).figure.map (placeBox (1 / 2) (1 / 4) (11 / 16) (1 / 16)))
      (fun _ : Unit => turnMoved true L) (fun _ => turnNormal true)
      (fun _ => ⋃ i, turnBack true i '' Icc (11 / 16) (3 / 4)) (fun _ => outward true)
      fun _ => k := by
    refine IsPieces.toArms (hasGraphs_nestPair_inv ((k, false) : V × Bool) (k, true)).isPieces
      (fun _ => differentiable_const _)
      (fun _ => (isFlatPath_slidePath _ _).contDiff.differentiable (by simp)) true L k id _ _ _ _
      (by norm_num) rfl (by norm_num) (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun i t ht => ?_) fun i t ht => ⟨1, one_pos, ?_⟩
    · rw [(turnMoved_cupSlide L (id i) (by linarith [ht.1])).1, (armY_struct L (id i) ht).1]
      rfl
    · rw [(turnMoved_cupSlide L (id i) (by linarith [ht.1])).2]
      simp
  have hO : IsPieces ((rowSlide ((nestBlocks 0 2).map (Block.rect 0 1 (1 / 2) (1 / 4)).comp)
        (nestBlocks L 2) [(k, false), (k, true)]).map (placeBox 0 1 (3 / 4) (1 / 4)))
      (fun _ : Unit => turnMoved true L) (fun _ => turnNormal true)
      (fun _ => ⋃ i, turnBack true i '' Icc (3 / 4) 1) (fun _ => outward true) fun _ => k := by
    refine IsPieces.toArms
      (hasGraphs_slide_out (1 / 2) (1 / 4) L [((k, false) : V × Bool), (k, true)]).isPieces
      (fun _ => differentiable_const _)
      (fun _ => (isFlatPath_slidePath _ _).contDiff.differentiable (by simp)) true L k id _ _ _ _
      (by norm_num) rfl (by norm_num) (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun i t ht => ?_) fun i t ht => ⟨1, one_pos, ?_⟩
    · rw [(turnMoved_cupSlide L (id i) (by linarith [ht.1])).1, (armY_struct L (id i) ht).2.2.1]
      simp
    · rw [(turnMoved_cupSlide L (id i) (by linarith [ht.1])).2]
      simp
  have hG : middleFigure x = (⊥ : Figure V).map (squeeze false) ⊔
      ((((⊥ : Figure V).map (squeeze false) ⊔
          ((((RibbonGraphB.Boundary.arcsFigure true 0 (RibbonDiagramB.point (k, true))).map
              (squeeze false) ⊔
            (((RibbonDiagramB.point (k, true)).tubeFigure
                  (Block.cross Block.front Block.lHalf Block.rHalf) ⊔
                (RibbonDiagramB.point (k, false)).tubeFigure
                  (Block.cross Block.back Block.rHalf Block.lHalf)).map (squeeze false) ⊔
              ((RibbonDiagramB.point (k, false)).cylinder.map
                  (Block.tube fun _ => Block.rect 0 1 0 (1 / 2)) ⊔
                ((RibbonDiagramB.point (k, true)).tubeFigure Block.fullTurn).map
                  (Block.tube fun _ => Block.rect 0 1 (1 / 2) (1 / 2))).map
                    (squeeze true)).map (squeeze true)).map (squeeze false) ⊔
            (RibbonDiagramB.struct (nestPair (k, false) (k, true)).inv :
              RibbonDiagramB V _ _).figure.map (squeeze true))).map (squeeze true)).map
            (Block.tube fun _ => Block.rect 0 1 (1 / 2) (1 / 4))).map (squeeze false) ⊔
        (rowSlide ((nestBlocks 0 2).map (Block.rect 0 1 (1 / 2) (1 / 4)).comp) (nestBlocks L 2)
          [(k, false), (k, true)]).map (squeeze true)).map (squeeze true) := by
    rw [middleFigure, hx, placedFigure, ← figure_struct_unit]
    rfl
  rw [hG]
  simp only [squeeze_false_eq_placeBox, squeeze_true_eq_placeBox, tube_rect_eq_placeBox,
    Figure.map_sup, map_placeBox_placeBox, map_placeBox_bot, bot_sup_eq]
  rw [← Figure.map_sup]
  norm_num1
  have hall := ((((isPieces_arc_placed true L k).sup (isPieces_cross_placed true L k)).sup
    ((isPieces_beside_placed true L k).sup (isPieces_twist_placed true L k))).sup hS).sup hO
  simp only [cond_true] at hall
  norm_num1 at hall
  have e : Icc (-11 : ℝ) 12 = _ := union_turnBack true (l := 21 / 32) (m := 43 / 64) (n := 11 / 16)
    (p := 3 / 4) (by
      show Icc (21 / 32 : ℝ) 1 = _
      simp only [cond_true]
      rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)])
  simp only [cond_true] at e
  convert hall.congr_params (J' := fun _ => Icc (-11 : ℝ) 12) (fun _ => ?_) using 1
  · simp only [sup_assoc]
  · rw [e]
    ext t
    simp only [mem_union, mem_iUnion, Fin.exists_fin_two, exists_const]
    constructor <;> intro h <;> casesm* _ ∨ _ <;> simp only [*, true_or, or_true]

/-- The middle part of the figure of a cap against its direction. -/
theorem isPieces_middle_capTurn (hx : x.gen = .cap (k, true)) :
    IsPieces (middleFigure x) (fun _ : Unit => turnMoved false x.left.length)
      (fun _ => turnNormal false) (fun _ => Icc (-11) 12) (fun _ => outward false) fun _ => k := by
  set L := x.left.length
  have hS : IsPieces ((RibbonDiagramB.struct (nestPair (k, true) (k, false)).hom :
        RibbonDiagramB V _ _).figure.map (placeBox (1 / 2) (1 / 4) (1 / 2) (1 / 8)))
      (fun _ : Unit => turnMoved false L) (fun _ => turnNormal false)
      (fun _ => ⋃ i, turnBack false i '' Icc (1 / 2) (5 / 8)) (fun _ => outward false)
      fun _ => k := by
    refine IsPieces.toArms (hasGraphs_nestPair_hom ((k, true) : V × Bool) (k, false)).isPieces
      (fun _ => differentiable_const _)
      (fun _ => (isFlatPath_slidePath _ _).contDiff.differentiable (by simp)) false L k id _ _ _ _
      (by norm_num) rfl (by norm_num) (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun i t ht => ?_) fun i t ht => ⟨1, one_pos, ?_⟩
    · rw [(turnMoved_capSlide L (id i) (by linarith [ht.2])).1, (armY_struct L (id i) ht).2.1]
      rfl
    · rw [(turnMoved_capSlide L (id i) (by linarith [ht.2])).2]
      simp
  have hI : IsPieces ((rowSlide (nestBlocks L 2)
        ((nestBlocks 0 2).map (Block.rect 0 1 (1 / 2) (1 / 4)).comp)
        [(k, true), (k, false)]).map (placeBox 0 1 0 (1 / 2)))
      (fun _ : Unit => turnMoved false L) (fun _ => turnNormal false)
      (fun _ => ⋃ i, turnBack false i '' Icc 0 (1 / 2)) (fun _ => outward false) fun _ => k := by
    refine IsPieces.toArms
      (hasGraphs_slide_in (1 / 2) (1 / 4) L [((k, true) : V × Bool), (k, false)]).isPieces
      (fun _ => differentiable_const _)
      (fun _ => (isFlatPath_slidePath _ _).contDiff.differentiable (by simp)) false L k id _ _ _ _
      (by norm_num) rfl (by norm_num) (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> rfl) (fun i t ht => ?_) fun i t ht => ⟨1, one_pos, ?_⟩
    · rw [(turnMoved_capSlide L (id i) (by linarith [ht.2])).1, (armY_struct L (id i) ht).2.2.2]
      simp
    · rw [(turnMoved_capSlide L (id i) (by linarith [ht.2])).2]
      simp
  have hG : middleFigure x = (rowSlide (nestBlocks L 2)
        ((nestBlocks 0 2).map (Block.rect 0 1 (1 / 2) (1 / 4)).comp)
        [(k, true), (k, false)]).map (squeeze false) ⊔
      ((((RibbonDiagramB.struct (nestPair (k, true) (k, false)).hom :
            RibbonDiagramB V _ _).figure.map (squeeze false) ⊔
          (((((RibbonDiagramB.point (k, true)).tubeFigure Block.fullTurn).map
                  (Block.tube fun _ => Block.rect 0 1 0 (1 / 2)) ⊔
                (RibbonDiagramB.point (k, false)).cylinder.map
                  (Block.tube fun _ => Block.rect 0 1 (1 / 2) (1 / 2))).map (squeeze false) ⊔
              (((RibbonDiagramB.point (k, true)).tubeFigure
                    (Block.cross Block.front Block.lHalf Block.rHalf) ⊔
                  (RibbonDiagramB.point (k, false)).tubeFigure
                    (Block.cross Block.back Block.rHalf Block.lHalf)).map (squeeze false) ⊔
                (RibbonGraphB.Boundary.arcsFigure false 0 (RibbonDiagramB.point (k, true))).map
                  (squeeze true)).map (squeeze true)).map (squeeze false) ⊔
            (⊥ : Figure V).map (squeeze true)).map (squeeze true)).map
            (Block.tube fun _ => Block.rect 0 1 (1 / 2) (1 / 4))).map (squeeze false) ⊔
        (⊥ : Figure V).map (squeeze true)).map (squeeze true) := by
    rw [middleFigure, hx, placedFigure, ← figure_struct_unit]
    rfl
  rw [hG]
  simp only [squeeze_false_eq_placeBox, squeeze_true_eq_placeBox, tube_rect_eq_placeBox,
    Figure.map_sup, map_placeBox_placeBox, map_placeBox_bot, sup_bot_eq]
  rw [← Figure.map_sup _ (Boundary.tubeFigure _ _) (Boundary.tubeFigure _ _)]
  norm_num1
  have hall := hI.sup (hS.sup (((isPieces_twist_placed false L k).sup
    (isPieces_beside_placed false L k)).sup
      ((isPieces_cross_placed false L k).sup (isPieces_arc_placed false L k))))
  simp only [cond_false] at hall
  norm_num1 at hall
  have e : Icc (-11 : ℝ) 12 = _ := union_turnBack false (l := 1 / 2) (m := 5 / 8) (n := 21 / 32)
    (p := 43 / 64) (by
      show Icc (0 : ℝ) (43 / 64) = _
      simp only [cond_false]
      rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num), union_comm,
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)])
  simp only [cond_false] at e
  convert hall.congr_params (J' := fun _ => Icc (-11 : ℝ) 12) (fun _ => ?_) using 1
  rw [e]
  ext t
  simp only [mem_union, mem_iUnion, Fin.exists_fin_two, exists_const]
  constructor <;> intro h <;> casesm* _ ∨ _ <;> simp only [*, true_or, or_true]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {a b : ℝ}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}

/-- A middle part with the turned arcs and normals gives a move to the figure of the slice. -/
theorem exists_showsFigure_turn (hab : a < b) (top : Bool)
    (hx : x.gen = bif top then .cup (k, false) else .cap (k, true))
    (hmid : IsPieces (middleFigure x) (fun _ : Unit => turnMoved top x.left.length)
      (fun _ => turnNormal top) (fun _ => Icc (-11) 12) (fun _ => outward top) fun _ => k)
    (hφ : IsPositiveEmbedding o φ) (hT : IsStraightSlice φ T x a b)
    (hc : CouponsShown φ T (columnBox a b)) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ ShowsFigure φ a b T' (sliceExpression x).figure := by
  rw [figure_sliceExpression]
  refine exists_showsFigure_turned hab top hx (hmid.cores.trans (iUnion_const _)) (fun z hz => ?_)
    hmid.coupons hφ hT hc
  obtain ⟨_, h⟩ := hmid.normal z hz
  exact h

/-- A straight slice with a cup against its direction is moved to its figure. -/
theorem exists_showsFigure_cupTurn (hab : a < b) (hx : x.gen = .cup (k, false))
    (hφ : IsPositiveEmbedding o φ) (hT : IsStraightSlice φ T x a b)
    (hc : CouponsShown φ T (columnBox a b)) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ ShowsFigure φ a b T' (sliceExpression x).figure :=
  exists_showsFigure_turn hab true hx (isPieces_middle_cupTurn hx) hφ hT hc

/-- A straight slice with a cap against its direction is moved to its figure. -/
theorem exists_showsFigure_capTurn (hab : a < b) (hx : x.gen = .cap (k, true))
    (hφ : IsPositiveEmbedding o φ) (hT : IsStraightSlice φ T x a b)
    (hc : CouponsShown φ T (columnBox a b)) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ ShowsFigure φ a b T' (sliceExpression x).figure :=
  exists_showsFigure_turn hab false hx (isPieces_middle_capTurn hx) hφ hT hc

end RibbonSkein.OtherBridge
