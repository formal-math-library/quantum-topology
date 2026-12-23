import Canon.Bridge.Proofs.Skein.Ribbon.CouponLegs
import Canon.Bridge.Proofs.Skein.Ribbon.SliceCores

/-!
# The figure of a slice with a coupon between bracketed rows

An expression of a coupon between bracketed rows, with strands beside it and rebracketings below
and above, has as cores the strands and the legs of the coupon, with the places of the rows as
ports, and has the one coupon of the middle square.

## Main definitions

* `RibbonSkein.OtherBridge.rowPorts`: the places of the two rows.
* `RibbonSkein.OtherBridge.couponExpression`: the expression.

## Main results

* `RibbonSkein.OtherBridge.figureCores_couponExpression`.
-/

noncomputable section

open Set Function CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd SlicedTangle)
open RibbonDiagramB (ends places rowY rowEnd legStep)
open RibbonDiagramB.OtherBridge (nest)

universe u v w

variable {C : Type u}

/-- The signed colours of two rows. -/
abbrev rowLines (X Y : FreeMonoidalCategory (C × Bool)) (top : Bool) : List (C × Bool) :=
  ends (cond top Y X)

/-- The places of two rows. -/
def rowPorts (X Y : FreeMonoidalCategory (C × Bool)) (top : Bool) :
    Fin (rowLines X Y top).length → ℝ :=
  rowY (cond top Y X)

/-- The places of rows are places. -/
theorem isPorts_rowPorts (X Y : FreeMonoidalCategory (C × Bool)) : IsPorts (rowPorts X Y) :=
  fun top => ⟨RibbonDiagramB.strictMono_rowY (cond top Y X),
    RibbonDiagramB.rowY_mem (cond top Y X)⟩

/-- A leg is a graph over the height. -/
theorem arcCores_leg (top : Bool) (y σ : ℝ) (V : C) :
    arcCores (RibbonDiagramB.leg top y) (Icc 0 1) σ V =
      arcCores (graphCurve (fun _ => 1 / 2) (portPath top y y)) (legTimes top) σ V := by
  have himage : (fun s : ℝ => (if top then 2 / 3 else 0) + s / 3) '' Icc 0 1 = legTimes top := by
    rw [show (fun s : ℝ => (if top then (2 / 3 : ℝ) else 0) + s / 3) =
      (fun s => (if top then (2 / 3 : ℝ) else 0) + s) ∘ fun s => 1 / 3 * s from
        funext fun s => by simp only [Function.comp_apply]; ring, image_comp,
      image_mul_left_Icc (by norm_num : (0 : ℝ) ≤ 1 / 3) zero_le_one, image_const_add_Icc]
    cases top <;> norm_num [legTimes]
  have hd : Differentiable ℝ (portPath top y y) :=
    (contDiff_portPath top y y).differentiable (by simp)
  have he : RibbonDiagramB.leg top y =
      fun s => graphCurve (fun _ => 1 / 2) (portPath top y y)
        ((if top then 2 / 3 else 0) + s / 3) := by
    funext s
    have e : 3 * ((if top then (2 / 3 : ℝ) else 0) + s / 3) - (bif top then 2 else 0) = s := by
      cases top <;> simp <;> ring
    simp only [RibbonDiagramB.leg_apply, graphCurve, portPath, portStep, e]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only
    ring
  rw [arcCores_reparam (η := graphCurve (fun _ => 1 / 2) (portPath top y y))
    (φ := fun s => (if top then (2 / 3 : ℝ) else 0) + s / 3) (ε := 1) (fun s _ => ?_), himage,
    mul_one]
  refine ⟨congrFun he s, 1 / 3, by norm_num, ?_⟩
  have h : HasDerivAt (fun s => graphCurve (fun _ => 1 / 2) (portPath top y y)
      ((if top then (2 / 3 : ℝ) else 0) + s / 3))
      ((1 / 3 : ℝ) • deriv (graphCurve (fun _ => 1 / 2) (portPath top y y))
        ((if top then (2 / 3 : ℝ) else 0) + s / 3)) s :=
    HasDerivAt.scomp (g₁ := graphCurve (fun _ => 1 / 2) (portPath top y y))
      (h := fun s => (if top then (2 / 3 : ℝ) else 0) + s / 3) s
      ((contDiff_graphCurve contDiff_const (contDiff_portPath top y y)).differentiable (by simp)
        _).hasDerivAt (((hasDerivAt_id' s).div_const 3).const_add _)
  rw [he, h.deriv, mul_one]

variable [Category.{v} C]

/-- The legs drawn on one side of a coupon. -/
theorem figureCores_legFigure (top : Bool) (Z : FreeMonoidalCategory (C × Bool)) :
    figureCores (⨆ z ∈ (places Z).zip (ends Z), RibbonDiagramB.legFigure top z.1 z.2) =
        (⋃ i, arcCores (graphCurve (fun _ => 1 / 2) (portPath top (rowY Z i) (rowY Z i)))
          (legTimes top) (outward ((ends Z).get i).2) ((ends Z).get i).1) ∧
      IsFramedByFirst (⨆ z ∈ (places Z).zip (ends Z), RibbonDiagramB.legFigure top z.1 z.2) ∧
      (⨆ z ∈ (places Z).zip (ends Z), RibbonDiagramB.legFigure top z.1 z.2).2 = ∅ := by
  have hn : ((places Z).zip (ends Z)).length = (ends Z).length := by
    rw [List.length_zip, RibbonDiagramB.length_places, min_self]
  rw [RibbonDiagramB.iSup_mem_list_eq_iSup_fin _ hn
    fun z => RibbonDiagramB.legFigure top z.1 z.2]
  simp only [List.getElem_zip]
  refine ⟨?_, IsFramedByFirst.iSup fun i => ?_, ?_⟩
  · rw [figureCores_iSup]
    refine iUnion_congr fun i => ?_
    rw [← arcCores_leg]
    ext w
    constructor
    · rintro ⟨_, ⟨s, hs, x, hx, b, -, c, rfl⟩, rfl⟩
      exact ⟨s, hs, x, hx, rfl⟩
    · rintro ⟨s, hs, x, hx, rfl⟩
      exact ⟨_, ⟨s, hs, x, hx, 1, one_pos, 0, rfl⟩, rfl⟩
  · rintro _ ⟨s, -, x, hx, b, hb, c, rfl⟩
    have hσ : x * outward ((ends Z)[i.1]).2 ≠ 0 :=
      mul_ne_zero hx.ne' (by cases ((ends Z)[i.1]).2 <;> simp [outward])
    refine ⟨b, hb, c / (x * outward ((ends Z)[i.1]).2), ?_⟩
    simp only [smul_smul, div_mul_cancel₀ _ hσ]
  · rw [Prod.snd_iSup]
    exact iSup_eq_bot.2 fun i => rfl

/-- Strands sliding from the places of a nested row to the retracted places of a row. -/
theorem hasGraphs_slide_rows (o : ℕ) (Z : FreeMonoidalCategory (C × Bool)) :
    HasGraphs (rowSlide (nestBlocks o (ends Z).length)
        ((places Z).map (Block.rect 0 1 (1 / 2) (1 / 4)).comp) (ends Z)) (ends Z).get
        (fun _ _ => 1 / 2) (fun i => slidePath (rowPos (o + i)) (1 / 2 + 1 / 4 * rowY Z i)) ∧
      HasGraphs (rowSlide ((places Z).map (Block.rect 0 1 (1 / 2) (1 / 4)).comp)
        (nestBlocks o (ends Z).length) (ends Z)) (ends Z).get (fun _ _ => 1 / 2)
        fun i => slidePath (1 / 2 + 1 / 4 * rowY Z i) (rowPos (o + i)) := by
  set g : ℕ → Block := fun i =>
    (Block.rect 0 1 (1 / 2) (1 / 4)).comp ((places Z).getD i Block.one)
  have hl : (places Z).map (Block.rect 0 1 (1 / 2) (1 / 4)).comp =
      (List.range (ends Z).length).map g :=
    List.ext_getElem (by simp [RibbonDiagramB.length_places]) fun i h₁ h₂ => by
      have hi : i < (places Z).length := by simpa using h₁
      simp only [List.getElem_map, List.getElem_range, g]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hspec : ∀ i : Fin (ends Z).length,
      (g i).app (1 / 2, 1 / 2) = (1 / 2, 1 / 2 + 1 / 4 * rowY Z i) ∧ (g i).lin (1, 0) = (1, 0) := by
    intro i
    have hi : i.1 < (places Z).length := by rw [RibbonDiagramB.length_places]; exact i.2
    obtain ⟨h1, h2⟩ := RibbonDiagramB.app_lin_of_mem_places Z (List.getElem_mem hi)
    have hc : ((places Z)[i.1]).app (1 / 2, 1 / 2) = (1 / 2, rowY Z i) := by
      rw [rowY, h1]
    simp only [g]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, Block.app_comp,
        Block.lin_comp, hc, h2]
    exact ⟨by simp [Block.app_rect], by simp [Block.lin_rect]⟩
  rw [hl]
  exact ⟨hasGraphs_rowSlide (fun i => nestBlock (o + i)) g (ends Z) rfl
      (fun i => nestBlock_spec (o + i)) hspec,
    hasGraphs_rowSlide g (fun i => nestBlock (o + i)) (ends Z) rfl hspec
      fun i => nestBlock_spec (o + i)⟩

variable [MonoidalCategory C] [RightRigidCategory C]

/-- A coupon with slides to it and from it, in the middle part of a slice after `L` strands. -/
def placedCoupon (L : ℕ) (X Y : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) : Figure C :=
  (rowSlide (nestBlocks L (ends X).length)
      ((places X).map (Block.rect 0 1 (1 / 2) (1 / 4)).comp) (ends X)).map (squeeze false) ⊔
    (((RibbonDiagramB.coupon X Y f).figure.map
        (Block.tube fun _ => Block.rect 0 1 (1 / 2) (1 / 4))).map (squeeze false) ⊔
      (rowSlide ((places Y).map (Block.rect 0 1 (1 / 2) (1 / 4)).comp)
        (nestBlocks L (ends Y).length) (ends Y)).map (squeeze true)).map (squeeze true)

/-- **The placed coupon**: its legs, framed along the first coordinate, and the coupon of the
middle square. -/
theorem placedCoupon_spec (L : ℕ) (X Y : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y) :
    figureCores (placedCoupon L X Y f) =
        (⋃ p, arcCores (legCurves L (rowPorts X Y) (rowPorts X Y) p) (legInterval p.1)
          (legSigns (rowLines X Y) p) (legColours (rowLines X Y) p)) ∧
      IsFramedByFirst (placedCoupon L X Y f) ∧ (placedCoupon L X Y f).2 =
        {((fun q : unitSquare => middlePlaque q), Arrow.mk ((RibbonDiagramB.rowIso X).hom ≫ f ≫
          (RibbonDiagramB.rowIso Y).inv))} := by
  have hcoupon : (RibbonDiagramB.coupon X Y f).figure =
      (⨆ z ∈ (places X).zip (ends X), RibbonDiagramB.legFigure false z.1 z.2) ⊔
        (⨆ z ∈ (places Y).zip (ends Y), RibbonDiagramB.legFigure true z.1 z.2) ⊔
          (∅, {(unitSquare.domRestrict RibbonDiagramB.square,
            Arrow.mk ((RibbonDiagramB.rowIso X).hom ≫ f ≫ (RibbonDiagramB.rowIso Y).inv))}) := rfl
  obtain ⟨hlow, hlowf, hlowc⟩ := figureCores_legFigure false X
  obtain ⟨hhigh, hhighf, hhighc⟩ := figureCores_legFigure true Y
  have hin := (hasGraphs_slide_rows L X).1
  have hout := (hasGraphs_slide_rows L Y).2
  set R := fun p : ℝ × ℝ × ℝ => Block.tube (fun _ => Block.rect 0 1 (1 / 2) (1 / 4)) p
  refine ⟨?_, ?_, ?_⟩
  · have hfig : figureCores (RibbonDiagramB.coupon X Y f).figure =
        (⋃ i, arcCores (graphCurve (fun _ => 1 / 2) (portPath false (rowY X i) (rowY X i)))
          (legTimes false) (outward ((ends X).get i).2) ((ends X).get i).1) ∪
        ⋃ i, arcCores (graphCurve (fun _ => 1 / 2) (portPath true (rowY Y i) (rowY Y i)))
          (legTimes true) (outward ((ends Y).get i).2) ((ends Y).get i).1 := by
      simp only [hcoupon, figureCores_sup, hlow, hhigh]
      exact (congrArg _ (image_empty _)).trans (union_empty _)
    have htube : ∀ (top : Bool) (y σ : ℝ) (V : C) (J : Set ℝ),
        mapCore (Block.tube fun _ => Block.rect 0 1 (1 / 2) (1 / 4)) ''
          arcCores (graphCurve (fun _ => 1 / 2) (portPath top y y)) J σ V =
          arcCores (graphCurve (fun _ => 1 / 2) fun t => 1 / 2 + 1 / 4 * portPath top y y t)
              J σ V :=
      fun top y σ V J => image_tube_rect_graph (differentiable_const _)
        ((contDiff_portPath top y y).differentiable (by simp)) _ _ J σ V
    have hhalf : ∀ (c d : ℝ), c ≤ d → (fun t : ℝ => t / 2) '' Icc c d = Icc (c / 2) (d / 2) := by
      intro c d h
      rw [show (fun t : ℝ => t / 2) = fun t => 1 / 2 * t from funext fun t => by ring,
        image_mul_left_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) h]
      ring_nf
    have hup : ∀ (c d : ℝ), c ≤ d →
        (fun t : ℝ => (1 + t) / 2) '' Icc c d = Icc ((1 + c) / 2) ((1 + d) / 2) := by
      intro c d h
      rw [show (fun t : ℝ => (1 + t) / 2) = (fun t => t / 2) ∘ fun t => 1 + t from rfl, image_comp,
        image_const_add_Icc, hhalf _ _ (by linarith)]
    have e0 : gluePath (fun _ : ℝ => (1 / 2 : ℝ)) (gluePath (fun _ => 1 / 2) fun _ => 1 / 2) =
        fun _ => 1 / 2 := by rw [gluePath_const, gluePath_const]
    have key : ∀ (top : Bool) (j : ℕ) (y σ : ℝ) (V : C),
        let P := fun t => 1 / 2 + 1 / 4 * portPath top y y t
        let Pm := gluePath P (slidePath (P 1) (rowPos j))
        arcCores (graphCurve (fun _ => 1 / 2) (legY j top y y)) (legInterval top) σ V =
          bif top then mapCore (squeeze true) '' (mapCore (squeeze false) ''
              arcCores (graphCurve (fun _ => 1 / 2) P) (legTimes true) σ V) ∪
            mapCore (squeeze true) '' (mapCore (squeeze true) ''
              arcCores (graphCurve (fun _ => 1 / 2) (slidePath (P 1) (rowPos j))) (Icc 0 1) σ V)
          else mapCore (squeeze false) ''
              arcCores (graphCurve (fun _ => 1 / 2) (slidePath (rowPos j) (P 0))) (Icc 0 1) σ V ∪
            mapCore (squeeze true) '' (mapCore (squeeze false) ''
              arcCores (graphCurve (fun _ => 1 / 2) P) (legTimes false) σ V) := by
      intro top j y σ V P Pm
      have hP : IsFlatPath P := isFlatPath_legMiddle top y y
      have hS : ∀ c c', IsFlatPath (slidePath c c') := isFlatPath_slidePath
      have h5 : Pm 0 = slidePath (rowPos j) (P 0) 1 := by
        show gluePath P (slidePath (P 1) (rowPos j)) 0 = _
        rw [gluePath_zero (hS _ _) (slidePath_zero _ _), slidePath_one]
      have hc := isFlatPath_const (1 / 2 : ℝ)
      cases top
      · rw [cond_false, image_squeeze_false_graph hc (hc.glue hc) (hS _ _) (hP.glue (hS _ _))
          (by simp [gluePath_const]) h5 (fun _ h => h.2), image_squeeze_false_graph hc hc hP
          (hS _ _) rfl (slidePath_zero _ _) (fun _ h => h.2.trans (by norm_num)),
          image_squeeze_true_graph hc (hc.glue hc) (hS (rowPos j) (P 0)) (hP.glue (hS _ _)) ?_,
          e0, ← arcCores_union]
        · simp only [legTimes]
          rw [hhalf 0 1 zero_le_one, hhalf _ _ (by norm_num), hup _ _ (by norm_num)]
          norm_num [legInterval]
          rfl
        · rintro _ ⟨t, ht, rfl⟩
          show (0 : ℝ) ≤ t / 2
          linarith [ht.1]
      · rw [cond_true, image_squeeze_false_graph hc hc hP (hS _ _) rfl (slidePath_zero _ _)
          (fun _ h => h.2), image_squeeze_true_graph hc hc hP (hS _ _) (fun _ h => h.1),
          image_squeeze_true_graph hc (hc.glue hc) (hS (rowPos j) (P 0)) (hP.glue (hS _ _)) ?_,
          image_squeeze_true_graph hc (hc.glue hc) (hS (rowPos j) (P 0)) (hP.glue (hS _ _)) ?_,
          e0, ← arcCores_union]
        · simp only [legTimes]
          rw [hhalf _ _ (by norm_num), hup 0 1 zero_le_one, hup _ _ (by norm_num),
            hup _ _ (by norm_num)]
          norm_num [legInterval]
          rfl
        · rintro _ ⟨t, ht, rfl⟩
          show (0 : ℝ) ≤ (1 + t) / 2
          linarith [ht.1]
        · rintro _ ⟨t, ht, rfl⟩
          show (0 : ℝ) ≤ t / 2
          linarith [ht.1]
    have hrow : ∀ (Z : FreeMonoidalCategory (C × Bool)) (top : Bool) (i : Fin (ends Z).length),
        1 / 2 + 1 / 4 * rowY Z i =
          1 / 2 + 1 / 4 * portPath top (rowY Z i) (rowY Z i) (level top) := fun Z top i => by
      cases top
      · rw [portPath, portStep_false.1 (by norm_num [level]), zero_mul, add_zero]
      · rw [portPath, portStep_true.1 (by norm_num [level]), zero_mul, add_zero]
    rw [placedCoupon, figureCores_sup, figureCores_map, hin.cores, figureCores_map,
      figureCores_sup, figureCores_map, figureCores_map, hfig, figureCores_map, hout.cores]
    simp only [image_union, image_iUnion, htube]
    have hF : (⋃ i, arcCores (legCurves L (rowPorts X Y) (rowPorts X Y) ⟨false, i⟩)
        (legInterval false) (legSigns (rowLines X Y) ⟨false, i⟩)
        (legColours (rowLines X Y) ⟨false, i⟩)) =
        ⋃ i : Fin (ends X).length, (mapCore (squeeze false) '' arcCores (graphCurve (fun _ => 1 / 2)
            (slidePath (rowPos (L + i)) (1 / 2 + 1 / 4 * rowY X i))) (Icc 0 1)
            (outward ((ends X).get i).2) ((ends X).get i).1 ∪
          mapCore (squeeze true) ''
              (mapCore (squeeze false) '' arcCores (graphCurve (fun _ => 1 / 2)
            fun t => 1 / 2 + 1 / 4 * portPath false (rowY X i) (rowY X i) t) (legTimes false)
            (outward ((ends X).get i).2) ((ends X).get i).1)) :=
      iUnion_congr fun i => (key false (L + i) (rowY X i) _ _).trans (by
        simp only [cond_false, hrow X false i, level, if_false, Bool.false_eq_true]
        rfl)
    have hT : (⋃ i, arcCores (legCurves L (rowPorts X Y) (rowPorts X Y) ⟨true, i⟩)
        (legInterval true) (legSigns (rowLines X Y) ⟨true, i⟩)
        (legColours (rowLines X Y) ⟨true, i⟩)) =
        ⋃ i : Fin (ends Y).length, (mapCore (squeeze true) '' (mapCore (squeeze false) ''
            arcCores (graphCurve (fun _ => 1 / 2)
              fun t => 1 / 2 + 1 / 4 * portPath true (rowY Y i) (rowY Y i) t) (legTimes true)
              (outward ((ends Y).get i).2) ((ends Y).get i).1) ∪
          mapCore (squeeze true) '' (mapCore (squeeze true) '' arcCores (graphCurve (fun _ => 1 / 2)
            (slidePath (1 / 2 + 1 / 4 * rowY Y i) (rowPos (L + i)))) (Icc 0 1)
            (outward ((ends Y).get i).2) ((ends Y).get i).1)) :=
      iUnion_congr fun i => (key true (L + i) (rowY Y i) _ _).trans (by
        simp only [cond_true, hrow Y true i, level, if_true]
        rfl)
    rw [iUnion_union_distrib] at hF hT
    have hbool : ∀ F : Bool → Set (Core C), ⋃ b, F b = F false ∪ F true := fun F => by
      ext; simp [Bool.exists_bool]
    rw [iUnion_sigma, hbool, hF, hT]
    ac_rfl
  · have hR : IsFramedByFirst ((RibbonDiagramB.coupon X Y f).figure.map R) := by
      refine IsFramedByFirst.map ?_ fun p => ⟨1, one_pos, by rw [fderiv_tube_rect_first, one_smul]⟩
      rw [hcoupon]
      exact (hlowf.sup hhighf).sup fun z hz => hz.elim
    exact (hin.framed.squeeze false).sup
      (((hR.squeeze false).sup (hout.framed.squeeze true)).squeeze true)
  · have hp : (squeeze true ∘ squeeze false ∘ R ∘ RibbonDiagramB.square) = middlePlaque := by
      funext q
      simp [R, Block.tube, squeeze, level, RibbonDiagramB.square, middlePlaque, Block.app_rect]
      ring
    simp only [placedCoupon, hcoupon, Figure.map, Prod.snd_sup, hlowc, hhighc,
      hin.coupons, hout.coupons]
    simp [← hp, R]
    rfl

/-- The expression of a coupon between rows with strands beside it. -/
abbrev couponExpression {A B : FreeMonoidalCategory (C × Bool)} (l r : List (C × Bool))
    (X Y : FreeMonoidalCategory (C × Bool)) (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y)
    (σ : A ⟶ (nest l).tensor (X.tensor (nest r))) (τ : (nest l).tensor (Y.tensor (nest r)) ⟶ B) :
    RibbonDiagramB C A B :=
  (RibbonDiagramB.struct σ).comp (((RibbonDiagramB.id (nest l)).tensor
    ((RibbonDiagramB.coupon X Y f).tensor (RibbonDiagramB.id (nest r)))).comp
      (RibbonDiagramB.struct τ))

/-- **The figure of a coupon between rows with strands beside it.** -/
theorem figure_couponExpression (l r : List (C × Bool))
    (X Y : FreeMonoidalCategory (C × Bool)) (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y)
    (σ : nest (l ++ (ends X ++ r)) ⟶ (nest l).tensor (X.tensor (nest r)))
    (τ : (nest l).tensor (Y.tensor (nest r)) ⟶ nest (l ++ (ends Y ++ r))) :
    (couponExpression l r X Y f σ τ).figure =
      placedFigure 0 (1 / 2) 0 0 l l (RibbonDiagramB.id (nest l)).figure ⊔
        placedCoupon l.length X Y f ⊔
        placedFigure (3 / 4) (1 / 4) (l.length + (ends X).length) (l.length + (ends Y).length) r r
          (RibbonDiagramB.id (nest r)).figure := by
  have hL : Block.lHalf = Block.rect 0 1 0 (1 / 2) := rfl
  have hm : Block.rHalf.comp Block.lHalf = Block.rect 0 1 (1 / 2) (1 / 4) := by
    rw [Block.rHalf, Block.lHalf, Block.comp_rect]; norm_num
  have hr : Block.rHalf.comp Block.rHalf = Block.rect 0 1 (3 / 4) (1 / 4) := by
    rw [Block.rHalf, Block.comp_rect]; norm_num
  have hplaces : ∀ Z : FreeMonoidalCategory (C × Bool),
      places ((nest l).tensor (Z.tensor (nest r))) =
        (nestBlocks 0 l.length).map (Block.rect 0 1 0 (1 / 2)).comp ++
          ((places Z).map (Block.rect 0 1 (1 / 2) (1 / 4)).comp ++
            (nestBlocks 0 r.length).map (Block.rect 0 1 (3 / 4) (1 / 4)).comp) := fun Z => by
    simp only [places, places_nest, List.map_append, List.map_map, ← hL, ← hm, ← hr]
    congr 2 <;> exact List.map_congr_left fun j _ => (Block.comp_assoc _ _ _).symm
  have hends : ∀ Z : FreeMonoidalCategory (C × Bool),
      ends ((nest l).tensor (Z.tensor (nest r))) = l ++ (ends Z ++ r) := fun Z => by
    simp [ends, ends_nest]
  have hrow : ∀ gs : List (C × Bool), places (nest (l ++ (gs ++ r))) =
      nestBlocks 0 l.length ++ (nestBlocks l.length gs.length ++
        nestBlocks (l.length + gs.length) r.length) := fun gs => by
    rw [places_nest, List.length_append, List.length_append, nestBlocks_add, nestBlocks_add,
      Nat.zero_add]
  change (rowSlide (places _) (places _) (ends _)).map (squeeze false) ⊔
    (((RibbonDiagramB.id (nest l)).figure.map (Block.tube fun _ => Block.lHalf) ⊔
        ((RibbonDiagramB.coupon X Y f).figure.map (Block.tube fun _ => Block.lHalf) ⊔
          (RibbonDiagramB.id (nest r)).figure.map (Block.tube fun _ => Block.rHalf)).map
            (Block.tube fun _ => Block.rHalf)).map (squeeze false) ⊔
      (rowSlide (places _) (places _) (ends _)).map (squeeze true)).map (squeeze true) = _
  simp only [hends, ends_nest, hplaces, hrow]
  rw [rowSlide_append (by simp [length_nestBlocks]) (by simp [length_nestBlocks]),
    rowSlide_append (by simp [length_nestBlocks, RibbonDiagramB.length_places])
      (by simp [length_nestBlocks]),
    rowSlide_append (by simp [length_nestBlocks]) (by simp [length_nestBlocks]),
    rowSlide_append (by simp [length_nestBlocks, RibbonDiagramB.length_places])
      (by simp [RibbonDiagramB.length_places])]
  simp only [Figure.map_sup, Figure.map_tube_tube contDiff_const contDiff_const, hm, hr,
    placedFigure, placedCoupon]
  simp only [← hL]
  generalize l.length + (ends X).length = o
  generalize l.length + (ends Y).length = o'
  ac_rfl

/-- **The cores, the normals and the coupon of the figure.** -/
theorem figureCores_couponExpression {Coupon : List (C × Bool) → List (C × Bool) → Type w}
    (l r : List (C × Bool)) (X Y : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y)
    (σ : nest (l ++ (ends X ++ r)) ⟶ (nest l).tensor (X.tensor (nest r)))
    (τ : (nest l).tensor (Y.tensor (nest r)) ⟶ nest (l ++ (ends Y ++ r)))
    (box : Coupon (ends X) (ends Y)) :
    let x : SlicedTangle.Slice C Coupon := ⟨l, .coupon box, r⟩
    figureCores (couponExpression l r X Y f σ τ).figure =
        (⋃ i, arcCores (sliceCurves x (legCurves l.length (rowPorts X Y) (rowPorts X Y)) i)
          (sliceParams x (fun p : Σ top, Fin (rowLines X Y top).length => legInterval p.1) i)
          (sliceSigns x (legSigns (rowLines X Y)) i)
          (sliceColours x (legColours (rowLines X Y)) i)) ∧
      IsFramedByFirst (couponExpression l r X Y f σ τ).figure ∧
        (couponExpression l r X Y f σ τ).figure.2 = {((fun q : unitSquare => middlePlaque q),
          Arrow.mk ((RibbonDiagramB.rowIso X).hom ≫ f ≫ (RibbonDiagramB.rowIso Y).inv))} := by
  intro x
  have hl := hasGraphs_placed_id 0 (1 / 2) 0 0 l
  have hr := hasGraphs_placed_id (3 / 4) (1 / 4) (l.length + (ends X).length)
    (l.length + (ends Y).length) r
  obtain ⟨hmid, hfr, hK⟩ := placedCoupon_spec l.length X Y f
  rw [figure_couponExpression]
  refine ⟨?_, (hl.framed.sup hfr).sup hr.framed, ?_⟩
  · rw [figureCores_sup, figureCores_sup, hl.cores, hmid, hr.cores]
    simp only [iUnion_sum, sliceCurves, sliceParams, sliceSigns, sliceColours, Sum.elim_inl,
      Sum.elim_inr]
    rfl
  · show (_ ∪ _) ∪ _ = _
    rw [hl.coupons, hr.coupons, hK, empty_union, union_empty]

end RibbonSkein.OtherBridge
