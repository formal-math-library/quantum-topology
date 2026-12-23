/-
The image of a closed straight diagram under its chart.
-/
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.ClosingMap
import Canon.Lemmas.RibbonDiagram.SplitFigure
import Canon.RibbonDiagram.Figure

/-!
# The figure of a closed straight diagram in its chart

The diagram has a coupon `g` with two legs going up, a coupon `e` on the left leg and a coupon `f`
that ends both legs.  Its chart carries it to two ribbons along the left side, one along the right
side, and three coupons.

## Main definitions

* `DefectTQFT.ArcBall.closingExpr`: the expression of the diagram.
* `DefectTQFT.ArcBall.startSquare`, `DefectTQFT.ArcBall.stopSquare`,
  `DefectTQFT.ArcBall.middleSquare`: the images of the squares of `g`, `f` and `e`.

## Main results

* `DefectTQFT.ArcBall.figure_map_closingMap`: the image of the figure.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonDiagramB
open scoped Topology ContDiff

noncomputable section

universe v u

namespace DefectTQFT.ArcBall

/-! ### The maps of the parts -/

theorem squeeze_false_eq_placeMap : squeeze false = placeMap 0 1 0 (1 / 2) := by
  funext p
  simp [squeeze, placeMap, level]
  ring

theorem squeeze_true_eq_placeMap : squeeze true = placeMap 0 1 (1 / 2) (1 / 2) := by
  funext p
  simp [squeeze, placeMap, level]
  ring

theorem tube_lHalf_eq_placeMap : (Block.tube fun _ => Block.lHalf) = placeMap 0 (1 / 2) 0 1 := by
  funext p
  simp [Block.tube, Block.lHalf, placeMap, Block.app, Block.rect]
  ring

theorem tube_rHalf_eq_placeMap :
    (Block.tube fun _ => Block.rHalf) = placeMap (1 / 2) (1 / 2) 0 1 := by
  funext p
  simp [Block.tube, Block.rHalf, placeMap, Block.app, Block.rect]
  ring

variable {C : Type u} [Category.{v} C]

theorem map_placeMap_placeMap (β δ a c β' δ' a' c' : ℝ) (T : Figure C) :
    (T.map (placeMap β' δ' a' c')).map (placeMap β δ a c) =
      T.map (placeMap (β + δ * β') (δ * δ') (a + c * a') (c * c')) := by
  rw [Figure.map_map ((contDiff_placeMap _ _ _ _).differentiable (by simp))
    ((contDiff_placeMap _ _ _ _).differentiable (by simp))]
  congr 1
  funext p
  simp only [Function.comp_apply, placeMap, Prod.mk.injEq, true_and]
  exact ⟨by ring, by ring⟩

/-! ### Segments -/

theorem image_sub_mul_Icc (p : ℝ) {q : ℝ} (hq : 0 < q) :
    (fun s => p - q * s) '' Icc 0 1 = Icc (p - q) p := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    constructor <;> nlinarith [hs.1, hs.2]
  · intro hx
    refine ⟨(p - x) / q, ⟨div_nonneg (by linarith [hx.2]) hq.le,
      (div_le_one hq).2 (by linarith [hx.1])⟩, ?_⟩
    field_simp
    ring

omit [Category.{v} C] in
/-- **The image of a part of the diagram that is one ribbon over the row.** -/
theorem image_placed_segment {β δ a c p q σ : ℝ} {y z H : ℝ → ℝ} (hq : 0 < q)
    (hy : Differentiable ℝ y) (hz : Differentiable ℝ z) (hH : Differentiable ℝ H)
    (hu : ∀ t, 15 / 4 - 6 * (a + c * z t) = p - q * t)
    (he : ∀ t ∈ Ioo (-(1 / 10) : ℝ) (11 / 10),
      -sideProfile (β + δ * y t - 1 / 4) = H (p - q * t)) (X : C) :
    pushSpace (closingMap ∘ placeMap β δ a c) ''
        curveBand (fun s => (1 / 2, y s, z s)) (1, 0, 0) σ (Icc 0 1) X =
      curveBand (planeCurve H) (0, 1, 0) (-σ) (Icc (p - q) p) X := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s => p - q * s) (-q) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul q).const_sub p
  rw [image_placed_band hy hz hH (u := fun s => p - q * s) (τ := -1) (by norm_num)
    (fun s _ => ⟨(hd s).differentiableAt, by rw [(hd s).deriv]; linarith⟩)
    (fun s hs => ?_), image_sub_mul_Icc p hq, mul_neg_one]
  filter_upwards [Ioo_mem_nhds (by linarith [hs.1] : -(1 / 10 : ℝ) < s)
    (by linarith [hs.2] : s < 11 / 10)] with t ht
  exact ⟨hu t, he t ht⟩

theorem differentiable_legSide (top : Bool) (y : ℝ) : Differentiable ℝ fun s : ℝ =>
    y + (if top then 1 - smoothStep (1 / 3) (2 / 3) s else smoothStep (1 / 3) (2 / 3) s) *
      (1 / 4 - y / 2) := by
  have h : Differentiable ℝ fun s : ℝ => smoothStep (1 / 3) (2 / 3) s :=
    (contDiff_smoothStep _ _).differentiable (by simp)
  cases top
  · simpa using ((h.mul_const _).const_add y)
  · simpa using (((h.const_sub 1).mul_const _).const_add y)

/-- The image of a leg of a coupon. -/
theorem image_placed_leg {β δ a c p q : ℝ} {H : ℝ → ℝ} (top : Bool) {m : Block} {y : ℝ}
    (hm : (m.app (1 / 2, 1 / 2)).2 = y) (hq : 0 < q) (hH : Differentiable ℝ H)
    (hu : ∀ t : ℝ, 15 / 4 - 6 * (a + c * ((if top then 2 / 3 else 0) + t / 3)) = p - q * t)
    (he : ∀ t ∈ Ioo (-(1 / 10) : ℝ) (11 / 10), -sideProfile (β + δ * (y +
      (if top then 1 - smoothStep (1 / 3) (2 / 3) t else smoothStep (1 / 3) (2 / 3) t) *
        (1 / 4 - y / 2)) - 1 / 4) = H (p - q * t)) (b : C × Bool) :
    (legFigure top m b).map (closingMap ∘ placeMap β δ a c) =
      (curveBand (planeCurve H) (0, 1, 0) (-outward b.2) (Icc (p - q) p) b.1, ∅) := by
  refine Prod.ext ?_ (image_empty _)
  subst hm
  exact image_placed_segment hq (differentiable_legSide top _)
    ((differentiable_id.div_const 3).const_add _) hH hu he b.1

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The image of a vertical ribbon. -/
theorem image_placed_id {β δ a c p q : ℝ} {H : ℝ → ℝ} (hq : 0 < q) (hH : Differentiable ℝ H)
    (hu : ∀ t : ℝ, 15 / 4 - 6 * (a + c * t) = p - q * t)
    (he : ∀ t ∈ Ioo (-(1 / 10) : ℝ) (11 / 10),
      -sideProfile (β + δ * (1 / 2) - 1 / 4) = H (p - q * t)) (b : C × Bool) :
    (RibbonDiagramB.id (C := C) (FreeMonoidalCategory.of b)).figure.map
        (closingMap ∘ placeMap β δ a c) =
      (curveBand (planeCurve H) (0, 1, 0) (-outward b.2) (Icc (p - q) p) b.1, ∅) := by
  refine Prod.ext ?_ (image_empty _)
  rw [← image_placed_segment (y := fun _ => 1 / 2) (z := fun t => t) hq
    (differentiable_const _) differentiable_id hH hu he b.1]
  show pushSpace _ '' _ = pushSpace _ '' _
  congr 1
  ext z
  have hd : ∀ t : ℝ, deriv (fun s : ℝ => ((1 / 2 : ℝ), (1 / 2 : ℝ), s)) t = (0, 0, 1) := fun t =>
    (HasDerivAt.prodMk (hasDerivAt_const t _)
      (HasDerivAt.prodMk (hasDerivAt_const t _) (hasDerivAt_id t))).deriv
  simp only [figure, boundary, point, Boundary.cylinder, curveBand, mem_singleton_iff,
    exists_eq_left, mem_ofPred_eq, hd]
  constructor
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    exact ⟨t, ht, x, hx, y, hy, w, by simp⟩
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    exact ⟨t, ht, x, hx, y, hy, w, by simp⟩

/-- The closed straight diagram. -/
def closingExpr {X Y : C} (g : 𝟙_ C ⟶ X ⊗ Xᘁ) (e : X ⟶ Yᘁ) (f : Yᘁ ⊗ Xᘁ ⟶ 𝟙_ C) :
    RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit :=
  .comp (.coupon FreeMonoidalCategory.unit
      ((FreeMonoidalCategory.of (X, true)).tensor (FreeMonoidalCategory.of (X, false))) g)
    (.comp (.tensor (.coupon (FreeMonoidalCategory.of (X, true))
        (FreeMonoidalCategory.of (Y, false)) e) (.id (FreeMonoidalCategory.of (X, false))))
      (.comp (.id ((FreeMonoidalCategory.of (Y, false)).tensor
          (FreeMonoidalCategory.of (X, false))))
        (.coupon ((FreeMonoidalCategory.of (Y, false)).tensor
          (FreeMonoidalCategory.of (X, false))) FreeMonoidalCategory.unit f)))

/-- The image of the square of the first coupon. -/
def startSquare (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (11 / 4 - q.2, 0, -sideProfile (q.1 / 2))

/-- The image of the square of the coupon in the middle. -/
def middleSquare (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 4 * (1 - 2 * q.2), 0, -(1 / 16 * (q.1 - 1 / 2)))

/-- The image of the square of the last coupon. -/
def stopSquare (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-(7 / 4) - q.2 / 4, 0, -sideProfile (q.1 / 2))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem closingMap_square (β δ a c : ℝ) (q : ℝ × ℝ) :
    closingMap (placeMap β δ a c (RibbonDiagramB.square q)) =
      (15 / 4 - 6 * (a + c * (1 / 3 + q.2 / 3)), 0,
        -sideProfile (β + δ * (1 / 4 + q.1 / 2) - 1 / 4)) := by
  simp [closingMap, placeMap, RibbonDiagramB.square]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of the square of a coupon. -/
theorem map_square {β δ a c : ℝ} {S : ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : ∀ q ∈ unitSquare, closingMap (placeMap β δ a c (RibbonDiagramB.square q)) = S q)
    (A : Arrow C) :
    Figure.map (closingMap ∘ placeMap β δ a c)
        ((∅, {(unitSquare.domRestrict RibbonDiagramB.square, A)}) : Figure C) =
      (∅, {(unitSquare.domRestrict S, A)}) := by
  refine Prod.ext (image_empty _) (image_singleton.trans ?_)
  exact congrArg (fun k => ({(k, A)} : Set _)) (funext fun q => h q.1 q.2)

variable {X Y : C}

theorem map_start (g : 𝟙_ C ⟶ X ⊗ Xᘁ) :
    (RibbonDiagramB.coupon (C := C) FreeMonoidalCategory.unit
        ((FreeMonoidalCategory.of (X, true)).tensor (FreeMonoidalCategory.of (X, false)))
        g).figure.map (closingMap ∘ placeMap 0 1 0 (1 / 2)) =
      (curveBand (planeCurve leftHeight) (0, 1, 0) (-1) (Icc (3 / 4) (7 / 4)) X ∪
          curveBand (planeCurve rightHeight) (0, 1, 0) 1 (Icc (3 / 4) (7 / 4)) X,
        {(unitSquare.domRestrict startSquare, Arrow.mk g)}) := by
  have hl := image_placed_leg (C := C) (β := 0) (δ := 1) (a := 0) (c := 1 / 2) (p := 7 / 4)
    (q := 1) true (m := Block.lHalf.comp Block.one) (y := 1 / 4)
    (by simp [Block.lHalf, Block.app, Block.rect]; norm_num) one_pos
    (contDiff_leftHeight.differentiable (by simp)) (fun t => by simp; ring)
    (fun t ht => by
      rw [← neg_sideProfile_bump, closingBump_of_ge (by linarith [ht.2])]
      simp only [if_true, one_mul, zero_add, sub_sub_cancel]
      ring_nf) (X, true)
  have hr := image_placed_leg (C := C) (β := 0) (δ := 1) (a := 0) (c := 1 / 2) (p := 7 / 4)
    (q := 1) true (m := Block.rHalf.comp Block.one) (y := 3 / 4)
    (by simp [Block.rHalf, Block.app, Block.rect]; norm_num) one_pos
    (contDiff_rightHeight.differentiable (by simp)) (fun t => by simp; ring)
    (fun t ht => by
      rw [← neg_sideProfile_sub_bump, closingBump_of_ge (by linarith [ht.2])]
      simp only [if_true, one_mul, zero_add, sub_sub_cancel]
      ring_nf) (X, false)
  have hs := map_square (C := C) (β := 0) (δ := 1) (a := 0) (c := 1 / 2) (S := startSquare)
    (fun q _ => by
      rw [closingMap_square, startSquare]
      simp only [Prod.mk.injEq, true_and]
      exact ⟨by ring, by congr 2; ring⟩) (Arrow.mk g)
  simp only [figure, places, ends, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
    List.not_mem_nil, or_false, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, iSup_false, iSup_bot,
    bot_sup_eq, rowIso, endObjs, tensorListAppend]
  simp only [Figure.map_sup, hl, hr]
  have hg : Arrow.mk ((Iso.refl (𝟙_ C)).hom ≫ g ≫ (Iso.refl (X ⊗ Xᘁ) ≪≫
      (Iso.refl X ⊗ᵢ Iso.refl (Xᘁ))).inv) = Arrow.mk g := by simp
  refine (congrArg₂ (· ⊔ ·) rfl ((congrArg (Figure.map _) ?_).trans hs)).trans ?_
  · exact Prod.ext rfl (congrArg (fun A => {(_, A)}) hg)
  · simp [Prod.ext_iff, neg_neg, outward]
    norm_num

theorem map_middle (e : X ⟶ Yᘁ) :
    (RibbonDiagramB.coupon (C := C) (FreeMonoidalCategory.of (X, true))
        (FreeMonoidalCategory.of (Y, false)) e).figure.map
          (closingMap ∘ placeMap 0 (1 / 2) (1 / 2) (1 / 4)) =
      (curveBand (planeCurve leftHeight) (0, 1, 0) (-1) (Icc (1 / 4) (3 / 4)) X ∪
          curveBand (planeCurve leftHeight) (0, 1, 0) 1 (Icc (-(3 / 4)) (-(1 / 4))) Y,
        {(unitSquare.domRestrict middleSquare, Arrow.mk e)}) := by
  have hb := image_placed_leg (C := C) (β := 0) (δ := 1 / 2) (a := 1 / 2) (c := 1 / 4)
    (p := 3 / 4) (q := 1 / 2) false (m := Block.one) (y := 1 / 2) (by simp) one_half_pos
    (contDiff_leftHeight.differentiable (by simp)) (fun t => by simp; ring)
    (fun t ht => by
      rw [← neg_sideProfile_bump, closingBump_eq_zero ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      norm_num) (X, true)
  have ht := image_placed_leg (C := C) (β := 0) (δ := 1 / 2) (a := 1 / 2) (c := 1 / 4)
    (p := -(1 / 4)) (q := 1 / 2) true (m := Block.one) (y := 1 / 2) (by simp) one_half_pos
    (contDiff_leftHeight.differentiable (by simp)) (fun t => by simp; ring)
    (fun t ht => by
      rw [← neg_sideProfile_bump, closingBump_eq_zero ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      norm_num) (Y, false)
  have hs := map_square (C := C) (β := 0) (δ := 1 / 2) (a := 1 / 2) (c := 1 / 4)
    (S := middleSquare) (fun q hq => by
      rw [closingMap_square, middleSquare]
      simp only [Prod.mk.injEq, true_and]
      refine ⟨by ring, ?_⟩
      rw [sideProfile_of_le (by linarith [hq.1.2])]
      ring) (Arrow.mk e)
  simp only [figure, places, ends, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
    List.not_mem_nil, or_false, iSup_iSup_eq_left, rowIso, endObjs]
  simp only [Figure.map_sup, hb, ht]
  have he : Arrow.mk ((Iso.refl X).hom ≫ e ≫ (Iso.refl (Yᘁ)).inv) = Arrow.mk e := by simp
  refine (congrArg₂ (· ⊔ ·) rfl
    ((congrArg (fun A => Figure.map _ ((∅, {(_, A)}) : Figure C)) he).trans hs)).trans ?_
  simp [Prod.ext_iff, neg_neg, outward]
  norm_num

theorem map_stop (f : Yᘁ ⊗ Xᘁ ⟶ 𝟙_ C) :
    (RibbonDiagramB.coupon (C := C) ((FreeMonoidalCategory.of (Y, false)).tensor
        (FreeMonoidalCategory.of (X, false))) FreeMonoidalCategory.unit f).figure.map
          (closingMap ∘ placeMap 0 1 (7 / 8) (1 / 8)) =
      (curveBand (planeCurve leftHeight) (0, 1, 0) 1 (Icc (-(7 / 4)) (-(3 / 2))) Y ∪
          curveBand (planeCurve rightHeight) (0, 1, 0) 1 (Icc (-(7 / 4)) (-(3 / 2))) X,
        {(unitSquare.domRestrict stopSquare, Arrow.mk f)}) := by
  have hl := image_placed_leg (C := C) (β := 0) (δ := 1) (a := 7 / 8) (c := 1 / 8)
    (p := -(3 / 2)) (q := 1 / 4) false (m := Block.lHalf.comp Block.one) (y := 1 / 4)
    (by simp [Block.lHalf, Block.app, Block.rect]; norm_num) (by norm_num)
    (contDiff_leftHeight.differentiable (by simp)) (fun t => by simp; ring)
    (fun t ht => by
      rw [← neg_sideProfile_bump, closingBump_of_le (by linarith [ht.1])]
      simp only [Bool.false_eq_true, if_false, one_mul, zero_add]
      ring_nf) (Y, false)
  have hr := image_placed_leg (C := C) (β := 0) (δ := 1) (a := 7 / 8) (c := 1 / 8)
    (p := -(3 / 2)) (q := 1 / 4) false (m := Block.rHalf.comp Block.one) (y := 3 / 4)
    (by simp [Block.rHalf, Block.app, Block.rect]; norm_num) (by norm_num)
    (contDiff_rightHeight.differentiable (by simp)) (fun t => by simp; ring)
    (fun t ht => by
      rw [← neg_sideProfile_sub_bump, closingBump_of_le (by linarith [ht.1])]
      simp only [Bool.false_eq_true, if_false, one_mul, zero_add]
      ring_nf) (X, false)
  have hs := map_square (C := C) (β := 0) (δ := 1) (a := 7 / 8) (c := 1 / 8) (S := stopSquare)
    (fun q _ => by
      rw [closingMap_square, stopSquare]
      simp only [Prod.mk.injEq, true_and]
      exact ⟨by ring, by congr 2; ring⟩) (Arrow.mk f)
  simp only [figure, places, ends, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.zip_cons_cons, List.zip_nil_left, List.mem_cons,
    List.not_mem_nil, or_false, iSup_or, iSup_sup_eq, iSup_iSup_eq_left, iSup_false, iSup_bot,
    sup_bot_eq, rowIso, endObjs, tensorListAppend]
  simp only [Figure.map_sup, hl, hr]
  have hf : Arrow.mk ((Iso.refl (Yᘁ ⊗ Xᘁ) ≪≫ (Iso.refl (Yᘁ) ⊗ᵢ Iso.refl (Xᘁ))).hom ≫ f ≫
      (Iso.refl (𝟙_ C)).inv) = Arrow.mk f := by simp
  refine (congrArg₂ (· ⊔ ·) rfl
    ((congrArg (fun A => Figure.map _ ((∅, {(_, A)}) : Figure C)) hf).trans hs)).trans ?_
  simp [Prod.ext_iff, neg_neg, outward]
  norm_num

/-- The image of the vertical ribbons at the right of the middle coupon. -/
theorem map_straight (X : C) :
    (RibbonDiagramB.id (C := C) (FreeMonoidalCategory.of (X, false))).figure.map
        (closingMap ∘ placeMap (1 / 2) (1 / 2) (1 / 2) (1 / 4)) =
      (curveBand (planeCurve rightHeight) (0, 1, 0) 1 (Icc (-(3 / 4)) (3 / 4)) X, ∅) := by
  rw [image_placed_id (H := rightHeight) (p := 3 / 4) (q := 3 / 2) (by norm_num)
    (contDiff_rightHeight.differentiable (by simp)) (fun t => by ring) (fun t ht => ?_) (X, false)]
  · norm_num [outward]
  · rw [← neg_sideProfile_sub_bump, closingBump_eq_zero ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    norm_num

theorem map_rowA_left (Y : C) :
    (RibbonDiagramB.id (C := C) (FreeMonoidalCategory.of (Y, false))).figure.map
        (closingMap ∘ placeMap 0 (1 / 2) (3 / 4) (1 / 8)) =
      (curveBand (planeCurve leftHeight) (0, 1, 0) 1 (Icc (-(3 / 2)) (-(3 / 4))) Y, ∅) := by
  rw [image_placed_id (H := leftHeight) (p := -(3 / 4)) (q := 3 / 4) (by norm_num)
    (contDiff_leftHeight.differentiable (by simp)) (fun t => by ring) (fun t ht => ?_) (Y, false)]
  · norm_num [outward]
  · rw [← neg_sideProfile_bump, closingBump_eq_zero ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    norm_num

theorem map_rowA_right (X : C) :
    (RibbonDiagramB.id (C := C) (FreeMonoidalCategory.of (X, false))).figure.map
        (closingMap ∘ placeMap (1 / 2) (1 / 2) (3 / 4) (1 / 8)) =
      (curveBand (planeCurve rightHeight) (0, 1, 0) 1 (Icc (-(3 / 2)) (-(3 / 4))) X, ∅) := by
  rw [image_placed_id (H := rightHeight) (p := -(3 / 4)) (q := 3 / 4) (by norm_num)
    (contDiff_rightHeight.differentiable (by simp)) (fun t => by ring) (fun t ht => ?_) (X, false)]
  · norm_num [outward]
  · rw [← neg_sideProfile_sub_bump, closingBump_eq_zero ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    norm_num

/-- **The image of the figure of the closed straight diagram under its chart.** -/
theorem figure_map_closingMap (g : 𝟙_ C ⟶ X ⊗ Xᘁ) (e : X ⟶ Yᘁ) (f : Yᘁ ⊗ Xᘁ ⟶ 𝟙_ C) :
    (closingExpr g e f).figure.map closingMap =
      (curveBand (planeCurve leftHeight) (0, 1, 0) (-1) (Icc (1 / 4) (7 / 4)) X ∪
          curveBand (planeCurve leftHeight) (0, 1, 0) 1 (Icc (-(7 / 4)) (-(1 / 4))) Y ∪
          curveBand (planeCurve rightHeight) (0, 1, 0) 1 (Icc (-(7 / 4)) (7 / 4)) X,
        {(unitSquare.domRestrict startSquare, Arrow.mk g),
          (unitSquare.domRestrict middleSquare, Arrow.mk e),
          (unitSquare.domRestrict stopSquare, Arrow.mk f)}) := by
  have hc : Differentiable ℝ closingMap := contDiff_closingMap.differentiable (by simp)
  have hp : ∀ β δ a c, Differentiable ℝ (placeMap β δ a c) := fun β δ a c =>
    (contDiff_placeMap β δ a c).differentiable (by simp)
  rw [closingExpr]
  simp only [figure.eq_2, figure.eq_3, figure_id_tensor, squeeze_false_eq_placeMap,
    squeeze_true_eq_placeMap, tube_lHalf_eq_placeMap, tube_rHalf_eq_placeMap, Figure.map_sup,
    map_placeMap_placeMap, Figure.map_map (hp _ _ _ _) hc]
  norm_num
  rw [map_start, map_middle, map_straight, map_rowA_left, map_rowA_right, map_stop]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sup, sup_eq_union]
    have e1 : Icc (1 / 4 : ℝ) (7 / 4) = Icc (1 / 4) (3 / 4) ∪ Icc (3 / 4) (7 / 4) :=
      (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
    have e2 : Icc (-(7 / 4) : ℝ) (-(1 / 4)) = Icc (-(7 / 4)) (-(3 / 2)) ∪
        Icc (-(3 / 2)) (-(3 / 4)) ∪ Icc (-(3 / 4)) (-(1 / 4)) := by
      rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    have e3 : Icc (-(7 / 4) : ℝ) (7 / 4) = Icc (-(7 / 4)) (-(3 / 2)) ∪
        Icc (-(3 / 2)) (-(3 / 4)) ∪ Icc (-(3 / 4)) (3 / 4) ∪ Icc (3 / 4) (7 / 4) := by
      rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    rw [e1, e2, e3]
    simp only [curveBand_union]
    ac_rfl
  · simp only [Prod.snd_sup, sup_eq_union, empty_union, union_empty, insert_eq]

end DefectTQFT.ArcBall

end
