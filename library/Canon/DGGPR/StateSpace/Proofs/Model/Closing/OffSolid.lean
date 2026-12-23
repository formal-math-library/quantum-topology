/-
The part of a closing outside the handlebody.
-/
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Cofilling
import Canon.DGGPR.StateSpace.Proofs.Model.Closing.Halves

/-!
# The drawing outside the handlebody

In the frames of a closing the lines over the row rise from the top sheet, the coupon on the
linking feet is lifted over it, and the linking feet go beside, before, behind and through the
holes.  So the drawing of the linking part with lines to the row is a cofilling.

## Main definitions

* `FieldTheoryResults.DGGPR.PointsSatisfy`: a condition on the points of a figure.
* `FieldTheoryResults.DGGPR.IsClear`: figures that land off the handlebody in the frame of a closing.

## Main results

* `FieldTheoryResults.DGGPR.pointsSatisfy_linkPartWith`: conditions on the linking part, layer by layer.
* `FieldTheoryResults.DGGPR.isClear_linkPartWith`, `FieldTheoryResults.DGGPR.isClear_linkPart`: the linking part.
* `FieldTheoryResults.DGGPR.notMem_solid_of_linkDiagram`: a drawing with lines below a clear figure.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TensorCat DGGPR.StateSpace
open LatticeConjectures.Skein LatticeConjectures.Skein.LabelledLanes
open DefectTQFT.HandlebodyModel (HoleFoot Foot footColour linkRow cubePlace layerMap segFigure
  startPlace closeMap closeMap_cubePlace strictMono_cubePlace half_lt_cubePlace labels_linkRow_mem
  restLanes slideLanes stepPath linkArchesAlone capCurve)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable (g : ℕ) (s : Shrink)

/-- A point that the frame of a closing puts off the handlebody, above the bottom of the cube. -/
def IsClearAt (p : ℝ × ℝ × ℝ) : Prop :=
  -(1 / 8) < p.2.2 ∧ closingBend g s (closingStretch g p) ∉ Handlebody.solid g

variable {C : Type u} [Category.{v} C]

/-- The points of a figure satisfy a condition. -/
def PointsSatisfy (Q : ℝ × ℝ × ℝ → Prop) (F : Figure C) : Prop :=
  (∀ z ∈ F.1, Q z.1) ∧ ∀ w ∈ F.2, ∀ q, Q (w.1 q)

/-- **A figure that lands off the handlebody** in the frame of a closing. -/
def IsClear (F : Figure C) : Prop :=
  PointsSatisfy (IsClearAt g s) F

variable {g s}

theorem pointsSatisfy_sup {Q : ℝ × ℝ × ℝ → Prop} {F G : Figure C} (hF : PointsSatisfy Q F)
    (hG : PointsSatisfy Q G) : PointsSatisfy Q (F ⊔ G) :=
  ⟨fun z hz => hz.elim (hF.1 z) (hG.1 z), fun w hw => hw.elim (hF.2 w) (hG.2 w)⟩

theorem pointsSatisfy_map {Q : ℝ × ℝ × ℝ → Prop} {F : Figure C} {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h1 : ∀ z ∈ F.1, Q (h z.1)) (h2 : ∀ w ∈ F.2, ∀ q, Q (h (w.1 q))) :
    PointsSatisfy Q (F.map h) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact h1 z hz
  · rintro _ ⟨w, hw, rfl⟩
    exact h2 w hw

/-! ### The four ways to be off -/

/-- Beside the handlebody. -/
theorem isClearAt_of_far {p : ℝ × ℝ × ℝ} (hu : -(1 / 8) < p.2.2)
    (h : p.2.1 ≤ 1 / (3 * (g : ℝ) + 6)) : IsClearAt g s p :=
  ⟨hu, closingBend_notMem_of_far g s h⟩

/-- Before and behind the handlebody. -/
theorem isClearAt_of_deep {p : ℝ × ℝ × ℝ} (hu : p.2.2 ∈ Ioc (-(1 / 8)) (1 / 2 : ℝ))
    (h : 1 < |(4 * (g : ℝ) + 12) * (p.1 - 1 / 2)|) : IsClearAt g s p := by
  refine ⟨hu.1, closingBend_notMem_of_deep g s ?_⟩
  have hz : (closeMap g (closingStretch g p)).2.2 = (closeMap g p).2.2 := rfl
  have hb : rowBand g p = 0 := rowBand_eq_zero g (Or.inr (by
    show 1 / 2 ≤ |(4 * (g : ℝ) + 12) * (p.1 - 1 / 2)|
    linarith))
  have hY : (closeMap g (closingStretch g p)).2.1 ≤ 0 := by
    have := (strictMono_stretchLevel.monotone hu.2).trans_eq
      (stretchLevel_of_ge (u := 1 / 2) (by norm_num))
    simp only [closeMap, closingStretch, hb, zero_mul, add_zero]
    linarith
  rcases lt_abs.1 h with h | h
  · exact Or.inl (hz.trans_gt h)
  · exact Or.inr ⟨by rw [hz]; show (4 * (g : ℝ) + 12) * (p.1 - 1 / 2) < -1; linarith,
      by rw [hz]; show _ + (4 * (g : ℝ) + 12) * (p.1 - 1 / 2) ≤ _; linarith⟩

/-- Right of the cut the frame of a closing is flat above the stretch. -/
theorem isClearAt_of_ge {p : ℝ × ℝ × ℝ} (hq : 6 / 5 ≤ (closeMap g p).1) (hu : 34 / 100 ≤ p.2.2)
    (h : closeMap g p ∉ Handlebody.solid g) : IsClearAt g s p := by
  refine ⟨by linarith, ?_⟩
  have e : closingStretch g p = p := by
    simp only [closingStretch, rowBand_eq_zero g (Or.inl hq), zero_mul, add_zero,
      stretchLevel_of_ge hu]
  rwa [e, closingBend_of_ge g s hq]

/-- In the middle plane left of the holes, lifted over the top sheet. -/
theorem isClearAt_of_row {p : ℝ × ℝ × ℝ} (hx : p.1 = 1 / 2)
    (hy : p.2.1 ≤ cubePlace g (9 / 10)) (hu : 0 ≤ p.2.2) : IsClearAt g s p := by
  obtain ⟨x, y, u⟩ := p
  obtain rfl : x = 1 / 2 := hx
  refine ⟨by linarith, ?_⟩
  have hq : (closeMap g (1 / 2, y, u)).1 ≤ 1 := by
    have e := closeMap_cubePlace g (1 / 2) (9 / 10) u
    simp only [closeMap] at e ⊢
    have := mul_le_mul_of_nonneg_left (show 2 * y - 1 ≤ 2 * cubePlace g (9 / 10) - 1 by
      linarith [show y ≤ cubePlace g (9 / 10) from hy]) (show (0 : ℝ) ≤ 3 * g + 6 by positivity)
    linarith
  have hb : rowBand g (1 / 2, y, u) = 1 := rowBand_eq_one g hq (by simp [closeMap])
  refine closingBend_notMem_of_lifted g s hq ?_ (by simp [closingStretch, closeMap])
  have h0 := strictMono_stretchLevel.monotone hu
  rw [stretchLevel_of_le (u := 0) (by norm_num)] at h0
  simp only [closeMap, closingStretch, hb, one_mul,
    stretchLift_of_ge (show -(1 / 8) ≤ u by linarith [show 0 ≤ u from hu]), sub_self, mul_zero,
    add_zero]
  linarith

/-! ### The linking part -/

variable (g) in
/-- The starts of the linking feet are beside the handlebody. -/
theorem linkStart_mem {j : ℕ} (hj : j < (labels (linkRow (g + 1))).length) :
    linkStart g j / 2 ∈ Icc 0 (1 / (3 * (g : ℝ) + 6)) := by
  have hm := labels_linkRow_mem.1 (List.getElem_mem hj)
  obtain ⟨a, b⟩ := DefectTQFT.HandlebodyModel.startPlace_mem_link (g := g) hm.1 hm.2
  have : linkStart g j / 2 = startPlace g (labels (linkRow (g + 1)))[j] := by
    rw [linkStart, List.getD_eq_getElem _ _ hj]
    ring
  rw [this]
  exact ⟨(lt_trans (by positivity) a).le, b.le⟩

variable (R : FreeMonoidalCategory (C × Bool)) (X Y : ℕ → C)

theorem half_le_cubePlace : 1 / 2 ≤ cubePlace g (9 / 10) :=
  (half_lt_cubePlace g (by norm_num) (by linarith [g.cast_nonneg (α := ℝ)])).1.le

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The slide of the row and the coupon are in the middle plane over the top sheet. -/
theorem pointsSatisfy_rowPart {Q : ℝ × ℝ × ℝ → Prop}
    (hQ : ∀ p : ℝ × ℝ × ℝ, p.1 = 1 / 2 → p.2.1 ≤ cubePlace g (9 / 10) → 0 ≤ p.2.2 → Q p)
    (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1))) :
    PointsSatisfy Q (rowPart g R _ f) := by
  have hhalf := half_le_cubePlace (g := g)
  refine pointsSatisfy_sup (pointsSatisfy_map ?_ ?_) ?_
  · intro z hz
    obtain ⟨i, -, t, ht, e⟩ := exists_of_mem_slideFigure hz
    rw [e]
    obtain ⟨h1, h2⟩ := slideCurve_mem (m := cubePlace g (9 / 10))
      (a := cubePlace g (Handlebody.rowPlace _ i)) (b := RibbonDiagramB.rowY R i / 2)
      ((strictMono_cubePlace g).monotone (Handlebody.rowPlace_mem _ i).2.le)
      (by linarith [(RibbonDiagramB.rowY_mem R i).2]) t
    exact hQ _ h1 h2 (by simp only [layerMap, slideCurve]; linarith [ht.1])
  · simp [snd_slideFigure]
  have key : ∀ p : ℝ × ℝ × ℝ, p.1 = 1 / 2 → p.2.1 ≤ 1 → 0 ≤ p.2.2 →
      Q (layerMap (1 / 8) (1 / 8) (Block.tube (fun _ => Block.lHalf) p)) :=
    fun p hx hy hu => hQ _
      (by simpa [layerMap, Block.tube, Block.lHalf, Block.app_rect] using hx)
      (by simp [layerMap, Block.tube, Block.lHalf, Block.app_rect]; linarith)
      (by simp [layerMap, Block.tube, Block.lHalf, Block.app_rect]; linarith)
  rw [Figure.map_map ((Block.contDiff_tube contDiff_const).differentiable (by simp))
    (DefectTQFT.HandlebodyModel.differentiable_layerMap _ _)]
  have hleg : ∀ (top : Bool) (y t : ℝ), y ∈ Ioo (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      (RibbonDiagramB.leg top y t).2.1 ≤ 1 ∧ 0 ≤ (RibbonDiagramB.leg top y t).2.2 := by
    intro top y t hy ht
    rw [RibbonDiagramB.leg_apply]
    have a := RibbonDiagramB.legStep_nonneg top t
    have b := RibbonDiagramB.legStep_le_one top t
    refine ⟨?_, ?_⟩
    · show y + _ * _ ≤ 1
      nlinarith [hy.1, hy.2]
    · show 0 ≤ (if top then (2 : ℝ) / 3 else 0) + t / 3
      split_ifs <;> linarith [ht.1]
  refine pointsSatisfy_map ?_ ?_
  · intro z hz
    rw [couponPart, Prod.fst_sup] at hz
    rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · rcases hw with (hw | hw) | hw
      · obtain ⟨j, t, ht, a, -, b, -, c, rfl⟩ :=
          (RibbonDiagramB.mem_iSup_legFigure_iff false R).1 hw
        obtain ⟨hl₁, hl₂⟩ := hleg false _ t (RibbonDiagramB.rowY_mem R j) ht
        exact key _ rfl hl₁ (by simp [squeeze, level]; linarith)
      · obtain ⟨j, t, ht, a, -, b, -, c, rfl⟩ :=
          (RibbonDiagramB.mem_iSup_legFigure_iff true _).1 hw
        obtain ⟨hl₁, hl₂⟩ := hleg true _ t (RibbonDiagramB.rowY_mem _ j) ht
        exact key _ rfl hl₁ (by simp [squeeze, level]; linarith)
      · exact hw.elim
    · obtain ⟨j, -, t, ht, e⟩ := exists_of_mem_slideFigure hw
      have hj : (j : ℕ) < (labels (linkRow (g + 1))).length := by
        simpa [ends_labelRow] using j.2
      have hW : (6 : ℝ) ≤ 3 * g + 6 := by linarith [g.cast_nonneg (α := ℝ)]
      have hstart : linkStart g j ≤ 1 := by
        have := (linkStart_mem g hj).2.trans (one_div_le_one_div_of_le (by norm_num) hW)
        linarith
      obtain ⟨h1, h2⟩ := slideCurve_mem (m := 1) (a := RibbonDiagramB.rowY _ j)
        (b := linkStart g j) (RibbonDiagramB.rowY_mem _ j).2.le hstart t
      refine key _ ?_ ?_ ?_
      · show w.1.1 = 1 / 2
        rw [e, h1]
      · show w.1.2.1 ≤ 1
        rw [e]
        exact h2
      · show 0 ≤ (squeeze true w.1).2.2
        rw [e]
        simp [squeeze, level, slideCurve]
        linarith [ht.1]
  · intro w hw q
    rw [couponPart, Prod.snd_sup] at hw
    rcases hw with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · rcases hv with (hv | hv) | hv
      · simp [RibbonDiagramB.iSup_legFigure_snd] at hv
      · simp [RibbonDiagramB.iSup_legFigure_snd] at hv
      · obtain rfl := mem_singleton_iff.1 hv
        refine key _ rfl ?_ ?_
        · show 1 / 4 + q.1.1 / 2 ≤ 1
          linarith [q.2.1.2]
        · simp [squeeze, level, RibbonDiagramB.square, Set.domRestrict]
          linarith [q.2.2.1]
    · simp [snd_slideFigure] at hv

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The slide of the linking feet is off the handlebody. -/
theorem isClear_linkSlide :
    IsClear g s ((linkSlide g X Y).map (layerMap (3 / 8) (1 / 16))) := by
  refine pointsSatisfy_map ?_ ?_ <;>
    rw [linkSlide, slideLanes, DefectTQFT.HandlebodyModel.figure_stepLanes]
  · rintro z hz
    simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
    obtain ⟨x, hx, t, ht, a, -, b, -, c, rfl⟩ := hz
    obtain ⟨hf, hj⟩ := labels_linkRow_mem.1 hx
    set T := DefectTQFT.HandlebodyModel.stepOut t with hT
    by_cases h1 : T = 1
    · refine isClearAt_of_deep ⟨by simp [layerMap]; linarith [ht.1], ?_⟩ ?_
      · simp [layerMap]
        linarith [ht.2]
      · simpa [layerMap, stepPath, ← hT, h1] using
          DefectTQFT.HandlebodyModel.one_lt_footDepth (g := g) hf
    rcases DefectTQFT.HandlebodyModel.stepAlong_of_stepOut_ne_one h1 with ⟨-, e⟩ | ⟨ht', e⟩
    · refine isClearAt_of_far (by simp [layerMap]; linarith [ht.1]) ?_
      simpa [layerMap, stepPath, e] using
        (DefectTQFT.HandlebodyModel.startPlace_mem_link (g := g) hf hj).2.le
    · obtain ⟨f, j⟩ := x
      have hq : |DefectTQFT.HandlebodyModel.endAbscissa (f, j) - 3 * ((j : ℝ) + 1)| ≤ 3 / 10 := by
        rcases hf with rfl | rfl <;>
          simp [DefectTQFT.HandlebodyModel.endAbscissa, abs_of_pos]
      have hu : 3 / 8 + 1 / 16 * t ∈ Icc (43 / 100 : ℝ) (1 / 2) :=
        ⟨by linarith, by linarith [ht.2]⟩
      have hp := DefectTQFT.HandlebodyModel.closeMap_notMem_of_hole g
        (1 / 2 + T * DefectTQFT.HandlebodyModel.footDepth g (f, j)) hj hq hu
      refine isClearAt_of_ge ?_ (by simp [layerMap]; linarith [ht.1]) ?_
      · simp only [layerMap, stepPath, e, sub_self, zero_mul, zero_add, one_mul]
        rw [DefectTQFT.HandlebodyModel.endPlace, closeMap_cubePlace]
        linarith [(abs_le.1 hq).1, (j : ℕ).cast_nonneg (α := ℝ)]
      · simpa [layerMap, stepPath, e, ← hT, DefectTQFT.HandlebodyModel.endPlace] using hp
  · simp [Prod.snd_iSup, curveFigure]

/-- A condition on the points of the linking feet, layer by layer. -/
theorem pointsSatisfy_feetPart {Q : ℝ × ℝ × ℝ → Prop}
    (hrest : ∀ p : ℝ × ℝ × ℝ, 0 ≤ p.2.2 → p.2.1 ≤ 1 / (3 * (g : ℝ) + 6) → Q p)
    (harch : ∀ p : ℝ × ℝ × ℝ, p.1 = 1 / 2 → 6 / 5 ≤ (closeMap g p).1 → 34 / 100 ≤ p.2.2 →
      closeMap g p ∉ Handlebody.solid g → Q p)
    {Ly : Figure C} (hLy : PointsSatisfy Q (Ly.map (layerMap (3 / 8) (1 / 16)))) :
    PointsSatisfy Q (feetPart g X Y Ly) := by
  refine pointsSatisfy_sup ?_ (pointsSatisfy_sup hLy ?_)
  · refine pointsSatisfy_map ?_ ?_ <;>
      rw [restLanes, DefectTQFT.HandlebodyModel.figure_stepLanes]
    · rintro z hz
      simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨x, hx, t, ht, a, -, b, -, c, rfl⟩ := hz
      refine hrest _ (by simp [layerMap]; linarith [ht.1]) ?_
      have := (DefectTQFT.HandlebodyModel.startPlace_mem_link (g := g)
        (labels_linkRow_mem.1 hx).1 (labels_linkRow_mem.1 hx).2).2.le
      have e : (1 - DefectTQFT.HandlebodyModel.stepAlong t) * startPlace g x +
          DefectTQFT.HandlebodyModel.stepAlong t * startPlace g x = startPlace g x := by ring
      simpa [layerMap, stepPath, e] using this
    · simp [Prod.snd_iSup, curveFigure]
  · have halone : (linkArchesAlone X Y g).diagram.figure =
        (⨆ j : Fin (g + 1), curveFigure (capCurve g .back j) (fun _ => (1, 0, 0)) (outward false)
            (Y j)) :=
      (DefectTQFT.HandlebodyModel.figure_capData X Y g (k := .back)
        (L := labels (linkRow (g + 1))) (l := []) _ _ _ _ _ _ _).trans (by simp [footColour])
    refine pointsSatisfy_map ?_ ?_ <;> rw [halone]
    · rintro z hz
      simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨j, t, ht, a, -, b, -, c, rfl⟩ := hz
      have hcap := DefectTQFT.HandlebodyModel.closeMap_capCurve_notMem (g := g) j.2 ht
      obtain ⟨t0, t1⟩ := DefectTQFT.HandlebodyModel.capTime_mem_Icc .back ht
      have h0 := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le t0)
        (mul_le_of_le_one_right Real.pi_pos.le t1)
      refine harch _ rfl ?_ ?_ hcap
      · simp only [layerMap, capCurve]
        rw [closeMap_cubePlace]
        have hw : DefectTQFT.HandlebodyModel.capWidth .back *
            Handlebody.loopProfile (DefectTQFT.HandlebodyModel.capTime .back t) ≤ 3 / 10 := by
          rw [DefectTQFT.HandlebodyModel.capWidth]
          nlinarith [(abs_le.1 (Handlebody.abs_loopProfile_le
            (DefectTQFT.HandlebodyModel.capTime .back t))).2]
        linarith [(j : ℕ).cast_nonneg (α := ℝ)]
      · simp only [layerMap, capCurve, DefectTQFT.HandlebodyModel.capHeight,
          DefectTQFT.HandlebodyModel.capRise, DefectTQFT.HandlebodyModel.capStart, mul_zero,
          Real.sin_zero, sub_zero]
        linarith
    · simp [Prod.snd_iSup, curveFigure]

/-- A condition on the points of the linking part, layer by layer. -/
theorem pointsSatisfy_linkPartWith {Q : ℝ × ℝ × ℝ → Prop}
    (hrow : ∀ p : ℝ × ℝ × ℝ, p.1 = 1 / 2 → p.2.1 ≤ cubePlace g (9 / 10) → 0 ≤ p.2.2 → Q p)
    (hrest : ∀ p : ℝ × ℝ × ℝ, 0 ≤ p.2.2 → p.2.1 ≤ 1 / (3 * (g : ℝ) + 6) → Q p)
    (harch : ∀ p : ℝ × ℝ × ℝ, p.1 = 1 / 2 → 6 / 5 ≤ (closeMap g p).1 → 34 / 100 ≤ p.2.2 →
      closeMap g p ∉ Handlebody.solid g → Q p)
    (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1))) {Ly : Figure C}
    (hLy : PointsSatisfy Q (Ly.map (layerMap (3 / 8) (1 / 16)))) :
    PointsSatisfy Q (linkPartWith g R X Y f Ly) :=
  pointsSatisfy_sup (pointsSatisfy_rowPart R X Y hrow f)
    (pointsSatisfy_feetPart X Y hrest harch hLy)

/-- **The linking feet land off the handlebody.** -/
theorem isClear_feetPart : IsClear g s (feetPart g X Y (linkSlide g X Y)) :=
  pointsSatisfy_feetPart X Y (fun _ hu => isClearAt_of_far (lt_of_lt_of_le (by norm_num) hu))
    (fun _ _ hq hu h => isClearAt_of_ge hq hu h) (isClear_linkSlide X Y)

/-- **The linking part lands off the handlebody** when its middle layer does. -/
theorem isClear_linkPartWith
    (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1))) {Ly : Figure C}
    (hLy : IsClear g s (Ly.map (layerMap (3 / 8) (1 / 16)))) :
    IsClear g s (linkPartWith g R X Y f Ly) :=
  pointsSatisfy_linkPartWith R X Y (fun _ => isClearAt_of_row)
    (fun _ hu => isClearAt_of_far (lt_of_lt_of_le (by norm_num) hu))
    (fun _ _ hq hu h => isClearAt_of_ge hq hu h) f hLy

/-- **The linking part lands off the handlebody.** -/
theorem isClear_linkPart
    (f : RibbonDiagramB.obj R ⟶ labelObj (footColour X Y) (linkRow (g + 1))) :
    IsClear g s (linkPart g R X Y f) :=
  isClear_linkPartWith R X Y f (isClear_linkSlide X Y)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of the top sheet under the segment for rows. -/
theorem mem_topRegion_of_abs_lt {q : ℝ} (hq : |q| < 9 / 10) :
    (s.scale * q + s.shift, 27 / 10) ∈ topRegion := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hq
  obtain ⟨h3, h4⟩ := abs_le.1 s.abs_shift_le
  have := s.scale_le_one
  have := s.scale_pos
  refine ⟨⟨?_, ?_⟩, by norm_num, by norm_num⟩ <;> dsimp only <;> nlinarith

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The lines over the segment for rows rise from the top sheet. -/
theorem cofillingFrame_notMem_of_abs_lt {q : ℝ} (hq' : |q| < 9 / 10) {τ : ℝ} (hτ : 0 < τ) :
    cofillingFrame g s (1 / 2, cubePlace g q, τ) ∉ Handlebody.solid g := by
  set y := cubePlace g q with hy
  have hc : ∀ x u, (closeMap g (x, y, u)).1 = q := fun x u => closeMap_cubePlace g x q u
  have hb : ∀ u, rowBand g (1 / 2, y, u) = 1 := fun u =>
    rowBand_eq_one g (by rw [hc]; linarith [(abs_lt.1 hq').2]) (by simp [closeMap])
  set F := fun u : ℝ => stretchLevel u + rowBand g (1 / 2, y, u) * (footShare u * 2 +
    (1 - footShare u) * (footLift g - (closeMap g (1 / 2, y, u)).2.2 / 3)) with hF
  have hmono : StrictMono F := strictMono_of_deriv_pos (footStretch_height_pos g (1 / 2) y)
  have h0 : F (-1) = (collarHeightAt g 0 + 57 / 10) / 6 + 3 / 40 := by
    have : footShare (-1) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp only [hF, hb, this, closeMap, footLift]
    ring
  have hlt := hmono (show -1 < 2 * τ - 1 by linarith)
  rw [h0] at hlt
  have e : footSqueeze g (doubleHeight (1 / 2, y, τ)) = (1 / 2, y, 2 * τ - 1) := by
    simp [footSqueeze, doubleHeight]
  have hH : bendHeight g / 20 ≤ collarHeightAt g 0 := by
    have : bendHeight g ≤ collarHeightAt g 0 :=
      (min_le_right _ _).trans ((strictAnti_collarHeightAt g).antitone (by norm_num))
    linarith [bendHeight_pos g]
  set Y' := 6 * (F (2 * τ - 1) - 3 / 40) - 3 with hY'
  show closingBend g s (footStretch g (footSqueeze g (doubleHeight (1 / 2, y, τ)))) ∉ _
  rw [e]
  have : closingBend g s (footStretch g (1 / 2, y, 2 * τ - 1)) =
      (s.scale * q + s.shift, 27 / 10, Y' - 27 / 10) := by
    have hfoot : footStretch g (1 / 2, y, 2 * τ - 1) = (1 / 2, y, F (2 * τ - 1)) := rfl
    have hcm : closeMap g (1 / 2, y, F (2 * τ - 1)) = (q, Y', 0) :=
      Prod.ext (hc _ _) (Prod.ext rfl (by simp [closeMap]))
    rw [hfoot, closingBend, hcm, bendShear, leftCut_of_le (by linarith [(abs_lt.1 hq').2]),
      one_mul, add_zero, bendShift_of_ge g (by rw [hY']; linarith)]
    simp [s.extend_of_abs_le hq'.le]
  rw [this]
  exact notMem_solid_of_above g (mem_topRegion_of_abs_lt hq') (by rw [hY']; linarith)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The lines over the row rise from the top sheet. -/
theorem cofillingFrame_notMem_of_rowPlace {n : ℕ} (i : Fin n) {τ : ℝ} (hτ : 0 < τ) :
    cofillingFrame g s (1 / 2, cubePlace g (Handlebody.rowPlace n i), τ) ∉ Handlebody.solid g :=
  cofillingFrame_notMem_of_abs_lt (abs_rowPlace_lt n i) hτ

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Above the row the frame of the outside is that of the closing. -/
theorem cofillingFrame_squeeze {p : ℝ × ℝ × ℝ} (hp : -(1 / 8) < p.2.2) :
    cofillingFrame g s (squeeze true p) = closingBend g s (closingStretch g p) := by
  have hτ : 7 / 16 < (squeeze true p).2.2 := by
    simp [squeeze, level]
    linarith
  have e : doubleHeight (squeeze true p) = p :=
    Prod.ext rfl (Prod.ext rfl (by simp [doubleHeight, squeeze, level]; ring))
  simp only [(cofillingFrame_eventuallyEq g s hτ).eq_of_nhds, closingFrame, Function.comp_apply, e]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A clear point lands off the handlebody in the frame of the outside. -/
theorem cofillingFrame_squeeze_notMem {p : ℝ × ℝ × ℝ} (hp : IsClearAt g s p) :
    cofillingFrame g s (squeeze true p) ∉ Handlebody.solid g :=
  (cofillingFrame_squeeze hp.1).symm ▸ hp.2

variable (g s) in
/-- **A drawing with lines from the row into a clear figure is off the handlebody.** -/
theorem notMem_solid_of_linkDiagram {B E : Boundary C} (Γ : Diagram B E) {P : Figure C}
    (hΓ : Γ.figure = rowLines g R 0 (1 / 2) ⊔ P.map (squeeze true)) (hP : IsClear g s P) :
    ∀ p ∈ Γ.support ∩ openCube, cofillingFrame g s p ∉ Handlebody.solid g := by
  have hclear := fun p (hp : IsClearAt g s p) => cofillingFrame_squeeze_notMem hp
  rintro p ⟨hp, hcube⟩
  rw [Diagram.support_eq_figure, hΓ] at hp
  rcases hp with ⟨z, hz, rfl⟩ | hp
  · rcases hz with hz | ⟨w, hw, rfl⟩
    · simp only [rowLines, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
      obtain ⟨i, t, ht, a, -, b, -, c, rfl⟩ := hz
      exact cofillingFrame_notMem_of_rowPlace i (by simpa [openCube] using hcube.2.1)
    · exact hclear _ (hP.1 w hw)
  · simp only [mem_iUnion, mem_range, exists_prop] at hp
    obtain ⟨w, hw, q, rfl⟩ := hp
    rcases hw with hw | ⟨w', hw', rfl⟩
    · simp [rowLines, Prod.snd_iSup, segFigure] at hw
    · exact hclear _ (hP.2 w' hw' q)

end FieldTheoryResults.DGGPR

end
