/-
The sketches of a fragment in the chart around the field show the contents of a frame.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.ChartGraphs
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.Bends
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.ModelCuts

/-!
# The sketches in the chart

The chart of space around a field carries the sketch of the field alone to what a prepared network
shows in the slab of the chart, and the sketch of the fragment with one exit to what the model
along the bend of the chart shows there.

## Main definitions

* `DefectTQFT.FRS.fragmentLevel`: the levels of the chart.
* `DefectTQFT.FRS.bareChart`, `DefectTQFT.FRS.exitChart`: the sketches over them.

## Main results

* `DefectTQFT.FRS.image_bareChart`, `DefectTQFT.FRS.image_exitChart`: the ribbons and the squares.
-/

open CategoryTheory MonoidalCategory Set Filter Function
open RibbonGraphB (Figure unitSquare IsSameCoupon)
open DGGPR.Spanning (column columnSlab)
open DefectTQFT.RT (drawingColumn)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The levels of the chart of a fragment. -/
def fragmentLevel : ℝ ≃o ℝ :=
  chartLevelEquiv (show (1 : ℝ) ≤ 11 / 2 by norm_num)

theorem fragmentLevel_apply (t : ℝ) : fragmentLevel t = chartLevel (11 / 2) t :=
  rfl

theorem contDiff_fragmentLevel : ContDiff ℝ ∞ fragmentLevel :=
  contDiff_chartLevel _

theorem fragmentLevel_values :
    fragmentLevel (-1) = 1 - 7 * chartEps ∧ fragmentLevel 0 = 1 - 6 * chartEps ∧
      fragmentLevel 1 = 11 / 2 ∧ fragmentLevel 2 = 11 / 2 + chartEps := by
  simp only [fragmentLevel_apply, chartLevel_one, chartLevel_of_nonpos _ (show (-1 : ℝ) ≤ 0 by
    norm_num), chartLevel_of_nonpos _ (le_refl (0 : ℝ)),
    chartLevel_of_one_le _ (show (1 : ℝ) ≤ 2 by norm_num)]
  exact ⟨by ring, by ring, trivial, by ring⟩

/-- The place in the cube is the place of the frame. -/
theorem framePlace_plane (x : ℝ) : -1 + (9 + 1) * framePlace x = x := by
  rw [framePlace]
  ring

/-- The warp keeps the places of the model, save that it makes the line of the bend of the
chart. -/
theorem ExitRibbon.eventually_warp {r : ExitRibbon} (hr : r ≠ .left ∧ r ≠ .right) {y : ℝ}
    (hy : y ∈ Icc r.levels.1 r.levels.2) :
    ∀ᶠ z in 𝓝 y, warp (r.place z, z) = (r.modelPlace chartBend z, z) := by
  have := chartEps_le
  have := chartEps_pos
  have hfar : ∀ {x : ℝ}, 2 / 5 ≤ |x - 1| → 2 / 5 ≤ |x - 3| → ∀ z, warp (x, z) = (x, z) :=
    fun h1 h3 z => warp_of_weight (weights_of_far h1 h3).1
  have hhigh : 3 / 2 < y → ∀ᶠ z in 𝓝 y, ∀ x, warp (x, z) = (x, z) := fun h =>
    mem_of_superset (Ioi_mem_nhds h) fun z hz x =>
      warp_of_gain (warpGain_eq_zero (Or.inr (by linarith [mem_Ioi.1 hz])))
  cases r <;> simp only [levels, mem_Icc] at hy <;> simp only [place, modelPlace]
  case left => exact absurd rfl hr.1
  case right => exact absurd rfl hr.2
  case into => exact .of_forall fun z => Prod.ext rfl rfl
  case pairField => exact .of_forall (hfar (by norm_num) (by norm_num))
  case pairEdge => exact .of_forall (hfar (by norm_num) (by norm_num))
  case stub => exact .of_forall (hfar (by norm_num) (by norm_num))
  case exit => exact (hhigh (by linarith [hy.1])).mono fun z hz => hz _
  all_goals exact (hhigh (by linarith [hy.1])).mono fun z hz => hz _

/-- Over the column the chart stays in the rectangle of the fragment. -/
theorem chartSpace_mem_coreRect {m : ℝ} {p : ℝ × ℝ × ℝ} (hp : p ∈ column) :
    (chartSpace 9 (11 / 2) m p).1 ∈ coreRect := by
  have hε := chartEps_pos
  have hε' := chartEps_le
  have hmo := (strictMono_chartLevel (show (1 : ℝ) ≤ 11 / 2 by norm_num)).monotone
  have h1 := hmo hp.2.1
  have h2 := hmo hp.2.2
  rw [chartLevel_of_nonpos _ (by norm_num : (-1 : ℝ) ≤ 0)] at h1
  rw [chartLevel_of_one_le _ (by norm_num : (1 : ℝ) ≤ 2)] at h2
  obtain ⟨a1, a2⟩ := plateau_mem_Icc 1 (-1 + (9 + 1) * p.2.1)
  obtain ⟨a3, a4⟩ := plateau_mem_Icc 3 (-1 + (9 + 1) * p.2.1)
  have hgw : |warpGain (chartLevel (11 / 2) p.2.2) * warpWeight (-1 + (9 + 1) * p.2.1)| ≤
      8 * chartEps * 4 := by
    rw [abs_mul]
    refine mul_le_mul (abs_warpGain_le _) ?_ (abs_nonneg _) (by linarith)
    rw [warpWeight, abs_of_nonneg (by positivity)]
    linarith
  obtain ⟨g1, g2⟩ := abs_le.1 hgw
  obtain ⟨x1, x2⟩ := hp.1.2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [chartSpace, warp, chartPlane] <;>
    linarith [x1, x2, h1, h2]

/-- The two columns of the sketch of the field alone. -/
def BareRibbon.side : BareRibbon → Option Bool
  | .left => some true
  | .right => some false
  | _ => none

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X} {b : X.Bulk}
  {m κ : ℝ}

/-- The sketch of the field alone over the levels of the chart. -/
def bareChart (b : X.Bulk) : GraphSketch C :=
  (bareSketch A (X.bulkField b)).precomp fragmentLevel contDiff_fragmentLevel

/-- The sketch of the fragment with one exit over the levels of the chart. -/
def exitChart (b : X.Bulk) : GraphSketch C :=
  (exitSketch A (X.bulkField b)).precomp fragmentLevel contDiff_fragmentLevel

omit [RightRigidCategory C] in
/-- The windows and margins of the sketches over the levels. -/
theorem isWindow_bareChart (b : X.Bulk) :
    (bareChart b).IsWindow 0 1 ∧ (bareChart b).IsStill (-1) 0 ∧ (bareChart b).IsStill 1 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := fragmentLevel_values
  obtain ⟨s1, s2⟩ := isStill_bareSketch A (X.bulkField b)
  exact ⟨(bareSketch A _).isWindow_precomp (by rw [h2, h3]; exact isWindow_bareSketch A _),
    GraphSketch.IsStill.precomp _ (by rw [h1, h2]; exact s1),
    GraphSketch.IsStill.precomp _ (by rw [h3, h4]; exact s2)⟩

omit [RightRigidCategory C] in
theorem isWindow_exitChart (b : X.Bulk) :
    (exitChart b).IsWindow 0 1 ∧ (exitChart b).IsStill (-1) 0 ∧ (exitChart b).IsStill 1 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := fragmentLevel_values
  obtain ⟨s1, s2⟩ := isStill_exitSketch A (X.bulkField b)
  have := chartEps_pos
  exact ⟨(exitSketch A _).isWindow_precomp (by
      rw [h2, h3]
      exact isWindow_exitSketch A _ (by simp [exitLevels]) (by simp [exitLevels]) (by linarith)),
    GraphSketch.IsStill.precomp _ (by rw [h1, h2]; exact s1),
    GraphSketch.IsStill.precomp _ (by rw [h3, h4]; exact s2)⟩

omit [RightRigidCategory C] in
theorem isFrameSketch_bareSketch (b : X.Bulk) :
    (bareSketch A (X.bulkField b)).IsFrameSketch b 9 BareRibbon.side where
  slice r hr := ⟨fun y => by
    have h2 : sliceDepth 2 y = 1 / 2 := sliceDepth_of_far y (by norm_num) (by norm_num)
    cases r <;> simp only [BareRibbon.side, reduceCtorEq] at hr <;>
      (simp only [bareSketch, framePlace_plane]; exact h2.symm),
    by cases r <;> simp only [BareRibbon.side, reduceCtorEq] at hr <;> rfl⟩
  column r above hr := by
    cases r <;> simp only [BareRibbon.side, Option.some.injEq, reduceCtorEq] at hr <;> subst hr <;>
      exact ⟨fun y => framePlace_plane _, fun _ => rfl, rfl, le_rfl⟩
  columns above := by
    have := chartEps_pos
    refine ⟨(if above then .left else .right : BareRibbon), ?_, ?_, ?_⟩ <;>
      cases above <;> simp [BareRibbon.side, bareSketch, BareRibbon.levels] <;> linarith

omit [RightRigidCategory C] in
theorem isFrameSketch_exitSketch (b : X.Bulk) :
    (exitSketch A (X.bulkField b)).IsFrameSketch b 9 ExitRibbon.side where
  slice r hr := ⟨fun y => by
    cases r <;> simp only [ExitRibbon.side, reduceCtorEq] at hr <;>
      (simp only [exitSketch, framePlace_plane]; rfl),
    by cases r <;> simp only [ExitRibbon.side, reduceCtorEq] at hr <;> rfl⟩
  column r above hr := by
    cases r <;> simp only [ExitRibbon.side, Option.some.injEq, reduceCtorEq] at hr <;> subst hr <;>
      exact ⟨fun y => framePlace_plane _, fun _ => rfl, rfl, le_rfl⟩
  columns above := by
    have := chartEps_pos
    refine ⟨(if above then .left else .right : ExitRibbon), ?_, ?_, ?_⟩ <;>
      cases above <;> simp [ExitRibbon.side, exitSketch, ExitRibbon.levels] <;> linarith

omit [RightRigidCategory C] in
/-- Over the levels of the chart the sketch of the field alone has the middle line. -/
theorem framePlaces_bareSketch (b : X.Bulk) {p : (ℝ × ℝ) × ℝ}
    (hp : p.1.2 ∈ Ioo (1 - 7 * chartEps) (11 / 2 + chartEps)) :
    p ∈ (bareSketch A (X.bulkField b)).framePlaces 9 (11 / 2) BareRibbon.side ↔
      p ∈ middlePlaces := by
  have := chartEps_pos
  have := chartEps_le
  have hcurve : ∀ r : BareRibbon, r.side = none →
      (bareSketch A (X.bulkField b)).frameCurve 9 r = fun _ => 2 := fun r hr => funext fun y => by
    have hw : warp (2, y) = (2, y) :=
      warp_of_weight (weights_of_far (by norm_num) (by norm_num)).1
    cases r <;> simp only [BareRibbon.side, reduceCtorEq] at hr <;>
      simp only [GraphSketch.frameCurve, bareSketch, BareRibbon.place, framePlace_plane, hw]
  constructor
  · rintro ⟨r, hr, y, ⟨hy, hy'⟩, rfl⟩
    refine ⟨by rw [hcurve r hr], ?_, by rw [hcurve r hr, deriv_const]⟩
    change BareRibbon at r
    cases r <;> simp only [BareRibbon.side, reduceCtorEq] at hr <;>
      simp only [bareSketch, BareRibbon.levels, mem_Icc] at hy
    exacts [Or.inl ⟨by linarith [hy'.1], hy.2⟩, Or.inr ⟨hy.1, by linarith [hy'.2]⟩]
  · rintro ⟨h2, hy, h0⟩
    obtain ⟨⟨x, y⟩, w⟩ := p
    dsimp only at h2 hy h0 hp
    subst h2 h0
    obtain ⟨r, hr, hl⟩ : ∃ r : BareRibbon, r.side = none ∧ y ∈ Icc r.levels.1 r.levels.2 := by
      rcases hy with hy | hy
      · exact ⟨.into, rfl, ⟨by simp only [BareRibbon.levels]; linarith [hp.1], hy.2⟩⟩
      · exact ⟨.exit, rfl, ⟨hy.1, by simp only [BareRibbon.levels]; linarith [hp.2]⟩⟩
    exact ⟨r, hr, y, ⟨hl, hp⟩, by rw [hcurve r hr, deriv_const]⟩

omit [RightRigidCategory C] in
/-- Over the levels of the chart the sketch of the fragment has the places of the model. -/
theorem framePlaces_exitSketch (b : X.Bulk) {p : (ℝ × ℝ) × ℝ}
    (hp : p.1.2 ∈ Ioo (1 - 7 * chartEps) (11 / 2 + chartEps)) :
    p ∈ (exitSketch A (X.bulkField b)).framePlaces 9 (11 / 2) ExitRibbon.side ↔
      p ∈ modelPlaces chartBend := by
  have := chartEps_pos
  have := chartEps_le
  have hne : ∀ r : ExitRibbon, r.side = none ↔ r ≠ .left ∧ r ≠ .right := fun r => by
    cases r <;> simp [ExitRibbon.side]
  have hcurve : ∀ (r : ExitRibbon) {y : ℝ}, r.side = none → y ∈ Icc r.levels.1 r.levels.2 →
      (exitSketch A (X.bulkField b)).frameCurve 9 r =ᶠ[𝓝 y] r.modelPlace chartBend :=
    fun r y hr hy => (r.eventually_warp ((hne r).1 hr) hy).mono fun z hz => by
      simp only [GraphSketch.frameCurve, exitSketch, framePlace_plane, hz]
  constructor
  · rintro ⟨r, hr, y, ⟨hy, hy'⟩, rfl⟩
    have he := hcurve r hr hy
    refine ⟨r, (hne r).1 hr, ⟨?_, by linarith [hy'.1], by linarith [hy'.2]⟩, he.self_of_nhds,
      he.deriv_eq⟩
    obtain ⟨h1, h2⟩ := hy
    change ExitRibbon at r
    cases r <;> simp only [ExitRibbon.side, reduceCtorEq] at hr <;> refine ⟨?_, ?_⟩ <;>
      simp only [exitSketch, ExitRibbon.levels, ExitRibbon.modelSpan] at h1 h2 ⊢ <;>
      first | assumption | linarith [hy'.1, hy'.2]
  · rintro ⟨r, hr, ⟨hy, -⟩, hx, hw⟩
    obtain ⟨⟨x, y⟩, w⟩ := p
    dsimp only at hy hx hw hp
    have hl : y ∈ Icc r.levels.1 r.levels.2 := by
      obtain ⟨h1, h2⟩ := hy
      refine ⟨?_, ?_⟩ <;> cases r <;>
        simp only [ExitRibbon.levels, ExitRibbon.modelSpan] at h1 h2 ⊢ <;>
        first | assumption | exact absurd rfl hr.1 | exact absurd rfl hr.2 |
          linarith [hp.1, hp.2]
    have he := hcurve r ((hne r).2 hr) hl
    exact ⟨r, (hne r).2 hr, y, ⟨hl, hp⟩, by rw [he.self_of_nhds, he.deriv_eq, ← hx, ← hw]⟩

namespace BulkFrame

variable (F : BulkFrame X b)

omit [RightRigidCategory C] in
/-- The chart carries the column into the rectangle. -/
theorem fst_mem_core {p : ℝ × ℝ × ℝ} (hp : p ∈ column) :
    (F.fragmentMap 9 (11 / 2) m p).1 ∈ F '' coreRect :=
  mem_image_of_mem _ (chartSpace_mem_coreRect hp)

/-- **The sketch of the field alone shows the middle line and the columns.** -/
theorem image_bareChart (hm : 0 < m) :
    (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F.fragmentMap 9 (11 / 2) m)
        (drawingColumn ((bareChart b).row 0 (isWindow_bareChart b).1.low)
          ((bareChart b).row 1 (isWindow_bareChart b).1.high)
          ((bareChart b).diagram (isWindow_bareChart b).1).figure)).1 =
      {z ∈ F.contents D m κ middlePlaces |
        z.1 ∈ F.fragmentMap 9 (11 / 2) m '' columnSlab} := by
  obtain ⟨hS, hlo, hhi⟩ := isWindow_bareChart b
  refine (F.image_frameSketch (D := D) (κ := κ) (isFrameSketch_bareSketch b)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hm hS hlo hhi).trans
    (F.contents_slab_congr ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (fun p hp => (F.framePlaces_mem (m := m) ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ hp).1)
      (fun p hp => F.rect_subset (coreRect_subset (middlePlaces_subset hp)))
      fun p hp => framePlaces_bareSketch b hp)

/-- **The sketch of the fragment shows the model along the bend of the chart.** -/
theorem image_exitChart (hm : 0 < m) :
    (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F.fragmentMap 9 (11 / 2) m)
        (drawingColumn ((exitChart b).row 0 (isWindow_exitChart b).1.low)
          ((exitChart b).row 1 (isWindow_exitChart b).1.high)
          ((exitChart b).diagram (isWindow_exitChart b).1).figure)).1 =
      {z ∈ F.contents D m κ (modelPlaces chartBend) |
        z.1 ∈ F.fragmentMap 9 (11 / 2) m '' columnSlab} := by
  obtain ⟨hS, hlo, hhi⟩ := isWindow_exitChart b
  refine (F.image_frameSketch (D := D) (κ := κ) (isFrameSketch_exitSketch b)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ hm hS hlo hhi).trans
    (F.contents_slab_congr ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (fun p hp => (F.framePlaces_mem (m := m) ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ hp).1)
      (fun p hp => F.rect_subset (coreRect_subset (modelPlaces_subset isBend_chartBend hp)))
      fun p hp => framePlaces_exitSketch b hp)

omit [RightRigidCategory C] in
/-- The warp and the lift keep the levels from `1` on. -/
theorem warp_keep_high {x v : ℝ} (h : 1 ≤ v) :
    warp (x, v) = (x, v) ∧ liftProfile v * liftWeight x = 0 :=
  ⟨warp_of_gain (warpGain_eq_zero (Or.inr (by linarith [chartEps_pos]))),
    by rw [liftProfile_of_one_le h, zero_mul]⟩

/-- **The sketch of the field alone has the square of the field.** -/
theorem coupons_bareChart :
    (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F.fragmentMap 9 (11 / 2) m)
        (drawingColumn ((bareChart b).row 0 (isWindow_bareChart b).1.low)
          ((bareChart b).row 1 (isWindow_bareChart b).1.high)
          ((bareChart b).diagram (isWindow_bareChart b).1).figure)).2 =
      {w | ∃ _ : Unit,
        w.2 = Arrow.mk ((α_ (X.bulkLeft b) A (X.bulkRight b)).inv ≫ X.bulkField b) ∧
        IsSameCoupon
          (fun q : unitSquare => (F (4 * (q : ℝ × ℝ).1, 1 + (q : ℝ × ℝ).2), (0 : ℝ))) w.1} := by
  have := chartEps_pos
  refine (F.coupons_frameSketch (S := bareSketch A (X.bulkField b)) (by norm_num) m
    (isWindow_bareChart b).1 (fun _ => ⟨by simp only [bareSketch]; linarith,
      by simp only [bareSketch]; norm_num⟩) fun _ x _ v hv => warp_keep_high hv.1).trans ?_
  refine Set.ext fun w => exists_congr fun _ => and_congr_right fun _ => Iff.of_eq ?_
  congr 1
  funext q
  simp only [GraphSketch.frameSquare, bareSketch, framePlace]
  exact Prod.ext (congrArg F (Prod.ext (by ring) (by ring))) rfl

/-- **The sketch of the fragment has the seven squares of the model.** -/
theorem coupons_exitChart :
    (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F.fragmentMap 9 (11 / 2) m)
        (drawingColumn ((exitChart b).row 0 (isWindow_exitChart b).1.low)
          ((exitChart b).row 1 (isWindow_exitChart b).1.high)
          ((exitChart b).diagram (isWindow_exitChart b).1).figure)).2 =
      {w | ∃ c : ExitCoupon, w.2 = Arrow.mk ((exitSketch A (X.bulkField b)).morph c) ∧
        IsSameCoupon (fun q : unitSquare => (F (c.modelSquare (q : ℝ × ℝ)), (0 : ℝ))) w.1} := by
  have := chartEps_pos
  have := chartEps_le
  refine (F.coupons_frameSketch (S := exitSketch A (X.bulkField b)) (by norm_num) m
    (isWindow_exitChart b).1 (fun c => ?_) fun c x hx v hv => ?_).trans ?_
  · change ExitCoupon at c
    constructor <;> cases c <;> simp only [exitSketch, ExitCoupon.rect] <;> linarith
  · change ExitCoupon at c
    rcases le_or_gt 1 v with hv1 | hv1
    · exact warp_keep_high hv1
    · simp only [exitSketch, framePlace, mem_Icc] at hx hv
      have hw := weights_of_far (x := -1 + (9 + 1) * x)
        (le_abs.2 (Or.inl (by
          cases c <;> simp only [ExitCoupon.rect] at hx hv ⊢ <;> linarith [hx.1, hx.2, hv.1])))
        (le_abs.2 (Or.inr (by
          cases c <;> simp only [ExitCoupon.rect] at hx hv ⊢ <;> linarith [hx.1, hx.2, hv.1])))
      exact ⟨warp_of_weight hw.1, by rw [hw.2, mul_zero]⟩
  refine Set.ext fun w => exists_congr fun c => and_congr_right fun _ => Iff.of_eq ?_
  congr 1
  funext q
  simp only [GraphSketch.frameSquare, exitSketch, ExitCoupon.modelSquare, framePlace]
  exact Prod.ext (congrArg F (Prod.ext (by ring) (by ring))) rfl

end BulkFrame

end DefectTQFT.FRS

end
