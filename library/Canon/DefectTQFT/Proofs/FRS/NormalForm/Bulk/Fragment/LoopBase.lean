/-
The fragment with a straight exit in the disc of an insertion.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.ChartFigure
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Network
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.RingPart

/-!
# The fragment in the disc of an insertion

A network which agrees with the model fragment inside the radius `29 / 10` of an insertion and
shows between `287 / 100` and `47 / 10` only the radius along the middle line shows inside the
radius `47 / 10` the two columns and the sketch without the loop.

## Main definitions

* `DefectTQFT.FRS.BaseRibbon.side`, `DefectTQFT.FRS.LoopRibbon.side`: the two columns of the
  sketches.

## Main results

* `DefectTQFT.FRS.figure_loopBase`, `DefectTQFT.FRS.coupons_loopBase`.
-/

open CategoryTheory MonoidalCategory Set Filter Function
open RibbonGraphB (unitSquare IsSameCoupon)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The two columns of the sketch without a loop. -/
def BaseRibbon.side : BaseRibbon → Option Bool
  | .left => some true
  | .right => some false
  | _ => none

/-- The two columns of the sketch with a loop. -/
def LoopRibbon.side : LoopRibbon → Option Bool
  | .base r => r.side
  | _ => none

/-- The place in the cube of a chart of a loop is the place of the frame. -/
theorem loopPlace_plane (x : ℝ) : -1 + (5 + 1) * loopPlace x = x := by
  rw [loopPlace]
  ring

/-- The columns of a frame lie near the insertion. -/
theorem discSq_slot (above : Bool) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    discSq (columnSlot above * y, y) ≤ 5 := by
  obtain ⟨h0, h1⟩ := hy
  obtain ⟨l0, l2⟩ := lineShift_mem y
  rcases le_or_gt (1 / 2) y with h | h
  · cases above <;>
      simp only [discSq, columnSlot, lineShift_of_ge h, Bool.false_eq_true, if_false, if_true] <;>
      nlinarith
  · cases above <;>
      simp only [discSq, columnSlot, Bool.false_eq_true, if_false, if_true] <;> nlinarith

/-- Where the slice ribbons of the sketch without the loop stand. -/
theorem BaseRibbon.discSq_place (r : BaseRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2)
    (hr : r.side = none) : r = .exit ∨ (r ≠ .exit ∧ discSq (r.place y, y) ≤ 5) := by
  have := chartEps_pos
  have := chartEps_le
  cases r <;> simp only [side, reduceCtorEq] at hr
  case exit => exact Or.inl rfl
  all_goals
    refine Or.inr ⟨by simp, ?_⟩
    simp only [levels, toExit, ExitRibbon.levels, mem_Icc] at hy
    simp only [discSq, place, toExit, ExitRibbon.place,
      lineShift_of_ge (show 1 / 2 ≤ y by linarith [hy.1])]
    nlinarith [hy.1, hy.2]

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ}

namespace BulkFrame

variable {b : X.Bulk} (F : BulkFrame X b)

omit [RightRigidCategory C] in
/-- The inside of a concentric disc in the coordinates of the frame. -/
theorem openPart_shrink_eq {r : ℝ} (hr : 0 < r) (hle : r ≤ F.insertionDisc.radius) :
    (F.insertionDisc.shrink r hr hle).openPart = F '' {q | discSq q < r ^ 2} := by
  have hr' : r ^ 2 ≤ 25 := by rw [F.insertionDisc_spec.2.1] at hle; nlinarith
  have hdom : ∀ {q : ℝ × ℝ}, discSq q ≤ 25 → q ∈ F.dom := fun h =>
    F.rect_subset (mem_frameRect_of_discSq h)
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have hxc := F.insertionDisc.carrier_shrink_subset hr hle
      (Net.Disc.openPart_subset_carrier _ hx)
    rw [F.insertionDisc_spec.2.2.1] at hxc
    obtain ⟨q, hq, rfl⟩ := hxc
    exact ⟨q, ((F.mem_shrink_insertionDisc hr hle (hdom (show discSq q ≤ 25 by
      linarith [show discSq q ≤ 576 / 25 from hq]))).2.1).1 hx, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ((F.mem_shrink_insertionDisc hr hle
      (hdom ((le_of_lt (show discSq q < r ^ 2 from hq)).trans hr'))).2.1).2 hq

omit [RightRigidCategory C] in
/-- A ring of the disc in the coordinates of the frame. -/
theorem openRing_insertionDisc_eq {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ 24 / 5) :
    F.insertionDisc.openRing a c = F '' {q | a ^ 2 < discSq q ∧ discSq q < c ^ 2} := by
  obtain ⟨-, hR, hcar, -, -⟩ := F.insertionDisc_spec
  have key : ∀ q, discSq q ≤ 25 →
      (F q ∈ F.insertionDisc.openRing a c ↔ a ^ 2 < discSq q ∧ discSq q < c ^ 2) := fun q hq => by
    have h := F.rebend_mem_openRing (w := unbend q)
      (by rw [rebend_unbend]; exact F.rect_subset (mem_frameRect_of_discSq hq)) ha hac hc
    rw [rebend_unbend] at h
    exact h
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have hxc : x ∈ F.insertionDisc.carrier :=
      F.insertionDisc.openRing_subset_carrier (hc.trans_eq hR.symm) hx
    rw [hcar] at hxc
    obtain ⟨q, hq, rfl⟩ := hxc
    exact ⟨q, (key q (le_trans (show discSq q ≤ _ from hq) (by norm_num))).1 hx, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (key q (by nlinarith [hq.2])).2 hq

end BulkFrame

omit [RightRigidCategory C] in
theorem isFrameSketch_baseSketch (b : X.Bulk) :
    (baseSketch A (X.bulkField b)).IsFrameSketch b 5 BaseRibbon.side where
  slice r hr := ⟨fun y => by
    cases r <;> simp only [BaseRibbon.side, reduceCtorEq] at hr <;>
      (simp only [baseSketch, loopPlace_plane]; rfl),
    by cases r <;> simp only [BaseRibbon.side, reduceCtorEq] at hr <;> rfl⟩
  column r above hr := by
    cases r <;> simp only [BaseRibbon.side, Option.some.injEq, reduceCtorEq] at hr <;> subst hr <;>
      exact ⟨fun y => loopPlace_plane _, fun _ => rfl, rfl, le_rfl⟩
  columns above := by
    have := chartEps_pos
    refine ⟨(if above then .left else .right : BaseRibbon), ?_, ?_, ?_⟩ <;>
      cases above <;> simp [BaseRibbon.side, baseSketch, BaseRibbon.levels, BaseRibbon.toExit,
        ExitRibbon.levels] <;> linarith

omit [RightRigidCategory C] in
/-- The warp keeps the slice ribbons of the sketch without the loop. -/
theorem frameCurve_baseSketch (b : X.Bulk) {r : BaseRibbon} (hr : r.side = none) {y : ℝ}
    (hy : y ∈ Icc r.levels.1 r.levels.2) :
    (baseSketch A (X.bulkField b)).frameCurve 5 r =ᶠ[𝓝 y] r.place := by
  have hev : ∀ᶠ z in 𝓝 y, warp (r.place z, z) = (r.place z, z) := by
    cases r <;> simp only [BaseRibbon.side, reduceCtorEq] at hr
    case exit =>
      simp only [BaseRibbon.levels, mem_Icc] at hy
      exact mem_of_superset (Ioi_mem_nhds (show 3 / 2 < y by linarith [hy.1])) fun z hz =>
        warp_of_gain (warpGain_eq_zero (Or.inr (by linarith [mem_Ioi.1 hz, chartEps_pos])))
    all_goals
      exact .of_forall fun z => warp_of_weight
        (weights_of_far (by norm_num [BaseRibbon.place, BaseRibbon.toExit, ExitRibbon.place])
          (by norm_num [BaseRibbon.place, BaseRibbon.toExit, ExitRibbon.place])).1
  exact hev.mono fun z hz => by
    simp only [GraphSketch.frameCurve, baseSketch, loopPlace_plane, hz]

omit [RightRigidCategory C] in
/-- Inside the radius `29 / 10` the model has the places of the sketch without the loop. -/
theorem modelPlaces_iff_base (b : X.Bulk) {p : (ℝ × ℝ) × ℝ} (hp : discSq p.1 < 841 / 100) :
    p ∈ modelPlaces slitBend ↔
      p ∈ (baseSketch A (X.bulkField b)).framePlaces 5 9 BaseRibbon.side := by
  have := chartEps_pos
  have := chartEps_le
  obtain ⟨⟨x, y⟩, w⟩ := p
  have hexit : exitPath =ᶠ[𝓝 y] BaseRibbon.exit.place ∨ 59 / 20 ≤ y := by
    rcases lt_or_ge y (59 / 20) with h | h
    · exact Or.inl (mem_of_superset (Iio_mem_nhds h) fun z hz =>
        exitPath_of_le (le_of_lt hz))
    · exact Or.inr h
  have hy2 : y ^ 2 ≤ discSq (x, y) := le_add_of_nonneg_left (sq_nonneg _)
  have hy3 : y < 59 / 20 := by
    dsimp only at hp
    nlinarith
  replace hexit := hexit.resolve_right (not_le.2 hy3)
  constructor
  · rintro ⟨r, ⟨hl, hr⟩, ⟨hys, hy9⟩, hx, hw⟩
    dsimp only at hys hy9 hx hw
    obtain ⟨r', hs, hlev, he⟩ : ∃ r' : BaseRibbon, r'.side = none ∧
        y ∈ Icc r'.levels.1 r'.levels.2 ∧ r.modelPlace slitBend =ᶠ[𝓝 y] r'.place := by
      cases r <;> simp only [ExitRibbon.modelSpan, ExitRibbon.levels, mem_Icc] at hys
      case left => exact absurd rfl hl
      case right => exact absurd rfl hr
      case into =>
        exfalso
        have h := ExitRibbon.discSq_into y
        simp only [ExitRibbon.graphPoint] at h
        rw [← hx] at h
        linarith
      case pairField => exact ⟨.pairField, rfl, hys, .rfl⟩
      case pairEdge => exact ⟨.pairEdge, rfl, hys, .rfl⟩
      case stub => exact ⟨.stub, rfl, hys, .rfl⟩
      case exit => exact ⟨.exit, rfl, ⟨hys.1, by simp only [BaseRibbon.levels]; linarith⟩, hexit⟩
      all_goals (exfalso; linarith [hys.1])
    refine ⟨r', hs, y, ⟨hlev, ?_, by linarith⟩, ?_⟩
    · cases r' <;> simp only [BaseRibbon.side, reduceCtorEq] at hs <;>
        simp only [BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels, mem_Icc] at hlev <;>
        linarith [hlev.1]
    · have e := (frameCurve_baseSketch (A := A) b hs hlev).trans he.symm
      rw [e.self_of_nhds, e.deriv_eq, ← hx, ← hw]
  · rintro ⟨r, hr, y', ⟨hl, hyw⟩, he⟩
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (x = _ ∧ y = _) ∧ w = _ := by
      simpa only [Prod.mk.injEq] using he
    have e := frameCurve_baseSketch (A := A) b hr hl
    rw [e.self_of_nhds, e.deriv_eq]
    change BaseRibbon at r
    cases r <;> simp only [BaseRibbon.side, reduceCtorEq] at hr <;>
      simp only [baseSketch, BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels, mem_Icc] at hl
    case pairField =>
      exact ⟨.pairField, by simp, ⟨hl, by linarith [hyw.1], by linarith⟩, rfl, rfl⟩
    case pairEdge =>
      exact ⟨.pairEdge, by simp, ⟨hl, by linarith [hyw.1], by linarith⟩, rfl, rfl⟩
    case stub => exact ⟨.stub, by simp, ⟨hl, by linarith [hyw.1], by linarith⟩, rfl, rfl⟩
    case exit =>
      refine ⟨.exit, by simp, ⟨⟨hl.1, ?_⟩, by linarith [hl.1], by linarith⟩,
        hexit.self_of_nhds.symm, hexit.deriv_eq.symm⟩
      simp only [ExitRibbon.modelSpan, ExitRibbon.levels]
      linarith

/-- **The figure inside the radius `47 / 10`** of a network with the fragment and the radius. -/
theorem figure_loopBase (h₀ : IsColumnData D F m κ) (b : X.Bulk) {N : Network X}
    (hle : (29 / 10 : ℝ) ≤ (F b).insertionDisc.radius)
    (hin : Network.AgreeOn D.height N (fragmentModel isBend_slitBend h₀)
      ((F b).insertionDisc.shrink (29 / 10) (by norm_num) hle).openPart)
    (hline : {z ∈ N.strandFigure D.height |
        z.1.1 ∈ (F b).insertionDisc.openRing (287 / 100) (47 / 10)} =
      ⋃ y ∈ {y : ℝ | 0 < y ∧ discSq (2, y) ∈ Ioo ((287 / 100) ^ 2) ((47 / 10) ^ 2)},
        (F b).planarClass ((2, y), 0)) :
    {z ∈ N.strandFigure D.height | z.1.1 ∈ F b '' {q | discSq q < 2209 / 100}} =
      {z ∈ (F b).contents D (m b) (κ b)
          ((baseSketch A (X.bulkField b)).framePlaces 5 9 BaseRibbon.side) |
        z.1.1 ∈ F b '' {q | discSq q < 2209 / 100}} := by
  have := chartEps_pos
  have := chartEps_le
  set G := F b
  rw [G.openPart_shrink_eq] at hin
  rw [G.openRing_insertionDisc_eq (by norm_num) (by norm_num) (by norm_num)] at hline
  have hdom : ∀ {q : ℝ × ℝ}, discSq q ≤ 25 → q ∈ G.dom := fun h =>
    G.rect_subset (mem_frameRect_of_discSq h)
  refine Set.ext fun z => and_congr_left fun hz => ?_
  obtain ⟨q, hq, hzq⟩ := hz
  replace hq : discSq q < 2209 / 100 := hq
  have hqd : q ∈ G.dom := hdom (by linarith)
  -- the place of a point of the contents over the disc
  have hplace : ∀ p : (ℝ × ℝ) × ℝ, p.1 ∈ G.dom → z ∈ G.planarClass p → p.1 = q :=
    fun p hp h => G.injOn hp hqd
      ((congrArg Prod.fst (fst_of_mem_pointClass h)).symm.trans hzq.symm)
  by_cases hI : discSq q < 841 / 100
  · -- the fragment
    have hmem : z.1.1 ∈ G '' {q | discSq q < (29 / 10) ^ 2} :=
      ⟨q, lt_of_lt_of_eq hI (by norm_num), hzq⟩
    obtain ⟨hx1, hx2⟩ : q.1 ∈ Icc (-3 : ℝ) 5 ∧ q.2 ∈ Icc (-3 : ℝ) 3 := by
      obtain ⟨l0, l2⟩ := lineShift_mem q.2
      unfold discSq at hI
      refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
    have hcore : z.1.1 ∈ G '' coreRect :=
      ⟨q, ⟨⟨by linarith [hx1.1], by linarith [hx1.2]⟩, by linarith [hx2.1],
        by linarith [hx2.2]⟩, hzq⟩
    have a1 := Set.ext_iff.1 hin.1 z
    have a2 := Set.ext_iff.1 (frameFigure_fragmentModel isBend_slitBend h₀ b) z
    have hcore' : z.1.1 ∈ F b '' coreRect := hcore
    simp only [mem_ofPred_eq, hmem, and_true, hcore'] at a1 a2
    refine (a1.trans a2).trans (or_congr (exists_congr fun p => and_congr_left fun hzp => ?_) .rfl)
    constructor
    · intro hp
      have hpd := G.rect_subset (coreRect_subset (modelPlaces_subset isBend_slitBend hp))
      exact (modelPlaces_iff_base (A := A) b ((hplace p hpd hzp).symm ▸ hI)).1 hp
    · intro hp
      have hpd := (G.framePlaces_mem (m := m b) ⟨by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num⟩ hp).1
      exact (modelPlaces_iff_base (A := A) b ((hplace p hpd hzp).symm ▸ hI)).2 hp
  · -- the radius
    have hmem : z.1.1 ∈ G '' {q | (287 / 100) ^ 2 < discSq q ∧ discSq q < (47 / 10) ^ 2} :=
      ⟨q, ⟨by linarith [not_lt.1 hI, show ((287 : ℝ) / 100) ^ 2 < 841 / 100 by norm_num],
        lt_of_lt_of_eq hq (by norm_num)⟩, hzq⟩
    have a1 := Set.ext_iff.1 hline z
    simp only [mem_ofPred_eq, hmem, and_true, mem_iUnion₂] at a1
    refine a1.trans ⟨?_, ?_⟩
    · rintro ⟨y, ⟨hy0, hy⟩, hzy⟩
      obtain rfl := hplace _ (hdom (le_of_lt (hy.2.trans (by norm_num)))) hzy
      have hyh : 1 / 2 ≤ y := by
        by_contra h
        have hle : discSq (2, y) ≤ 5 := by
          obtain ⟨l0, l2⟩ := lineShift_mem y
          unfold discSq
          nlinarith
        linarith [not_lt.1 hI]
      have hd : discSq (2, y) = y ^ 2 := by simp [discSq, lineShift_of_ge hyh]
      rw [hd] at hI hq
      have hyl : y ∈ Icc (2 : ℝ) (19 / 4) := ⟨by nlinarith [not_lt.1 hI], by nlinarith⟩
      refine Or.inl ⟨_, ⟨BaseRibbon.exit, rfl, y, ⟨hyl, ?_, ?_⟩, ?_⟩, hzy⟩
      · linarith [hyl.1]
      · linarith [hyl.2]
      · have e := (frameCurve_baseSketch (A := A) b (r := .exit) rfl hyl).trans
          (.of_forall fun _ => rfl : BaseRibbon.exit.place =ᶠ[𝓝 y] fun _ => (2 : ℝ))
        rw [e.self_of_nhds, e.deriv_eq, deriv_const]
    · rintro (⟨p, hp, hzp⟩ | ⟨above, s, hs, hzs⟩)
      · have hpq := hplace p (G.framePlaces_mem (m := m b) ⟨by norm_num, by norm_num⟩
          ⟨by norm_num, by norm_num⟩ hp).1 hzp
        obtain ⟨r, hr, y, ⟨hl, hyw⟩, rfl⟩ := hp
        have e := frameCurve_baseSketch (A := A) b hr hl
        rw [e.self_of_nhds] at hpq
        rcases BaseRibbon.discSq_place r hl hr with h | ⟨-, h⟩
        · subst h
          simp only [BaseRibbon.place] at hpq
          subst hpq
          have e2 := e.trans
            (.of_forall fun _ => rfl : BaseRibbon.exit.place =ᶠ[𝓝 y] fun _ => (2 : ℝ))
          rw [e2.self_of_nhds, e2.deriv_eq, deriv_const] at hzp
          have hy2 : (2 : ℝ) ≤ y := hl.1
          refine ⟨y, ⟨by linarith, ?_, ?_⟩, hzp⟩
          · linarith [not_lt.1 hI, show ((287 : ℝ) / 100) ^ 2 < 841 / 100 by norm_num]
          · exact lt_of_lt_of_eq hq (by norm_num)
        · have hpq' : (r.place y, y) = q := hpq
          rw [hpq'] at h
          linarith [not_lt.1 hI]
      · exfalso
        have hs01 := Ioc_subset_Icc_self hs
        have he : (columnSlot above * columnProfile s, columnProfile s) = q := by
          refine G.injOn (G.columnPoint_mem_dom above hs01) hqd ?_
          exact ((congrArg Prod.fst (fst_of_mem_pointClass hzs)).symm.trans hzq.symm)
        have h := discSq_slot above (columnProfile_mem_Icc hs01)
        rw [he] at h
        linarith [not_lt.1 hI]

/-- **The rectangles meeting the disc of radius `47 / 10`.** -/
theorem coupons_loopBase (h₀ : IsColumnData D F m κ) (b : X.Bulk) {N : Network X}
    (hle : (29 / 10 : ℝ) ≤ (F b).insertionDisc.radius)
    (hin : Network.AgreeOn D.height N (fragmentModel isBend_slitBend h₀)
      ((F b).insertionDisc.shrink (29 / 10) (by norm_num) hle).openPart)
    (hcoupon : ∀ c, Disjoint (N.plaque c '' unitSquare)
      ((F b).insertionDisc.openRing (287 / 100) (47 / 10))) :
    {w ∈ N.couponFigure | ∃ q, (w.1 q).1 ∈ F b '' {q | discSq q < 2209 / 100}} =
      {w | ∃ c, w.2 = Arrow.mk ((baseSketch A (X.bulkField b)).morph c) ∧ IsSameCoupon
        (fun q : unitSquare =>
          (F b ((baseSketch A (X.bulkField b)).frameSquare 5 c (q : ℝ × ℝ)), (0 : ℝ))) w.1} := by
  have := chartEps_pos
  have := chartEps_le
  set G := F b
  rw [G.openPart_shrink_eq] at hin
  simp only [G.openRing_insertionDisc_eq (show (0 : ℝ) ≤ 287 / 100 by norm_num)
    (show (287 / 100 : ℝ) < 47 / 10 by norm_num) (show (47 / 10 : ℝ) ≤ 24 / 5 by norm_num)]
    at hcoupon
  set O : Set X.carrier := G '' {q | discSq q < (29 / 10) ^ 2}
  have hOT : O ⊆ G '' {q | discSq q < 2209 / 100} :=
    image_mono fun q hq => lt_trans (show discSq q < (29 / 10) ^ 2 from hq) (by norm_num)
  have hOcore : O ⊆ G '' coreRect := image_mono fun q hq => by
    replace hq : discSq q < (29 / 10) ^ 2 := hq
    obtain ⟨l0, l2⟩ := lineShift_mem q.2
    unfold discSq at hq
    refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  have hsquare : ∀ (c : BaseCoupon) (q : ℝ × ℝ),
      (baseSketch A (X.bulkField b)).frameSquare 5 c q = c.toExit.modelSquare q := fun c q => by
    simp only [GraphSketch.frameSquare, baseSketch, ExitCoupon.modelSquare, loopPlace]
    exact Prod.ext (by ring) (by ring)
  have hsub : ∀ (c : BaseCoupon) {q : ℝ × ℝ}, q ∈ unitSquare →
      G (c.toExit.modelSquare q) ∈ O := fun c q hq => by
    refine mem_image_of_mem _ (lt_of_lt_of_eq ?_ (show (841 / 100 : ℝ) = (29 / 10) ^ 2 by norm_num))
    have h := c.toExit.discSq_rectSet (c.toExit.modelSquare_mem hq)
    cases c <;> exact h
  have a1 := hin.2
  have a2 := frameCoupons_fragmentModel isBend_slitBend h₀ b
  ext w
  constructor
  · rintro ⟨hw, q, p, hp, he⟩
    have hmem : ∃ q, (w.1 q).1 ∈ O := by
      refine ⟨q, p, ?_, he⟩
      by_contra hI
      obtain ⟨c, -, ρ, hρ, -⟩ := id hw
      refine disjoint_left.1 (hcoupon c) (mem_image_of_mem _ (ρ q).2) ⟨p, ⟨?_, ?_⟩, ?_⟩
      · exact lt_of_lt_of_le (by norm_num) (not_lt.1 hI)
      · exact lt_of_lt_of_eq hp (by norm_num)
      · rw [hρ q] at he
        exact he
    obtain ⟨hwm, q', hq'⟩ := (Set.ext_iff.1 a1 w).1 ⟨hw, hmem⟩
    obtain ⟨c, hcm, hsame⟩ := (Set.ext_iff.1 a2 w).1 ⟨hwm, q', hOcore hq'⟩
    obtain ⟨ρ, hρ, -⟩ := id hsame
    rw [hρ q'] at hq'
    obtain ⟨p', hp', he'⟩ := hq'
    have hbox := c.modelSquare_mem (ρ q').2
    obtain rfl := G.injOn (G.rect_subset (mem_frameRect_of_discSq
      (le_of_lt ((show discSq p' < _ from hp').trans (by norm_num)))))
      (G.rect_subset (coreRect_subset (by
        obtain ⟨⟨x1, x2⟩, y1, y2⟩ := hbox
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> cases c <;> simp only [ExitCoupon.rect] at x1 x2 y1 y2 <;>
          linarith))) he'
    have hd := c.discSq_rectSet hbox
    replace hp' : discSq (c.modelSquare (ρ q' : ℝ × ℝ)) < (29 / 10) ^ 2 := hp'
    cases c
    case fan => exact absurd hp' (not_lt.2 (by linarith [hd.1]))
    case leftEdge => exact absurd hp' (not_lt.2 (by linarith [hd.1]))
    case rightEdge =>
      have : (576 / 25 : ℝ) < _ := hd
      exact absurd hp' (not_lt.2 (by linarith))
    case pair => exact ⟨BaseCoupon.pair, hcm, by simp only [hsquare]; exact hsame⟩
    case stub => exact ⟨BaseCoupon.stub, hcm, by simp only [hsquare]; exact hsame⟩
    case stubEdge => exact ⟨BaseCoupon.stubEdge, hcm, by simp only [hsquare]; exact hsame⟩
    case field => exact ⟨BaseCoupon.field, hcm, by simp only [hsquare]; exact hsame⟩
  · rintro ⟨c, hcm, hsame⟩
    change BaseCoupon at c
    simp only [hsquare] at hsame
    obtain ⟨ρ, hρ, -⟩ := id hsame
    let q₀ : unitSquare := ⟨(0, 0), left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩
    have hq₀ : (w.1 q₀).1 ∈ O := by rw [hρ q₀]; exact hsub c (ρ q₀).2
    have hwm : w ∈ (fragmentModel isBend_slitBend h₀).couponFigure :=
      ((Set.ext_iff.1 a2 w).2 ⟨c.toExit, by rw [hcm]; cases c <;> rfl, hsame⟩).1
    exact ⟨((Set.ext_iff.1 a1 w).2 ⟨hwm, q₀, hq₀⟩).1, q₀, hOT hq₀⟩

end DefectTQFT.FRS

end
