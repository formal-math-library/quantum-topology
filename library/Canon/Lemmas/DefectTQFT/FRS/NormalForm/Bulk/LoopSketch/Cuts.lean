/-
Cuts of the sketches of a loop around a fragment.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.ModelCuts
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Models

/-!
# Cuts of the sketches of a loop

Both sketches are cut at the bottom and at the top level of the chart, where they show the same,
and between any two of their events.

## Main results

* `DefectTQFT.FRS.isWindow_baseSketch`, `DefectTQFT.FRS.isWindow_loopSketch`: the windows.
* `DefectTQFT.FRS.isStill_baseSketch`, `DefectTQFT.FRS.isStill_loopSketch`: straight margins.
* `DefectTQFT.FRS.row_loopSketch_low`, `DefectTQFT.FRS.row_loopSketch_high`: equal ends.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The levels at which the sketches are cut: the bottom of the chart; after the pair of the
loop, its crossings, the pair, the one-legged vertex, its edge, the field, the vertex with four
legs and each of the three edges. -/
def loopLevels : Set ℝ :=
  {1 - 6 * chartEps, 1 - 57 / 10 * chartEps, 1 - 51 / 10 * chartEps, 1 - 23 / 5 * chartEps,
    1 - 4 * chartEps, 1 - 16 / 5 * chartEps, 29 / 10, 243 / 80, 25 / 8, 129 / 40, 17 / 5}

theorem loopLevels_bounds {a : ℝ} (ha : a ∈ loopLevels) :
    1 - 6 * chartEps ≤ a ∧ a ≤ 17 / 5 := by
  have := chartEps_pos
  have := chartEps_le
  simp only [loopLevels, mem_insert_iff, mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> linarith

/-- The gaps between the levels in which ribbons move. -/
theorem loopLevels_gaps {a : ℝ} (ha : a ∈ loopLevels) :
    (a ≤ 2 → a ≤ 1 - 16 / 5 * chartEps) ∧ (1 < a → 29 / 10 ≤ a) ∧
      (a ≤ 1 - 57 / 10 * chartEps ∨ 1 - 51 / 10 * chartEps ≤ a) ∧
      (a ≤ 29 / 10 ∨ 243 / 80 ≤ a) := by
  have := chartEps_pos
  have := chartEps_le
  simp only [loopLevels, mem_insert_iff, mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨fun h => ?_, fun h => ?_, ?_, ?_⟩ <;>
    first
      | linarith
      | exact Or.inl (by linarith)
      | exact Or.inr (by linarith)

/-- A place constant near a level, off the slots or above the level `1`, is vertical. -/
theorem vertical_loopPlace {g : ℝ → ℝ} {a x : ℝ} (hg : ∀ᶠ y in 𝓝 a, g y = x)
    (hx : 2 / 5 ≤ |x - 1| ∧ 2 / 5 ≤ |x - 3| ∨ 1 < a) :
    sliceDepth (g a) a = 1 / 2 ∧
      ∀ᶠ y in 𝓝 a, loopPlace (g y) = loopPlace (g a) ∧
        sliceDepth (g y) y = sliceDepth (g a) a :=
  (vertical_of_const hg hx).imp_right fun h =>
    h.mono fun _ hy => ⟨congrArg loopPlace (framePlace_inj.1 hy.1), hy.2⟩

/-- At the levels the ribbons without the loop are vertical. -/
theorem BaseRibbon.vertical {a : ℝ} (ha : a ∈ loopLevels) (r : BaseRibbon)
    (h1 : r.levels.1 < a) (h2 : a < r.levels.2) :
    r.depth a = 1 / 2 ∧ ∀ᶠ y in 𝓝 a,
      loopPlace (r.place y) = loopPlace (r.place a) ∧ r.depth y = r.depth a := by
  have := chartEps_pos
  have := chartEps_le
  obtain ⟨g1, g2, -, -⟩ := loopLevels_gaps ha
  have hb := (loopLevels_bounds ha).1
  cases r <;> simp only [levels, toExit, ExitRibbon.levels] at h1 h2 <;>
    simp only [BaseRibbon.depth, BaseRibbon.place, toExit, ExitRibbon.place]
  case left =>
    have hc := eventually_warpedPath true (a := a)
      ⟨by linarith, by linarith [g1 (by linarith)]⟩
    exact ⟨trivial, hc.mono fun y hy => ⟨by rw [hy, hc.self_of_nhds], trivial⟩⟩
  case right =>
    have hc := eventually_warpedPath false (a := a)
      ⟨by linarith, by linarith [g1 (by linarith)]⟩
    exact ⟨trivial, hc.mono fun y hy => ⟨by rw [hy, hc.self_of_nhds], trivial⟩⟩
  case pairField | exit =>
    exact (vertical_loopPlace (a := a) (g := fun _ => 2) (x := 2) (.of_forall fun _ => rfl)
      (Or.inl ⟨by norm_num, by norm_num⟩)).imp_right fun h => h.mono fun _ hy => ⟨trivial, hy.2⟩
  case pairEdge =>
    exact (vertical_loopPlace (a := a) (g := fun _ => 11 / 5) (x := 11 / 5)
      (.of_forall fun _ => rfl) (Or.inl ⟨by norm_num, by norm_num⟩)).imp_right fun h =>
        h.mono fun _ hy => ⟨trivial, hy.2⟩
  case stub =>
    exact (vertical_loopPlace (a := a) (g := fun _ => 12 / 5) (x := 12 / 5)
      (.of_forall fun _ => rfl) (Or.inl ⟨by norm_num, by norm_num⟩)).imp_right fun h =>
        h.mono fun _ hy => ⟨trivial, hy.2⟩

/-- Near a level the width of the loop is constant, and its sides are off the slots. -/
theorem eventually_loopWidth {a : ℝ} (ha : a ∈ loopLevels) :
    ∃ w, (∀ᶠ y in 𝓝 a, loopWidth y = w) ∧
      ((2 / 5 ≤ |2 - w - 1| ∧ 2 / 5 ≤ |2 - w - 3|) ∧
        (2 / 5 ≤ |2 + w - 1| ∧ 2 / 5 ≤ |2 + w - 3|) ∨ 1 < a) := by
  have := chartEps_pos
  obtain ⟨g1, g2, g3, -⟩ := loopLevels_gaps ha
  rcases le_or_gt a 2 with h | h
  · have hle := g1 h
    rcases g3 with g3 | g3
    · refine ⟨1 / 10, mem_of_superset (Iio_mem_nhds (show a < 1 - 28 / 5 * chartEps by linarith))
        fun y hy => loopWidth_of_le (le_of_lt hy), Or.inl ?_⟩
      norm_num
    · have hs : 29 / 10 ≤ √(861 / 100 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
      refine ⟨√(861 / 100), mem_of_superset (Ioo_mem_nhds
        (show 1 - 26 / 5 * chartEps < a by linarith) (show a < 1 by linarith))
          fun y hy => loopWidth_of_band hy.1.le hy.2.le, Or.inl ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
  · have h29 := g2 (by linarith)
    exact ⟨2, mem_of_superset (Ioi_mem_nhds (show (14 / 5 : ℝ) < a by linarith))
      fun y hy => loopWidth_of_ge (le_of_lt hy), Or.inr (by linarith)⟩

/-- At the levels every ribbon is vertical. -/
theorem LoopRibbon.vertical {a : ℝ} (ha : a ∈ loopLevels) (r : LoopRibbon)
    (h1 : r.levels.1 < a) (h2 : a < r.levels.2) :
    r.depth a = 1 / 2 ∧ ∀ᶠ y in 𝓝 a, loopPlace (r.place y) = loopPlace (r.place a) ∧
      r.depth y = r.depth a := by
  obtain ⟨-, -, -, g4⟩ := loopLevels_gaps ha
  obtain ⟨w, hw, hoff⟩ := eventually_loopWidth ha
  cases r
  case base b =>
    obtain ⟨e1, e2⟩ := levels_base_le b
    cases b
    case exit =>
      have hexit : ∀ x, (∀ᶠ y in 𝓝 a, exitPath y = x) →
          sliceDepth (exitPath a) a = 1 / 2 ∧ ∀ᶠ y in 𝓝 a,
            loopPlace (exitPath y) = loopPlace (exitPath a) ∧
              sliceDepth (exitPath y) y = sliceDepth (exitPath a) a := fun x hx =>
        vertical_loopPlace hx (Or.inr (by simp only [levels] at h1; linarith))
      rcases g4 with g4 | g4
      · exact hexit 2 (mem_of_superset (Iio_mem_nhds (show a < 59 / 20 by linarith))
          fun y hy => exitPath_of_le (le_of_lt hy))
      · exact hexit 1 (mem_of_superset (Ioi_mem_nhds (show 3 < a by linarith))
          fun y hy => exitPath_of_ge (le_of_lt hy))
    all_goals exact BaseRibbon.vertical ha _ (e1 ▸ h1) (h2.trans_le e2)
  case armLeft =>
    exact vertical_loopPlace (g := fun y => 2 - loopWidth y) (x := 2 - w)
      (hw.mono fun y hy => by rw [hy]) (hoff.imp_left And.left)
  case armRight =>
    exact vertical_loopPlace (g := fun y => 2 + loopWidth y) (x := 2 + w)
      (hw.mono fun y hy => by rw [hy]) (hoff.imp_left And.right)
  all_goals
    simp only [levels] at h1
    exact (vertical_loopPlace (a := a) (.of_forall fun _ => rfl)
      (Or.inr (by linarith))).imp_right fun h => h.mono fun _ hy => ⟨rfl, hy.2⟩

theorem LoopRibbon.ends {a : ℝ} (ha : a ∈ loopLevels) (r : LoopRibbon) :
    r.levels.1 ≠ a ∧ r.levels.2 ≠ a := by
  have := chartEps_pos
  have := chartEps_le
  simp only [loopLevels, mem_insert_iff, mem_singleton_iff] at ha
  rcases r with b | _ | _ | _ | _ | _ | _
  all_goals try cases b
  all_goals
    simp only [levels, BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels]
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem LoopCoupon.notMem {a : ℝ} (ha : a ∈ loopLevels) (c : LoopCoupon) :
    a ∉ Icc c.rect.2.1 c.rect.2.2 := by
  have := chartEps_pos
  have := chartEps_le
  simp only [loopLevels, mem_insert_iff, mem_singleton_iff] at ha
  rcases c with c | _ | _ | _ | _ | _
  all_goals try cases c
  all_goals
    simp only [rect, BaseCoupon.toExit, ExitCoupon.rect, mem_Icc, not_and_or, not_le]
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact Or.inl (by linarith)
        | exact Or.inr (by linarith)

theorem BaseRibbon.ends {a : ℝ} (ha : a ∈ loopLevels) (r : BaseRibbon) :
    r.levels.1 ≠ a ∧ r.levels.2 ≠ a := by
  have h0 := (LoopRibbon.base r).ends ha
  cases r
  case exit =>
    refine ⟨h0.1, fun h => ?_⟩
    change (19 / 4 : ℝ) = a at h
    linarith [(loopLevels_bounds ha).2]
  all_goals exact h0

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A] {U V : C}
  (f : (U ⊗ A) ⊗ V ⟶ A)

theorem isCut_baseSketch {a : ℝ} (ha : a ∈ loopLevels) : (baseSketch A f).IsCut a :=
  ⟨BaseRibbon.ends ha, fun c => LoopCoupon.notMem ha (.base c), BaseRibbon.vertical ha⟩

theorem isCut_loopSketch {a : ℝ} (ha : a ∈ loopLevels) : (loopSketch A f).IsCut a :=
  ⟨LoopRibbon.ends ha, LoopCoupon.notMem ha, LoopRibbon.vertical ha⟩

theorem BaseRibbon.attached_start (r : BaseRibbon) :
    r.levels.1 = 1 - 8 * chartEps ∨ ∃ c : BaseCoupon, r ∈ c.above := by
  cases r
  exacts [Or.inl rfl, Or.inl rfl, Or.inr ⟨.pair, by decide⟩, Or.inr ⟨.pair, by decide⟩,
    Or.inr ⟨.stub, by decide⟩, Or.inr ⟨.field, by decide⟩]

theorem BaseRibbon.attached_finish (r : BaseRibbon) :
    r.levels.2 = 19 / 4 ∨ ∃ c : BaseCoupon, r ∈ c.below := by
  cases r
  exacts [Or.inr ⟨.field, by decide⟩, Or.inr ⟨.field, by decide⟩, Or.inr ⟨.field, by decide⟩,
    Or.inr ⟨.stubEdge, by decide⟩, Or.inr ⟨.stubEdge, by decide⟩, Or.inl rfl]

theorem LoopRibbon.attached_start (r : LoopRibbon) :
    r.levels.1 = 1 - 8 * chartEps ∨ ∃ c : LoopCoupon, r ∈ c.above := by
  cases r
  case base b =>
    rcases b.attached_start with h | ⟨c, hc⟩
    · exact Or.inl ((levels_base_le b).1.trans h)
    · exact Or.inr ⟨.base c, List.mem_map_of_mem hc⟩
  exacts [Or.inr ⟨.loopPair, by decide⟩, Or.inr ⟨.loopPair, by decide⟩,
    Or.inr ⟨.fan, by decide⟩, Or.inr ⟨.fan, by decide⟩, Or.inr ⟨.fan, by decide⟩,
    Or.inr ⟨.fan, by decide⟩]

theorem LoopRibbon.attached_finish (r : LoopRibbon) :
    r.levels.2 = 19 / 4 ∨ ∃ c : LoopCoupon, r ∈ c.below := by
  cases r
  case base b =>
    cases b
    case exit => exact Or.inr ⟨.edgeExit, by decide⟩
    case left | right | pairField => exact Or.inr ⟨.base .field, by decide⟩
    all_goals exact Or.inr ⟨.base .stubEdge, by decide⟩
  exacts [Or.inr ⟨.edgeLeft, by decide⟩, Or.inr ⟨.edgeRight, by decide⟩,
    Or.inr ⟨.edgeExit, by decide⟩, Or.inr ⟨.edgeLeft, by decide⟩, Or.inl rfl,
    Or.inr ⟨.edgeRight, by decide⟩]

/-- The windows without the loop. -/
theorem isWindow_baseSketch {a b : ℝ} (ha : a ∈ loopLevels) (hb : b ∈ loopLevels) (hab : a < b) :
    (baseSketch A f).IsWindow a b where
  lt := hab
  low := isCut_baseSketch A f ha
  high := isCut_baseSketch A f hb
  attached_start r h1 _ := r.attached_start.resolve_left fun h => by
    change a < r.levels.1 at h1
    linarith [(loopLevels_bounds ha).1, chartEps_pos]
  attached_finish r _ h2 := r.attached_finish.resolve_left fun h => by
    change r.levels.2 < b at h2
    linarith [(loopLevels_bounds hb).2]

/-- The windows with the loop. -/
theorem isWindow_loopSketch {a b : ℝ} (ha : a ∈ loopLevels) (hb : b ∈ loopLevels) (hab : a < b) :
    (loopSketch A f).IsWindow a b where
  lt := hab
  low := isCut_loopSketch A f ha
  high := isCut_loopSketch A f hb
  attached_start r h1 _ := r.attached_start.resolve_left fun h => by
    change a < r.levels.1 at h1
    linarith [(loopLevels_bounds ha).1, chartEps_pos]
  attached_finish r _ h2 := r.attached_finish.resolve_left fun h => by
    change r.levels.2 < b at h2
    linarith [(loopLevels_bounds hb).2]

/-- In the lower margin there are the two vertical ribbons only. -/
theorem LoopRibbon.low_margin {r : LoopRibbon} {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2)
    (h : y ≤ 1 - 6 * chartEps) : r = .base .left ∨ r = .base .right := by
  have := chartEps_pos
  have := chartEps_le
  rcases r with b | _ | _ | _ | _ | _ | _
  all_goals try cases b
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr rfl
    | (simp only [levels, BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels, mem_Icc] at hy
       exfalso
       linarith [hy.1])

/-- In the upper margin there is the exit only. -/
theorem LoopRibbon.high_margin {r : LoopRibbon} {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2)
    (h : 17 / 5 ≤ y) : r = .out := by
  have := chartEps_pos
  have := chartEps_le
  rcases r with b | _ | _ | _ | _ | _ | _
  all_goals try cases b
  all_goals first
    | rfl
    | (simp only [levels, BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels, mem_Icc] at hy
       exfalso
       linarith [hy.2])

/-- Below and above the chart the sketch without the loop is straight. -/
theorem isStill_baseSketch :
    (baseSketch A f).IsStill (1 - 7 * chartEps) (1 - 6 * chartEps) ∧
      (baseSketch A f).IsStill (17 / 5) (17 / 5 + chartEps) := by
  have := chartEps_pos
  have := chartEps_le
  constructor <;> intro r y hy hlt <;> change y ∈ Icc r.levels.1 r.levels.2 at hy
  · show r.levels.1 ≤ _ ∧ _ ≤ r.levels.2 ∧ ∀ y' ∈ Icc (1 - 7 * chartEps) (1 - 6 * chartEps),
      loopPlace (r.place y') = loopPlace (r.place y) ∧ r.depth y' = 1 / 2
    obtain ⟨e1, e2, -⟩ := margins_eq (Ioo_subset_Icc_self hlt)
    cases r <;> simp only [BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels, mem_Icc] at hy
    case left | right =>
      refine ⟨by simp only [BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels]; linarith,
        by simp only [BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels]; linarith,
        fun y' hy' => ?_⟩
      obtain ⟨f1, f2, -⟩ := margins_eq hy'
      simp only [BaseRibbon.place, BaseRibbon.depth, BaseRibbon.toExit, ExitRibbon.place, e1, e2,
        f1, f2, and_self]
    all_goals exfalso; linarith [hy.1, hlt.2]
  · show r.levels.1 ≤ _ ∧ _ ≤ r.levels.2 ∧ ∀ y' ∈ Icc (17 / 5 : ℝ) (17 / 5 + chartEps),
      loopPlace (r.place y') = loopPlace (r.place y) ∧ r.depth y' = 1 / 2
    cases r <;> simp only [BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels, mem_Icc] at hy
    case exit =>
      exact ⟨by simp only [BaseRibbon.levels]; norm_num,
        by simp only [BaseRibbon.levels]; linarith,
        fun y' hy' => ⟨rfl, sliceDepth_of_one_le _ (by linarith [hy'.1])⟩⟩
    all_goals exfalso; linarith [hy.2, hlt.1]

/-- Below and above the chart the sketch with the loop is straight. -/
theorem isStill_loopSketch :
    (loopSketch A f).IsStill (1 - 7 * chartEps) (1 - 6 * chartEps) ∧
      (loopSketch A f).IsStill (17 / 5) (17 / 5 + chartEps) := by
  have := chartEps_pos
  have := chartEps_le
  constructor <;> intro r y hy hlt <;> change y ∈ Icc r.levels.1 r.levels.2 at hy
  · rcases LoopRibbon.low_margin hy hlt.2.le with rfl | rfl
    · exact (isStill_baseSketch A f).1 .left y hy hlt
    · exact (isStill_baseSketch A f).1 .right y hy hlt
  · obtain rfl := LoopRibbon.high_margin hy hlt.1.le
    exact ⟨show (121 / 40 : ℝ) ≤ 17 / 5 by norm_num, show 17 / 5 + chartEps ≤ 19 / 4 by linarith,
      fun y' hy' => ⟨rfl, sliceDepth_of_one_le _ (by linarith [hy'.1])⟩⟩

/-- The bottom rows are the same: `U` and `V`. -/
theorem row_loopSketch_low :
    ((loopSketch A f).row _ (isCut_loopSketch A f (a := 1 - 6 * chartEps)
        (by simp [loopLevels]))).pts =
      ((baseSketch A f).row _ (isCut_baseSketch A f (a := 1 - 6 * chartEps)
        (by simp [loopLevels]))).pts := by
  ext z
  constructor
  · rintro ⟨⟨r, h1, h2⟩, rfl⟩
    rcases LoopRibbon.low_margin ⟨h1.le, h2.le⟩ le_rfl with rfl | rfl
    exacts [⟨⟨.left, h1, h2⟩, rfl⟩, ⟨⟨.right, h1, h2⟩, rfl⟩]
  · rintro ⟨⟨r, h1, h2⟩, rfl⟩
    have := chartEps_pos
    have := chartEps_le
    change r.levels.1 < _ at h1
    cases r <;> simp only [BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels] at h1
    case left => exact ⟨⟨.base .left, h1, h2⟩, rfl⟩
    case right => exact ⟨⟨.base .right, h1, h2⟩, rfl⟩
    all_goals exfalso; linarith

/-- The top rows are the same: one `A`. -/
theorem row_loopSketch_high :
    ((loopSketch A f).row _ (isCut_loopSketch A f (a := 17 / 5) (by simp [loopLevels]))).pts =
      ((baseSketch A f).row _ (isCut_baseSketch A f (a := 17 / 5) (by simp [loopLevels]))).pts := by
  have := chartEps_pos
  ext z
  constructor
  · rintro ⟨⟨r, h1, h2⟩, rfl⟩
    obtain rfl := LoopRibbon.high_margin ⟨h1.le, h2.le⟩ le_rfl
    exact ⟨⟨.exit, show (2 : ℝ) < 17 / 5 by norm_num, h2⟩, rfl⟩
  · rintro ⟨⟨r, h1, h2⟩, rfl⟩
    change _ < r.levels.2 at h2
    cases r <;> simp only [BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels] at h2 <;>
      try (exfalso; linarith)
    exact ⟨⟨.out, show (121 / 40 : ℝ) < 17 / 5 by norm_num, h2⟩, rfl⟩

end DefectTQFT.FRS

end
