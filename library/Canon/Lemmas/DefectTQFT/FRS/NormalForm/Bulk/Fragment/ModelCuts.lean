/-
Cuts of the sketches of a fragment.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.Models
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Figure

/-!
# Cuts of the sketches of a fragment

Both sketches are cut at the bottom and at the top level of the chart, where they show the same;
the fragment with one exit also between any two of its events.

## Main results

* `DefectTQFT.FRS.isCut_bareSketch`, `DefectTQFT.FRS.isCut_exitSketch`: the cuts.
* `DefectTQFT.FRS.isWindow_bareSketch`, `DefectTQFT.FRS.isWindow_exitSketch`: the windows.
* `DefectTQFT.FRS.isStill_bareSketch`, `DefectTQFT.FRS.isStill_exitSketch`: straight margins.
* `DefectTQFT.FRS.row_exitSketch_low`, `DefectTQFT.FRS.row_exitSketch_high`: equal ends.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The levels at which the fragment is cut: the bottom of the chart; after the crossing; after
the pair, the one-legged vertex, its edge, the field, the vertex, the two edges. -/
def exitLevels : Set ℝ :=
  {1 - 6 * chartEps, 1 - 26 / 5 * chartEps, 1 - 23 / 5 * chartEps, 1 - 4 * chartEps,
    1 - 16 / 5 * chartEps, 11 / 5, 161 / 50, 71 / 20, 11 / 2}

theorem exitLevels_bounds {a : ℝ} (ha : a ∈ exitLevels) :
    1 - 6 * chartEps ≤ a ∧ a ≤ 11 / 2 := by
  have := chartEps_pos
  have := chartEps_le
  simp only [exitLevels, mem_insert_iff, mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    constructor <;> linarith

/-- The gaps between the levels in which ribbons move. -/
theorem exitLevels_gaps {a : ℝ} (ha : a ∈ exitLevels) :
    (a = 1 - 6 * chartEps ∨ 1 - 26 / 5 * chartEps ≤ a) ∧
      (a < 1 → a ≤ 1 - 16 / 5 * chartEps) ∧ (2 < a → a = 11 / 5 ∨ 161 / 50 ≤ a) ∧
      (a < 49 / 10 → a ≤ 71 / 20) := by
  have := chartEps_pos
  have := chartEps_le
  simp only [exitLevels, mem_insert_iff, mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    first
      | linarith
      | exact Or.inl rfl
      | exact Or.inr (by linarith)
      | (exfalso; linarith)

/-- A constant place off the slots stands vertically in the middle plane. -/
theorem vertical_of_const {g : ℝ → ℝ} {a x : ℝ} (hg : ∀ᶠ y in 𝓝 a, g y = x)
    (hx : 2 / 5 ≤ |x - 1| ∧ 2 / 5 ≤ |x - 3| ∨ 1 < a) :
    sliceDepth (g a) a = 1 / 2 ∧
      ∀ᶠ y in 𝓝 a, framePlace (g y) = framePlace (g a) ∧
        sliceDepth (g y) y = sliceDepth (g a) a := by
  have h0 : g a = x := hg.self_of_nhds
  have h1 : ∀ᶠ y in 𝓝 a, sliceDepth (g y) y = 1 / 2 := by
    rcases hx with hx | hx
    · exact hg.mono fun y hy => by rw [hy, sliceDepth_of_far y hx.1 hx.2]
    · exact mem_of_superset (Ioi_mem_nhds hx) fun y hy =>
        sliceDepth_of_one_le (g y) (le_of_lt hy)
  exact ⟨h1.self_of_nhds, (hg.and h1).mono fun y hy =>
    ⟨by rw [hy.1, h0], hy.2.trans h1.self_of_nhds.symm⟩⟩

theorem eventually_warpedPath (above : Bool) {a : ℝ}
    (ha : a ∈ Ioo (1 - 7 * chartEps) (1 - 5 / 2 * chartEps)) :
    ∀ᶠ y in 𝓝 a, warpedPath above y = columnSlot above :=
  mem_of_superset (Ioo_mem_nhds ha.1 ha.2) fun _ hy => warpedPath_of_band above hy.1.le hy.2.le

theorem eventually_intoPath_low {a : ℝ} (ha : a < 1 - 29 / 5 * chartEps) :
    ∀ᶠ y in 𝓝 a, intoPath y = 2 :=
  mem_of_superset (Iio_mem_nhds ha) fun _ hy => intoPath_of_le (le_of_lt hy)

theorem eventually_intoPath_high {a : ℝ} (ha : 1 - 53 / 10 * chartEps < a) :
    ∀ᶠ y in 𝓝 a, intoPath y = 36 / 5 :=
  mem_of_superset (Ioi_mem_nhds ha) fun _ hy => intoPath_of_ge (le_of_lt hy)

theorem eventually_exitPath {a : ℝ} (ha : 3 < a) : ∀ᶠ y in 𝓝 a, exitPath y = 1 :=
  mem_of_superset (Ioi_mem_nhds ha) fun _ hy => exitPath_of_ge (le_of_lt hy)

theorem eventually_fanPath {a : ℝ} (ha : a < 18 / 5) : ∀ᶠ y in 𝓝 a, fanPath y = 11 / 4 :=
  mem_of_superset (Iio_mem_nhds ha) fun _ hy => fanPath_of_le (le_of_lt hy)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A] {U V : C}
  (f : (U ⊗ A) ⊗ V ⟶ A)

theorem exitSketch_ends {a : ℝ} (ha : a ∈ exitLevels) (r : ExitRibbon) :
    r.levels.1 ≠ a ∧ r.levels.2 ≠ a := by
  have := chartEps_pos
  have := chartEps_le
  simp only [exitLevels, mem_insert_iff, mem_singleton_iff] at ha
  cases r <;> simp only [ExitRibbon.levels] <;>
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨fun h => by linarith, fun h => by linarith⟩

theorem exitSketch_rects {a : ℝ} (ha : a ∈ exitLevels) (c : ExitCoupon) :
    a ∉ Icc c.rect.2.1 c.rect.2.2 := by
  have := chartEps_pos
  have := chartEps_le
  simp only [exitLevels, mem_insert_iff, mem_singleton_iff] at ha
  cases c <;> simp only [ExitCoupon.rect, mem_Icc, not_and_or, not_le] <;>
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact Or.inl (by linarith)
      | exact Or.inr (by linarith)

/-- At the levels every ribbon is vertical. -/
theorem exitSketch_vertical {a : ℝ} (ha : a ∈ exitLevels) (r : ExitRibbon) (h1 : r.levels.1 < a)
    (h2 : a < r.levels.2) :
    r.depth a = 1 / 2 ∧ ∀ᶠ y in 𝓝 a, framePlace (r.place y) = framePlace (r.place a) ∧
      r.depth y = r.depth a := by
  have := chartEps_pos
  have := chartEps_le
  obtain ⟨g0, g1, g2, g3⟩ := exitLevels_gaps ha
  have hb := (exitLevels_bounds ha).1
  cases r <;> simp only [ExitRibbon.levels] at h1 h2 <;>
    simp only [ExitRibbon.depth, ExitRibbon.place]
  case left =>
    have hc := eventually_warpedPath true (a := a) ⟨by linarith, by linarith [g1 h2]⟩
    exact ⟨trivial, hc.mono fun y hy => ⟨by rw [hy, hc.self_of_nhds], trivial⟩⟩
  case right =>
    have hc := eventually_warpedPath false (a := a) ⟨by linarith, by linarith [g1 h2]⟩
    exact ⟨trivial, hc.mono fun y hy => ⟨by rw [hy, hc.self_of_nhds], trivial⟩⟩
  case into =>
    rcases g0 with rfl | g0
    · exact vertical_of_const (eventually_intoPath_low (by linarith))
        (Or.inl ⟨by norm_num, by norm_num⟩)
    · exact vertical_of_const (eventually_intoPath_high (by linarith))
        (Or.inl ⟨by norm_num, by norm_num⟩)
  case exit =>
    rcases g2 h1 with rfl | g2
    · exact vertical_of_const (mem_of_superset (Iio_mem_nhds (by norm_num))
        fun _ hy => exitPath_of_le (y := _) (le_of_lt hy)) (Or.inr (by norm_num))
    · exact vertical_of_const (eventually_exitPath (by linarith)) (Or.inr (by linarith))
  case fanRight =>
    have : a < 18 / 5 := by linarith [g3 h2]
    exact vertical_of_const (eventually_fanPath this) (Or.inr (by linarith))
  case pairField =>
    exact (vertical_of_const (a := a) (g := fun _ => 2) (x := 2) (.of_forall fun _ => rfl)
      (Or.inl ⟨by norm_num, by norm_num⟩)).imp_right fun h => h.mono fun _ hy => ⟨trivial, hy.2⟩
  case pairEdge =>
    exact (vertical_of_const (a := a) (g := fun _ => 11 / 5) (x := 11 / 5)
      (.of_forall fun _ => rfl) (Or.inl ⟨by norm_num, by norm_num⟩)).imp_right fun h =>
        h.mono fun _ hy => ⟨trivial, hy.2⟩
  case stub =>
    exact (vertical_of_const (a := a) (g := fun _ => 12 / 5) (x := 12 / 5)
      (.of_forall fun _ => rfl) (Or.inl ⟨by norm_num, by norm_num⟩)).imp_right fun h =>
        h.mono fun _ hy => ⟨trivial, hy.2⟩
  case fanLeft =>
    exact (vertical_of_const (a := a) (g := fun _ => 5 / 4) (x := 5 / 4) (.of_forall fun _ => rfl)
      (Or.inr (by linarith))).imp_right fun h => h.mono fun _ hy => ⟨trivial, hy.2⟩
  case out =>
    exact (vertical_of_const (a := a) (g := fun _ => 2) (x := 2) (.of_forall fun _ => rfl)
      (Or.inr (by linarith))).imp_right fun h => h.mono fun _ hy => ⟨trivial, hy.2⟩

theorem isCut_exitSketch {a : ℝ} (ha : a ∈ exitLevels) : (exitSketch A f).IsCut a :=
  ⟨exitSketch_ends ha, exitSketch_rects ha, exitSketch_vertical ha⟩

theorem ExitRibbon.attached_start (r : ExitRibbon) :
    r.levels.1 = 1 - 8 * chartEps ∨ ∃ c : ExitCoupon, r ∈ c.above := by
  cases r
  exacts [Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inr ⟨.pair, by decide⟩, Or.inr ⟨.pair, by decide⟩,
    Or.inr ⟨.stub, by decide⟩, Or.inr ⟨.field, by decide⟩, Or.inr ⟨.fan, by decide⟩,
    Or.inr ⟨.fan, by decide⟩, Or.inr ⟨.fan, by decide⟩]

theorem ExitRibbon.attached_finish (r : ExitRibbon) :
    r.levels.2 = 6 ∨ ∃ c : ExitCoupon, r ∈ c.below := by
  cases r
  exacts [Or.inr ⟨.field, by decide⟩, Or.inr ⟨.rightEdge, by decide⟩, Or.inr ⟨.field, by decide⟩,
    Or.inr ⟨.field, by decide⟩, Or.inr ⟨.stubEdge, by decide⟩, Or.inr ⟨.stubEdge, by decide⟩,
    Or.inr ⟨.leftEdge, by decide⟩, Or.inr ⟨.leftEdge, by decide⟩, Or.inl rfl,
    Or.inr ⟨.rightEdge, by decide⟩]

/-- The windows between the levels. -/
theorem isWindow_exitSketch {a b : ℝ} (ha : a ∈ exitLevels) (hb : b ∈ exitLevels) (hab : a < b) :
    (exitSketch A f).IsWindow a b where
  lt := hab
  low := isCut_exitSketch A f ha
  high := isCut_exitSketch A f hb
  attached_start r h1 _ := r.attached_start.resolve_left fun h => by
    change a < r.levels.1 at h1
    linarith [(exitLevels_bounds ha).1, chartEps_pos]
  attached_finish r _ h2 := r.attached_finish.resolve_left fun h => by
    change r.levels.2 < b at h2
    linarith [(exitLevels_bounds hb).2]

omit [FrobeniusObj A] in
theorem isCut_bareSketch {a : ℝ} (ha : a = 1 - 6 * chartEps ∨ a = 11 / 2) :
    (bareSketch A f).IsCut a := by
  have := chartEps_pos
  have := chartEps_le
  refine ⟨fun r => ?_, fun _ => ?_, fun r h1 h2 => ?_⟩
  · change r.levels.1 ≠ a ∧ r.levels.2 ≠ a
    cases r <;> simp only [BareRibbon.levels] <;> rcases ha with rfl | rfl <;>
      exact ⟨fun h => by linarith, fun h => by linarith⟩
  · show a ∉ Icc (1 : ℝ) 2
    rintro ⟨h1, h2⟩
    rcases ha with rfl | rfl <;> linarith
  · change r.levels.1 < a at h1
    change a < r.levels.2 at h2
    show (1 / 2 : ℝ) = 1 / 2 ∧ ∀ᶠ y in 𝓝 a, framePlace (r.place y) = framePlace (r.place a) ∧
      (1 / 2 : ℝ) = 1 / 2
    refine ⟨rfl, ?_⟩
    cases r <;> simp only [BareRibbon.levels] at h1 h2 <;> simp only [BareRibbon.place]
    case left =>
      have hc := eventually_warpedPath true (a := a) (by
        rcases ha with rfl | rfl <;> constructor <;> linarith)
      exact hc.mono fun y hy => ⟨by rw [hy, hc.self_of_nhds], trivial⟩
    case right =>
      have hc := eventually_warpedPath false (a := a) (by
        rcases ha with rfl | rfl <;> constructor <;> linarith)
      exact hc.mono fun y hy => ⟨by rw [hy, hc.self_of_nhds], trivial⟩
    all_goals exact .of_forall fun _ => ⟨trivial, trivial⟩

omit [FrobeniusObj A] in
/-- The window of the field alone. -/
theorem isWindow_bareSketch : (bareSketch A f).IsWindow (1 - 6 * chartEps) (11 / 2) where
  lt := by linarith [chartEps_pos]
  low := isCut_bareSketch A f (Or.inl rfl)
  high := isCut_bareSketch A f (Or.inr rfl)
  attached_start r h1 _ := by
    change 1 - 6 * chartEps < r.levels.1 at h1
    cases r <;> simp only [BareRibbon.levels] at h1
    case exit => exact ⟨(), List.mem_singleton.2 rfl⟩
    all_goals linarith [chartEps_pos]
  attached_finish r _ h2 := by
    change r.levels.2 < 11 / 2 at h2
    cases r <;> simp only [BareRibbon.levels] at h2
    case exit => linarith
    case left => exact ⟨(), List.mem_cons_self ..⟩
    case into => exact ⟨(), List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    case right =>
      exact ⟨(), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩

theorem margins_eq {y : ℝ} (h : y ∈ Icc (1 - 7 * chartEps) (1 - 6 * chartEps)) :
    warpedPath true y = 1 ∧ warpedPath false y = 3 ∧ intoPath y = 2 := by
  have := chartEps_pos
  exact ⟨(warpedPath_of_band true h.1 (by linarith [h.2])).trans (by simp [columnSlot]),
    (warpedPath_of_band false h.1 (by linarith [h.2])).trans (by simp [columnSlot]),
    intoPath_of_le (by linarith [h.2])⟩

/-- Below and above the chart both sketches are straight. -/
theorem isStill_exitSketch :
    (exitSketch A f).IsStill (1 - 7 * chartEps) (1 - 6 * chartEps) ∧
      (exitSketch A f).IsStill (11 / 2) (11 / 2 + chartEps) := by
  have := chartEps_pos
  have := chartEps_le
  constructor <;> intro r y hy hlt <;> change y ∈ Icc r.levels.1 r.levels.2 at hy
  · show r.levels.1 ≤ _ ∧ _ ≤ r.levels.2 ∧ ∀ y' ∈ Icc (1 - 7 * chartEps) (1 - 6 * chartEps),
      framePlace (r.place y') = framePlace (r.place y) ∧ r.depth y' = 1 / 2
    obtain ⟨e1, e2, e3⟩ := margins_eq (Ioo_subset_Icc_self hlt)
    cases r <;> simp only [ExitRibbon.levels, mem_Icc] at hy <;>
      first
        | (exfalso; linarith [hy.1, hlt.2])
        | skip
    all_goals
      refine ⟨by simp only [ExitRibbon.levels]; linarith,
        by simp only [ExitRibbon.levels]; linarith, fun y' hy' => ?_⟩
      obtain ⟨f1, f2, f3⟩ := margins_eq hy'
      simp only [ExitRibbon.place, ExitRibbon.depth, e1, e2, e3, f1, f2, f3, and_self,
        sliceDepth_of_far (x := 2) y' (by norm_num) (by norm_num)]
  · show r.levels.1 ≤ _ ∧ _ ≤ r.levels.2 ∧ ∀ y' ∈ Icc (11 / 2 : ℝ) (11 / 2 + chartEps),
      framePlace (r.place y') = framePlace (r.place y) ∧ r.depth y' = 1 / 2
    cases r <;> simp only [ExitRibbon.levels, mem_Icc] at hy
    case out =>
      exact ⟨by simp only [ExitRibbon.levels]; norm_num,
        by simp only [ExitRibbon.levels]; linarith,
        fun y' hy' => ⟨rfl, sliceDepth_of_one_le _ (by linarith [hy'.1])⟩⟩
    all_goals exfalso; linarith [hy.2, hlt.1]

omit [FrobeniusObj A] in
/-- Below and above the chart the field alone is straight. -/
theorem isStill_bareSketch :
    (bareSketch A f).IsStill (1 - 7 * chartEps) (1 - 6 * chartEps) ∧
      (bareSketch A f).IsStill (11 / 2) (11 / 2 + chartEps) := by
  have := chartEps_pos
  have := chartEps_le
  constructor <;> intro r y hy hlt <;> change y ∈ Icc r.levels.1 r.levels.2 at hy
  · show r.levels.1 ≤ _ ∧ _ ≤ r.levels.2 ∧ ∀ y' ∈ Icc (1 - 7 * chartEps) (1 - 6 * chartEps),
      framePlace (r.place y') = framePlace (r.place y) ∧ (1 / 2 : ℝ) = 1 / 2
    obtain ⟨e1, e2, -⟩ := margins_eq (Ioo_subset_Icc_self hlt)
    cases r <;> simp only [BareRibbon.levels, mem_Icc] at hy
    case exit => exfalso; linarith [hy.1, hlt.2]
    all_goals
      refine ⟨by simp only [BareRibbon.levels]; linarith,
        by simp only [BareRibbon.levels]; linarith, fun y' hy' => ?_⟩
      obtain ⟨f1, f2, -⟩ := margins_eq hy'
      simp only [BareRibbon.place, e1, e2, f1, f2, and_self]
  · show r.levels.1 ≤ _ ∧ _ ≤ r.levels.2 ∧ ∀ y' ∈ Icc (11 / 2 : ℝ) (11 / 2 + chartEps),
      framePlace (r.place y') = framePlace (r.place y) ∧ (1 / 2 : ℝ) = 1 / 2
    cases r <;> simp only [BareRibbon.levels, mem_Icc] at hy
    case exit =>
      exact ⟨by simp only [BareRibbon.levels]; norm_num,
        by simp only [BareRibbon.levels]; linarith, fun _ _ => ⟨rfl, rfl⟩⟩
    all_goals exfalso; linarith [hy.2, hlt.1]

/-- The bottom rows are the same: `U`, `A` and `V`. -/
theorem row_exitSketch_low :
    ((exitSketch A f).row _ (isCut_exitSketch A f (a := 1 - 6 * chartEps)
        (by simp [exitLevels]))).pts =
      ((bareSketch A f).row _ (isCut_bareSketch A f (Or.inl rfl))).pts := by
  have := chartEps_pos
  have := chartEps_le
  obtain ⟨e1, e2, e3⟩ := margins_eq (y := 1 - 6 * chartEps) ⟨by linarith, le_rfl⟩
  ext z
  constructor
  · rintro ⟨⟨r, h1, h2⟩, rfl⟩
    change r.levels.1 < _ at h1
    cases r <;> simp only [ExitRibbon.levels] at h1 <;>
      try (exfalso; linarith)
    · exact ⟨⟨.left, h1, h2⟩, rfl⟩
    · refine ⟨⟨.into, h1, show _ < (1 : ℝ) by linarith⟩, ?_⟩
      show ((1 / 2, framePlace 2), (1, 0), A, true) =
        ((1 / 2, framePlace (intoPath _)), (1, 0), A, true)
      rw [e3]
    · exact ⟨⟨.right, h1, h2⟩, rfl⟩
  · rintro ⟨⟨r, h1, h2⟩, rfl⟩
    change r.levels.1 < _ at h1
    cases r <;> simp only [BareRibbon.levels] at h1
    · exact ⟨⟨.left, h1, h2⟩, rfl⟩
    · refine ⟨⟨.into, h1, show _ < (49 / 10 : ℝ) by linarith⟩, ?_⟩
      show ((1 / 2, framePlace (intoPath _)), (1, 0), A, true) =
        ((1 / 2, framePlace 2), (1, 0), A, true)
      rw [e3]
    · exact ⟨⟨.right, h1, h2⟩, rfl⟩
    · exfalso; linarith

/-- The top rows are the same: one `A`. -/
theorem row_exitSketch_high :
    ((exitSketch A f).row _ (isCut_exitSketch A f (a := 11 / 2) (by simp [exitLevels]))).pts =
      ((bareSketch A f).row _ (isCut_bareSketch A f (Or.inr rfl))).pts := by
  have := chartEps_pos
  ext z
  constructor
  · rintro ⟨⟨r, h1, h2⟩, rfl⟩
    change _ < r.levels.2 at h2
    cases r <;> simp only [ExitRibbon.levels] at h2 <;> try (exfalso; linarith)
    exact ⟨⟨.exit, show (2 : ℝ) < 11 / 2 by norm_num, h2⟩, rfl⟩
  · rintro ⟨⟨r, h1, h2⟩, rfl⟩
    change _ < r.levels.2 at h2
    cases r <;> simp only [BareRibbon.levels] at h2 <;> try (exfalso; linarith)
    exact ⟨⟨.out, show (63 / 20 : ℝ) < 11 / 2 by norm_num, h2⟩, rfl⟩

end DefectTQFT.FRS

end
