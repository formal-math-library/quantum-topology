/-
Windows of the sketch of a cap.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapSketch.Models
import Canon.Lemmas.DefectTQFT.FRS.Sketch.CouponSlab

/-!
# Windows of the sketch of a cap

The sketch is cut between any two of its events: the crossing and the five rectangles.

## Main results

* `DefectTQFT.FRS.isWindow_capSketch`: cuts and windows.
* `DefectTQFT.FRS.isCouponSlab_capSketch`: the windows with one rectangle.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The heights at which the sketch of a cap is cut. -/
def capLevels : Set ℝ :=
  {1 / 4, 7 / 4, 11 / 4, 9 / 2, 53 / 10, 57 / 10, 7}

theorem capLevels_bounds {a : ℝ} (ha : a ∈ capLevels) :
    1 / 4 ≤ a ∧ a ≤ 7 ∧ (a < 2 ∨ 5 / 2 < a) := by
  simp only [capLevels, mem_insert_iff, mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The heights between which a rectangle stands alone. -/
def CapCoupon.window : CapCoupon → ℝ × ℝ
  | pair => (1 / 4, 7 / 4)
  | field => (11 / 4, 9 / 2)
  | fan => (9 / 2, 53 / 10)
  | edgeLeft => (53 / 10, 57 / 10)
  | edgeRight => (57 / 10, 7)

/-- The ribbons which pass a rectangle on the left and on the right in its window. -/
def CapCoupon.passing : CapCoupon → List CapRibbon × List CapRibbon
  | pair => ([.left, .right], [])
  | field => ([], [.pairRight])
  | fan => ([.out], [.pairRight])
  | edgeLeft => ([], [.exit, .fanRight, .pairRight])
  | edgeRight => ([.exit], [])

theorem CapRibbon.attached (r : CapRibbon) :
    (r.levels.1 = 0 ∨ ∃ c : CapCoupon, r ∈ c.above) ∧
      (r.levels.2 = 8 ∨ ∃ c : CapCoupon, r ∈ c.below) := by
  cases r
  exacts [⟨Or.inl rfl, Or.inr ⟨.field, by decide⟩⟩, ⟨Or.inl rfl, Or.inr ⟨.field, by decide⟩⟩,
    ⟨Or.inr ⟨.pair, by decide⟩, Or.inr ⟨.field, by decide⟩⟩,
    ⟨Or.inr ⟨.pair, by decide⟩, Or.inr ⟨.edgeRight, by decide⟩⟩,
    ⟨Or.inr ⟨.field, by decide⟩, Or.inr ⟨.edgeLeft, by decide⟩⟩,
    ⟨Or.inr ⟨.fan, by decide⟩, Or.inr ⟨.edgeLeft, by decide⟩⟩,
    ⟨Or.inr ⟨.fan, by decide⟩, Or.inl rfl⟩,
    ⟨Or.inr ⟨.fan, by decide⟩, Or.inr ⟨.edgeRight, by decide⟩⟩]

/-- The ribbons of a window are those which pass the rectangle and its legs. -/
theorem CapCoupon.mem_window (c : CapCoupon) (r : CapRibbon) (h1 : r.levels.1 < c.window.2)
    (h2 : c.window.1 < r.levels.2) : r ∈ c.passing.1 ++ c.below ++ c.passing.2 ++ c.above := by
  cases c <;> cases r <;> simp only [window, CapRibbon.levels] at h1 h2 <;>
    first
      | (exfalso; linarith)
      | decide

/-- The ribbons beside a rectangle cross its whole window, off it. -/
theorem CapCoupon.passing_beside (c : CapCoupon) (r : CapRibbon) :
    (r ∈ c.passing.1 ++ c.passing.2 → r.levels.1 < c.window.1 ∧ c.window.2 < r.levels.2) ∧
      (r ∈ c.passing.1 → r.place c.rect.2.1 < c.rect.1.1) ∧
      (r ∈ c.passing.2 → c.rect.1.2 < r.place c.rect.2.1) := by
  cases c <;> cases r <;> simp (discharger := norm_num) [passing, rect, window, CapRibbon.levels,
    CapRibbon.place_of_le, CapRibbon.place_of_ge, CapRibbon.ends] <;> norm_num

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A] {U V : C}
  (f : (U ⊗ A) ⊗ V ⟶ A)

theorem isCut_capSketch {a : ℝ} (ha : a ∈ capLevels) : (capSketch A f).IsCut a where
  ends r := by
    show r.levels.1 ≠ a ∧ r.levels.2 ≠ a
    simp only [capLevels, mem_insert_iff, mem_singleton_iff] at ha
    cases r <;> simp only [CapRibbon.levels] <;>
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  rects c := by
    show a ∉ Icc c.rect.2.1 c.rect.2.2
    simp only [capLevels, mem_insert_iff, mem_singleton_iff] at ha
    cases c <;> simp only [CapCoupon.rect] <;>
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  vertical r _ _ := by
    have h := r.eventually_still (capLevels_bounds ha).2.2
    refine ⟨h.self_of_nhds.2, h.mono fun y hy => ⟨?_, hy.2.trans h.self_of_nhds.2.symm⟩⟩
    show capPlace (r.place y) = capPlace (r.place a)
    rw [hy.1]

/-- The windows between the levels. -/
theorem isWindow_capSketch {a b : ℝ} (ha : a ∈ capLevels) (hb : b ∈ capLevels) (hab : a < b) :
    (capSketch A f).IsWindow a b where
  lt := hab
  low := isCut_capSketch A f ha
  high := isCut_capSketch A f hb
  attached_start r h1 _ := r.attached.1.resolve_left fun h => by
    change a < r.levels.1 at h1
    linarith [(capLevels_bounds ha).1]
  attached_finish r _ h2 := r.attached.2.resolve_left fun h => by
    change r.levels.2 < b at h2
    linarith [(capLevels_bounds hb).2.1]

theorem CapCoupon.window_mem (c : CapCoupon) :
    c.window.1 ∈ capLevels ∧ c.window.2 ∈ capLevels ∧ c.window.1 < c.window.2 := by
  cases c <;> simp only [window, capLevels, mem_insert_iff, mem_singleton_iff, true_or, or_true,
    true_and] <;> norm_num

/-- **The windows with one rectangle.** -/
theorem isCouponSlab_capSketch (c : CapCoupon) :
    (capSketch A f).IsCouponSlab c.window.1 c.window.2 c c.passing.1 c.passing.2 where
  coupon_mem := by
    show c.window.1 < c.rect.2.1 ∧ c.rect.2.2 < c.window.2
    cases c <;> simp only [CapCoupon.window, CapCoupon.rect] <;>
      exact ⟨by norm_num, by norm_num⟩
  only c' h1 h2 := by
    change c.window.1 < c'.rect.2.1 at h1
    change c'.rect.2.2 < c.window.2 at h2
    cases c <;> cases c' <;> simp only [CapCoupon.window, CapCoupon.rect] at h1 h2 <;>
      first
        | rfl
        | (exfalso; linarith)
  legs_ne := by
    show c.below ≠ [] ∨ c.above ≠ []
    cases c <;> decide
  mem_all r h1 h2 := c.mem_window r h1 h2
  through r hr := (c.passing_beside r).1 hr
  planar r y hy _ := by
    change r.depth y = 1 / 2
    refine (r.eventually_still ?_).self_of_nhds.2
    cases c <;> simp only [CapCoupon.window, mem_Icc] at hy <;>
      first | exact Or.inl (by linarith) | exact Or.inr (by linarith)
  left_sorted := by
    show c.passing.1.Pairwise fun r r' : CapRibbon =>
      capPlace (r.place c.rect.2.1) < capPlace (r'.place c.rect.2.1)
    cases c <;> simp (discharger := norm_num) [CapCoupon.passing, CapCoupon.rect,
      CapRibbon.ends, capPlace_lt, CapRibbon.place_of_le]
    norm_num
  right_sorted := by
    show c.passing.2.Pairwise fun r r' : CapRibbon =>
      capPlace (r.place c.rect.2.1) < capPlace (r'.place c.rect.2.1)
    cases c <;> simp (discharger := norm_num) [CapCoupon.passing, CapCoupon.rect,
      CapRibbon.ends, capPlace_lt, CapRibbon.place_of_ge]
    norm_num
  left_lt r hr := capPlace_lt.2 ((c.passing_beside r).2.1 hr)
  right_lt r hr := capPlace_lt.2 ((c.passing_beside r).2.2 hr)

end DefectTQFT.FRS

end
