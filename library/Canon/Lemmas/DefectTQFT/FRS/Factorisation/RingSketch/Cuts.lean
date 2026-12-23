/-
Cuts of the sketch of the ring.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Models
import Canon.Lemmas.DefectTQFT.FRS.Sketch.CouponSlab

/-!
# Cuts of the sketch of the ring

The sketch is cut between any two of its events: the four rectangles and the four crossings.

## Main results

* `DefectTQFT.FRS.isCut_ringSketch`, `DefectTQFT.FRS.isWindow_ringSketch`: cuts and windows.
* `DefectTQFT.FRS.isCouponSlab_ringSketch`: the windows with one rectangle.
-/

open CategoryTheory Set Filter RibbonGraphB
open scoped Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The heights at which the sketch of the ring is cut. -/
def ringLevels : Set ℝ :=
  {-1, 3, 5, 7, 9, 21 / 2, 12, 27 / 2, 259 / 16}

theorem ringLevels_bounds {a : ℝ} (ha : a ∈ ringLevels) : -1 ≤ a ∧ a ≤ 259 / 16 := by
  simp only [ringLevels, mem_insert_iff, mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- No ribbon moves at a level. -/
theorem ringLevels_gaps {a : ℝ} (ha : a ∈ ringLevels) :
    (a < 1 / 2 ∨ 9 / 10 < a) ∧ (a < 17 / 5 ∨ 23 / 5 < a) ∧ (a < 27 / 5 ∨ 33 / 5 < a) ∧
      (a < 37 / 5 ∨ 43 / 5 < a) ∧ (a < 14 ∨ 15 < a) := by
  simp only [ringLevels, mem_insert_iff, mem_singleton_iff] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem eventually_smoothStep_eq {lo hi a : ℝ} (h : lo < hi) (ha : a < lo ∨ hi < a) :
    ∀ᶠ y in 𝓝 a, smoothStep lo hi y = smoothStep lo hi a ∧ moveLift lo hi y = 0 := by
  refine Eventually.and ?_ (moveLift_eventually h ha)
  rcases ha with ha | ha
  · exact mem_of_superset (Iio_mem_nhds ha) fun y hy =>
      (smoothStep_of_le h (le_of_lt hy)).trans (smoothStep_of_le h ha.le).symm
  · exact mem_of_superset (Ioi_mem_nhds ha) fun y hy =>
      (smoothStep_of_ge h (le_of_lt hy)).trans (smoothStep_of_ge h ha.le).symm

/-- Where no ribbon moves, every ribbon stands still in the plane of the centres. -/
theorem RingRibbon.eventually_still_of_gaps {a : ℝ} (g1 : a < 1 / 2 ∨ 9 / 10 < a)
    (g2 : a < 17 / 5 ∨ 23 / 5 < a) (g3 : a < 27 / 5 ∨ 33 / 5 < a)
    (g4 : a < 37 / 5 ∨ 43 / 5 < a) (g5 : a < 14 ∨ 15 < a) (r : RingRibbon) :
    ∀ᶠ y in 𝓝 a, r.place y = r.place a ∧ r.depth y = 1 / 2 := by
  filter_upwards [eventually_smoothStep_eq (show (1 / 2 : ℝ) < 9 / 10 by norm_num) g1,
    eventually_smoothStep_eq (show (17 / 5 : ℝ) < 23 / 5 by norm_num) g2,
    eventually_smoothStep_eq (show (27 / 5 : ℝ) < 33 / 5 by norm_num) g3,
    eventually_smoothStep_eq (show (37 / 5 : ℝ) < 43 / 5 by norm_num) g4,
    eventually_smoothStep_eq (show (14 : ℝ) < 15 by norm_num) g5] with y h1 h2 h3 h4 h5
  cases r <;> simp only [place, depth, h1.1, h2.1, h3.1, h4.1, h5.1, h2.2, h3.2, h4.2, h5.2] <;>
    norm_num

/-- Near a level every ribbon stands still in the plane of the centres. -/
theorem RingRibbon.eventually_still {a : ℝ} (ha : a ∈ ringLevels) (r : RingRibbon) :
    ∀ᶠ y in 𝓝 a, r.place y = r.place a ∧ r.depth y = 1 / 2 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := ringLevels_gaps ha
  exact r.eventually_still_of_gaps g1 g2 g3 g4 g5

/-- The heights between which a rectangle stands alone. -/
def RingCoupon.window : RingCoupon → ℝ × ℝ
  | lowFan => (-1, 3)
  | upFan => (9, 21 / 2)
  | edgeLeft => (21 / 2, 12)
  | edgeRight => (12, 27 / 2)

/-- The ribbons which pass a rectangle on the left and on the right in its window. -/
def RingCoupon.passing : RingCoupon → List RingRibbon × List RingRibbon
  | lowFan => ([.line], [.core])
  | upFan => ([.line, .middle, .core, .left], [.right])
  | edgeLeft => ([.line, .middle, .core], [.exit, .upRight, .right])
  | edgeRight => ([.line, .middle, .core, .exit], [])

theorem RingRibbon.attached_start (r : RingRibbon) :
    r.levels.1 = -2 ∨ ∃ c : RingCoupon, r ∈ c.above := by
  cases r
  exacts [Or.inl rfl, Or.inl rfl, Or.inr ⟨.lowFan, by decide⟩, Or.inr ⟨.lowFan, by decide⟩,
    Or.inr ⟨.lowFan, by decide⟩, Or.inr ⟨.upFan, by decide⟩, Or.inr ⟨.upFan, by decide⟩,
    Or.inr ⟨.upFan, by decide⟩]

theorem RingRibbon.attached_finish (r : RingRibbon) :
    17 ≤ r.levels.2 ∨ ∃ c : RingCoupon, r ∈ c.below := by
  cases r
  exacts [Or.inl (by norm_num [levels]), Or.inl (by norm_num [levels]),
    Or.inr ⟨.edgeLeft, by decide⟩, Or.inl (by norm_num [levels]),
    Or.inr ⟨.edgeRight, by decide⟩, Or.inr ⟨.edgeLeft, by decide⟩,
    Or.inl (by norm_num [levels]), Or.inr ⟨.edgeRight, by decide⟩]

/-- The ribbons of a window are those which pass the rectangle and its legs. -/
theorem RingCoupon.mem_window (c : RingCoupon) (r : RingRibbon) (h1 : r.levels.1 < c.window.2)
    (h2 : c.window.1 < r.levels.2) : r ∈ c.passing.1 ++ c.below ++ c.passing.2 ++ c.above := by
  cases c <;> cases r <;> simp only [window, RingRibbon.levels] at h1 h2 <;>
    first
      | (exfalso; linarith)
      | decide

/-- The ribbons beside a rectangle cross its whole window. -/
theorem RingCoupon.passing_through (c : RingCoupon) (r : RingRibbon)
    (hr : r ∈ c.passing.1 ++ c.passing.2) :
    r.levels.1 < c.window.1 ∧ c.window.2 < r.levels.2 := by
  cases c <;> cases r <;> simp [passing] at hr <;>
    simp only [window, RingRibbon.levels] <;> norm_num

/-- The ribbons beside a rectangle lie off it. -/
theorem RingCoupon.passing_beside (c : RingCoupon) (r : RingRibbon) :
    (r ∈ c.passing.1 → r.place c.rect.2.1 < c.rect.1.1) ∧
      (r ∈ c.passing.2 → c.rect.1.2 < r.place c.rect.2.1) := by
  cases c <;> cases r <;> simp (discharger := norm_num) [passing, rect, RingRibbon.place,
    smoothStep_of_le, smoothStep_of_ge] <;> norm_num

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A] (V V' : C)

theorem isCut_ringSketch {a : ℝ} (ha : a ∈ ringLevels) : (ringSketch A V V').IsCut a where
  ends r := by
    show r.levels.1 ≠ a ∧ r.levels.2 ≠ a
    simp only [ringLevels, mem_insert_iff, mem_singleton_iff] at ha
    cases r <;> simp only [RingRibbon.levels] <;>
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  rects c := by
    show a ∉ Icc c.rect.2.1 c.rect.2.2
    simp only [ringLevels, mem_insert_iff, mem_singleton_iff] at ha
    cases c <;> simp only [RingCoupon.rect] <;>
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  vertical r _ _ := by
    have h := RingRibbon.eventually_still ha r
    refine ⟨h.self_of_nhds.2, h.mono fun y hy => ⟨?_, hy.2.trans h.self_of_nhds.2.symm⟩⟩
    show ringPlace (r.place y) = ringPlace (r.place a)
    rw [hy.1]

/-- The windows between the levels. -/
theorem isWindow_ringSketch {a b : ℝ} (ha : a ∈ ringLevels) (hb : b ∈ ringLevels) (hab : a < b) :
    (ringSketch A V V').IsWindow a b where
  lt := hab
  low := isCut_ringSketch A V V' ha
  high := isCut_ringSketch A V V' hb
  attached_start r h1 _ := r.attached_start.resolve_left fun h => by
    change a < r.levels.1 at h1
    linarith [(ringLevels_bounds ha).1]
  attached_finish r _ h2 := r.attached_finish.resolve_left fun h => by
    change r.levels.2 < b at h2
    linarith [(ringLevels_bounds hb).2]

theorem RingCoupon.window_mem (c : RingCoupon) :
    c.window.1 ∈ ringLevels ∧ c.window.2 ∈ ringLevels ∧ c.window.1 < c.window.2 := by
  cases c <;> simp only [window, ringLevels, mem_insert_iff, mem_singleton_iff, true_or, or_true,
    true_and] <;> norm_num

/-- Between the levels of a rectangle all ribbons lie in the plane of the centres. -/
theorem RingCoupon.planar (c : RingCoupon) (r : RingRibbon) {y : ℝ}
    (hy : y ∈ Icc c.window.1 c.window.2) : r.depth y = 1 / 2 := by
  cases c <;> simp only [window, mem_Icc] at hy <;> cases r <;>
    simp only [RingRibbon.depth] <;>
    first
      | (rw [moveLift_of_le (by norm_num) (by linarith), moveLift_of_le (by norm_num) (by linarith)]
         norm_num)
      | (rw [moveLift_of_ge (by norm_num) (by linarith), moveLift_of_le (by norm_num) (by linarith)]
         norm_num)
      | (rw [moveLift_of_le (by norm_num) (by linarith)]; norm_num)
      | (rw [moveLift_of_ge (by norm_num) (by linarith)]; norm_num)

/-- **The windows with one rectangle.** -/
theorem isCouponSlab_ringSketch (c : RingCoupon) :
    (ringSketch A V V').IsCouponSlab c.window.1 c.window.2 c c.passing.1 c.passing.2 where
  coupon_mem := by
    show c.window.1 < c.rect.2.1 ∧ c.rect.2.2 < c.window.2
    cases c <;> simp only [RingCoupon.window, RingCoupon.rect] <;>
      exact ⟨by norm_num, by norm_num⟩
  only c' h1 h2 := by
    change c.window.1 < c'.rect.2.1 at h1
    change c'.rect.2.2 < c.window.2 at h2
    cases c <;> cases c' <;> simp only [RingCoupon.window, RingCoupon.rect] at h1 h2 <;>
      first
        | rfl
        | (exfalso; linarith)
  legs_ne := by
    show c.below ≠ [] ∨ c.above ≠ []
    cases c <;> decide
  mem_all r h1 h2 := c.mem_window r h1 h2
  through r hr := c.passing_through r hr
  planar r y hy _ := c.planar r hy
  left_sorted := by
    show c.passing.1.Pairwise fun r r' : RingRibbon =>
      ringPlace (r.place c.rect.2.1) < ringPlace (r'.place c.rect.2.1)
    cases c <;> simp (discharger := norm_num) [RingCoupon.passing, RingCoupon.rect,
      RingRibbon.place, ringPlace_lt, smoothStep_of_le, smoothStep_of_ge] <;> norm_num
  right_sorted := by
    show c.passing.2.Pairwise fun r r' : RingRibbon =>
      ringPlace (r.place c.rect.2.1) < ringPlace (r'.place c.rect.2.1)
    cases c <;> simp (discharger := norm_num) [RingCoupon.passing, RingCoupon.rect,
      RingRibbon.place, ringPlace_lt, smoothStep_of_le, smoothStep_of_ge] <;> norm_num
  left_lt r hr := ringPlace_lt.2 ((c.passing_beside r).1 hr)
  right_lt r hr := ringPlace_lt.2 ((c.passing_beside r).2 hr)

end DefectTQFT.FRS

end
