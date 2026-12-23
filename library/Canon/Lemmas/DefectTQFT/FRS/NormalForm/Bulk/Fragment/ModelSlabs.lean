/-
The windows with one rectangle of the two sketches of a fragment.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.ModelCuts
import Canon.Lemmas.DefectTQFT.FRS.Sketch.CouponSlab

/-!
# The windows with one rectangle

Above the crossing the sketch of the fragment with one exit lies in the plane of the centres and
falls into seven windows with one rectangle each.  The sketch of the field alone is one such
window.

## Main results

* `DefectTQFT.FRS.exitSketch_planar`: above the crossing everything lies in the plane.
* `DefectTQFT.FRS.isCouponSlab_exitSketch`: the seven windows.
* `DefectTQFT.FRS.isCouponSlab_bareSketch`: the window of the field alone.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The levels between which a rectangle stands alone. -/
def ExitCoupon.window : ExitCoupon → ℝ × ℝ
  | .pair => (1 - 26 / 5 * chartEps, 1 - 23 / 5 * chartEps)
  | .stub => (1 - 23 / 5 * chartEps, 1 - 4 * chartEps)
  | .stubEdge => (1 - 4 * chartEps, 1 - 16 / 5 * chartEps)
  | .field => (1 - 16 / 5 * chartEps, 11 / 5)
  | .fan => (11 / 5, 161 / 50)
  | .leftEdge => (161 / 50, 71 / 20)
  | .rightEdge => (71 / 20, 11 / 2)

theorem ExitCoupon.window_mem (c : ExitCoupon) :
    c.window.1 ∈ exitLevels ∧ c.window.2 ∈ exitLevels ∧ c.window.1 < c.window.2 ∧
      1 - 26 / 5 * chartEps ≤ c.window.1 := by
  have := chartEps_pos
  have := chartEps_le
  cases c <;> simp only [ExitCoupon.window, exitLevels, mem_insert_iff, mem_singleton_iff, true_or,
    or_true, true_and] <;> constructor <;> linarith

/-- The ribbons which pass a rectangle on the left and on the right in its window. -/
def ExitCoupon.passing : ExitCoupon → List ExitRibbon × List ExitRibbon
  | .pair => ([.left], [.right, .into])
  | .stub => ([.left, .pairField, .pairEdge], [.right, .into])
  | .stubEdge => ([.left, .pairField], [.right, .into])
  | .field => ([], [.into])
  | .fan => ([.exit], [.into])
  | .leftEdge => ([], [.out, .fanRight, .into])
  | .rightEdge => ([.out], [])

/-- The ribbons of a window are those which pass the rectangle and its legs. -/
theorem ExitCoupon.mem_window (c : ExitCoupon) (r : ExitRibbon)
    (h1 : r.levels.1 < c.window.2) (h2 : c.window.1 < r.levels.2) :
    r ∈ c.passing.1 ++ c.below ++ c.passing.2 ++ c.above := by
  have := chartEps_pos
  have := chartEps_le
  cases c <;> cases r <;> simp only [ExitCoupon.window, ExitRibbon.levels] at h1 h2 <;>
    first
      | (exfalso; linarith)
      | decide

/-- The ribbons beside a rectangle cross its whole window. -/
theorem ExitCoupon.passing_through (c : ExitCoupon) (r : ExitRibbon)
    (hr : r ∈ c.passing.1 ++ c.passing.2) :
    r.levels.1 < c.window.1 ∧ c.window.2 < r.levels.2 := by
  have := chartEps_pos
  have := chartEps_le
  cases c <;> cases r <;> simp [ExitCoupon.passing] at hr <;>
    simp only [ExitCoupon.window, ExitRibbon.levels] <;> constructor <;> linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A] {U V : C}
  (f : (U ⊗ A) ⊗ V ⟶ A)

/-- Above the crossing every ribbon of the fragment lies in the plane of the centres. -/
theorem exitSketch_planar (r : ExitRibbon) {y : ℝ} (h : 1 - 26 / 5 * chartEps ≤ y)
    (hy : y ∈ Icc r.levels.1 r.levels.2) : r.depth y = 1 / 2 := by
  have := chartEps_pos
  rcases le_or_gt 1 y with h1 | h1
  · cases r <;> first
      | rfl
      | exact sliceDepth_of_one_le _ h1
  · cases r <;> simp only [ExitRibbon.levels, mem_Icc] at hy <;> first
      | rfl
      | (exfalso; linarith [hy.1])
      | (show sliceDepth (intoPath y) y = 1 / 2
         rw [intoPath_of_ge (by linarith)]
         exact sliceDepth_of_far _ (by norm_num) (by norm_num))
      | exact sliceDepth_of_far _ (by norm_num [ExitRibbon.place]) (by norm_num [ExitRibbon.place])

/-- The places of the ribbons which pass a rectangle, at the height of its bottom. -/
theorem ExitCoupon.passing_places (c : ExitCoupon) :
    (c.passing.1.map fun r => r.place c.rect.2.1) = (match c with
      | .pair => [1] | .stub => [1, 2, 11 / 5] | .stubEdge => [1, 2] | .field => []
      | .fan => [1] | .leftEdge => [] | .rightEdge => [2]) ∧
    (c.passing.2.map fun r => r.place c.rect.2.1) = (match c with
      | .pair => [3, 36 / 5] | .stub => [3, 36 / 5] | .stubEdge => [3, 36 / 5]
      | .field => [36 / 5] | .fan => [36 / 5] | .leftEdge => [2, 11 / 4, 36 / 5]
      | .rightEdge => []) := by
  have := chartEps_pos
  have := chartEps_le
  have hw : ∀ y, 1 - 5 * chartEps ≤ y → y ≤ 1 - 5 / 2 * chartEps → ∀ above : Bool,
      warpedPath above y = columnSlot above := fun y h1 h2 above =>
    warpedPath_of_band above (by linarith) h2
  have hi : ∀ y, 1 - 5 * chartEps ≤ y → intoPath y = 36 / 5 := fun y h =>
    intoPath_of_ge (by linarith)
  cases c <;> simp only [ExitCoupon.passing, ExitCoupon.rect, List.map_cons, List.map_nil,
    ExitRibbon.place, List.cons.injEq, and_true, true_and]
  case pair | stub | stubEdge =>
    refine ⟨?_, ?_, hi _ (by linarith)⟩ <;>
      exact (hw _ (by linarith) (by linarith) _).trans (by simp [columnSlot])
  case field => exact hi _ (by linarith)
  case fan => exact ⟨exitPath_of_ge (by norm_num), hi _ (by linarith)⟩
  case leftEdge => exact ⟨fanPath_of_le (by norm_num), hi _ (by linarith)⟩

/-- **The seven windows with one rectangle.** -/
theorem isCouponSlab_exitSketch (c : ExitCoupon) :
    (exitSketch A f).IsCouponSlab c.window.1 c.window.2 c c.passing.1 c.passing.2 := by
  have := chartEps_pos
  have := chartEps_le
  refine
    { coupon_mem := ?_
      only := fun c' h1 h2 => ?_
      legs_ne := ?_
      mem_all := fun r h1 h2 => ?_
      through := fun r hr => ?_
      planar := fun r y hy hr => exitSketch_planar r (c.window_mem.2.2.2.trans hy.1) hr
      left_sorted := ?_
      right_sorted := ?_
      left_lt := ?_
      right_lt := ?_ }
  · cases c <;> simp only [exitSketch, ExitCoupon.window, ExitCoupon.rect] <;> constructor <;>
      linarith
  · cases c <;> cases c' <;>
      simp only [exitSketch, ExitCoupon.window, ExitCoupon.rect] at h1 h2 <;>
      first
        | rfl
        | (exfalso; linarith)
  · cases c <;> simp [exitSketch, ExitCoupon.below, ExitCoupon.above]
  · exact c.mem_window r h1 h2
  · exact c.passing_through r hr
  all_goals
    obtain ⟨hl, hr⟩ := c.passing_places
  · refine (List.pairwise_map (f := fun r : ExitRibbon => r.place c.rect.2.1)
      (R := fun x y => framePlace x < framePlace y)).1 ?_
    rw [hl]
    cases c <;> simp [framePlace_lt]
    all_goals norm_num
  · refine (List.pairwise_map (f := fun r : ExitRibbon => r.place c.rect.2.1)
      (R := fun x y => framePlace x < framePlace y)).1 ?_
    rw [hr]
    cases c <;> simp [framePlace_lt] <;> norm_num
  · intro r hm
    have key : ∀ x ∈ c.passing.1.map fun r => r.place c.rect.2.1, x < c.rect.1.1 := by
      rw [hl]
      cases c <;> simp [ExitCoupon.rect] <;> norm_num
    exact framePlace_lt.2 (key _ (List.mem_map_of_mem hm))
  · intro r hm
    have key : ∀ x ∈ c.passing.2.map fun r => r.place c.rect.2.1, c.rect.1.2 < x := by
      rw [hr]
      cases c <;> simp [ExitCoupon.rect] <;> norm_num
    exact framePlace_lt.2 (key _ (List.mem_map_of_mem hm))

omit [FrobeniusObj A] in
/-- **The field alone is one window with one rectangle.** -/
theorem isCouponSlab_bareSketch :
    (bareSketch A f).IsCouponSlab (1 - 6 * chartEps) (11 / 2) () [] [] where
  coupon_mem := ⟨show _ < (1 : ℝ) by linarith [chartEps_pos], show (2 : ℝ) < _ by norm_num⟩
  only _ _ _ := rfl
  legs_ne := Or.inr (List.cons_ne_nil _ _)
  mem_all r _ _ := (by decide : ∀ r : BareRibbon,
    r ∈ [] ++ [.left, .into, .right] ++ [] ++ [BareRibbon.exit]) r
  through _ hr := absurd hr (List.not_mem_nil)
  planar _ _ _ _ := rfl
  left_sorted := List.Pairwise.nil
  right_sorted := List.Pairwise.nil
  left_lt _ hr := absurd hr (List.not_mem_nil)
  right_lt _ hr := absurd hr (List.not_mem_nil)

end DefectTQFT.FRS

end
