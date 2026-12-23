/-
The windows with one rectangle of the two sketches of a loop.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Cuts
import Canon.Lemmas.DefectTQFT.FRS.Sketch.CouponSlab

/-!
# The windows with one rectangle

The sketch without the loop lies in the plane of the centres and falls into four windows with one
rectangle each.  The sketch with the loop does so outside the window of its crossings and has nine
windows with one rectangle each.

## Main results

* `DefectTQFT.FRS.isCouponSlab_baseSketch`: the four windows.
* `DefectTQFT.FRS.isCouponSlab_loopSketch`: the nine windows.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The levels between which a rectangle stands alone without the loop. -/
def BaseCoupon.window : BaseCoupon → ℝ × ℝ
  | .pair => (1 - 6 * chartEps, 1 - 23 / 5 * chartEps)
  | .stub => (1 - 23 / 5 * chartEps, 1 - 4 * chartEps)
  | .stubEdge => (1 - 4 * chartEps, 1 - 16 / 5 * chartEps)
  | .field => (1 - 16 / 5 * chartEps, 17 / 5)

/-- The levels between which a rectangle stands alone with the loop. -/
def LoopCoupon.window : LoopCoupon → ℝ × ℝ
  | .base .pair => (1 - 51 / 10 * chartEps, 1 - 23 / 5 * chartEps)
  | .base .field => (1 - 16 / 5 * chartEps, 29 / 10)
  | .base c => c.window
  | .loopPair => (1 - 6 * chartEps, 1 - 57 / 10 * chartEps)
  | .fan => (29 / 10, 243 / 80)
  | .edgeExit => (243 / 80, 25 / 8)
  | .edgeRight => (25 / 8, 129 / 40)
  | .edgeLeft => (129 / 40, 17 / 5)

theorem BaseCoupon.window_mem (c : BaseCoupon) :
    c.window.1 ∈ loopLevels ∧ c.window.2 ∈ loopLevels ∧ c.window.1 < c.window.2 := by
  have := chartEps_pos
  have := chartEps_le
  cases c <;> simp only [window, loopLevels, mem_insert_iff, mem_singleton_iff, true_or,
    or_true, true_and] <;> linarith

theorem LoopCoupon.window_mem (c : LoopCoupon) :
    c.window.1 ∈ loopLevels ∧ c.window.2 ∈ loopLevels ∧ c.window.1 < c.window.2 ∧
      (c.window.2 ≤ 1 - 57 / 10 * chartEps ∨ 1 - 51 / 10 * chartEps ≤ c.window.1) := by
  have := chartEps_pos
  have := chartEps_le
  rcases c with c | _ | _ | _ | _ | _
  all_goals try cases c
  all_goals
    simp only [window, BaseCoupon.window, loopLevels, mem_insert_iff, mem_singleton_iff, true_or,
      or_true, true_and]
    refine ⟨by linarith, ?_⟩
    first
      | exact Or.inl (by linarith)
      | exact Or.inr (by linarith)

/-- The ribbons which pass a rectangle on the left and on the right without the loop. -/
def BaseCoupon.passing : BaseCoupon → List BaseRibbon × List BaseRibbon
  | .pair => ([.left], [.right])
  | .stub => ([.left, .pairField, .pairEdge], [.right])
  | .stubEdge => ([.left, .pairField], [.right])
  | .field => ([], [])

/-- The ribbons which pass a rectangle on the left and on the right with the loop. -/
def LoopCoupon.passing : LoopCoupon → List LoopRibbon × List LoopRibbon
  | .base c => (.armLeft :: c.passing.1.map LoopRibbon.base,
      c.passing.2.map LoopRibbon.base ++ [.armRight])
  | .loopPair => ([.base .left], [.base .right])
  | .fan => ([.armLeft, .base .exit], [.armRight])
  | .edgeExit => ([.armLeft], [.legLeft, .out, .legRight, .armRight])
  | .edgeRight => ([.armLeft, .legLeft, .out], [])
  | .edgeLeft => ([], [.out])

/-- The ribbons of a window are those which pass the rectangle and its legs. -/
theorem BaseCoupon.mem_window (c : BaseCoupon) (r : BaseRibbon)
    (h1 : r.levels.1 < c.window.2) (h2 : c.window.1 < r.levels.2) :
    r ∈ c.passing.1 ++ c.below ++ c.passing.2 ++ c.above := by
  have := chartEps_pos
  have := chartEps_le
  cases c <;> cases r <;>
    simp only [window, BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels] at h1 h2 <;>
    first
      | (exfalso; linarith)
      | decide

/-- The ribbons beside a rectangle cross its whole window. -/
theorem BaseCoupon.passing_through (c : BaseCoupon) (r : BaseRibbon)
    (hr : r ∈ c.passing.1 ++ c.passing.2) :
    r.levels.1 < c.window.1 ∧ c.window.2 < r.levels.2 := by
  have := chartEps_pos
  have := chartEps_le
  cases c <;> cases r <;> simp [passing] at hr <;>
    simp only [window, BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels] <;>
    constructor <;> linarith

/-- The ribbons of a window are those which pass the rectangle and its legs. -/
theorem LoopCoupon.mem_window (c : LoopCoupon) (r : LoopRibbon)
    (h1 : r.levels.1 < c.window.2) (h2 : c.window.1 < r.levels.2) :
    r ∈ c.passing.1 ++ c.below ++ c.passing.2 ++ c.above := by
  have := chartEps_pos
  have := chartEps_le
  rcases r with b | _ | _ | _ | _ | _ | _
  all_goals try cases b
  all_goals rcases c with c | _ | _ | _ | _ | _
  all_goals try cases c
  all_goals
    simp only [window, BaseCoupon.window, LoopRibbon.levels, BaseRibbon.levels, BaseRibbon.toExit,
      ExitRibbon.levels] at h1 h2
  all_goals first
    | (exfalso; linarith)
    | decide

/-- The ribbons beside a rectangle cross its whole window. -/
theorem LoopCoupon.passing_through (c : LoopCoupon) (r : LoopRibbon)
    (hr : r ∈ c.passing.1 ++ c.passing.2) :
    r.levels.1 < c.window.1 ∧ c.window.2 < r.levels.2 := by
  have := chartEps_pos
  have := chartEps_le
  rcases c with c | _ | _ | _ | _ | _
  all_goals try cases c
  all_goals simp only [passing, BaseCoupon.passing, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
  all_goals rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [window, BaseCoupon.window, LoopRibbon.levels, BaseRibbon.levels, BaseRibbon.toExit,
      ExitRibbon.levels]
    constructor <;> linarith

/-- Without the loop every ribbon lies in the plane of the centres. -/
theorem BaseRibbon.planar (r : BaseRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2) :
    r.toExit.depth y = 1 / 2 := by
  rw [← r.depth_eq]
  cases r
  case exit => exact sliceDepth_of_one_le _ (one_le_two.trans hy.1)
  all_goals first
    | rfl
    | exact sliceDepth_of_far _ (by norm_num [BaseRibbon.place, toExit, ExitRibbon.place])
        (by norm_num [BaseRibbon.place, toExit, ExitRibbon.place])

/-- Outside its crossings the sketch with the loop lies in the plane of the centres. -/
theorem LoopRibbon.planar (r : LoopRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2)
    (h : y ≤ 1 - 57 / 10 * chartEps ∨ 1 - 51 / 10 * chartEps ≤ y) : r.depth y = 1 / 2 := by
  have := chartEps_pos
  rcases le_or_gt 1 y with h1 | h1
  · exact (r.depth_of_one_le h1).1
  cases r
  case base b =>
    obtain ⟨e1, e2⟩ := levels_base_le b
    exact b.planar ⟨e1 ▸ hy.1, hy.2.trans e2⟩
  case armLeft | armRight =>
    show sliceDepth _ y = 1 / 2
    rcases h with h | h
    · simp only [place, loopWidth_of_le (show y ≤ 1 - 28 / 5 * chartEps by linarith)]
      exact sliceDepth_of_far _ (by norm_num) (by norm_num)
    · have hs : 29 / 10 ≤ √(861 / 100 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
      simp only [place,
        loopWidth_of_band (show 1 - 26 / 5 * chartEps ≤ y by linarith) h1.le]
      first
        | exact sliceDepth_of_far _ (le_abs.2 (Or.inr (by linarith)))
            (le_abs.2 (Or.inr (by linarith)))
        | exact sliceDepth_of_far _ (le_abs.2 (Or.inl (by linarith)))
            (le_abs.2 (Or.inl (by linarith)))
  all_goals
    exfalso
    simp only [levels] at hy
    linarith [hy.1]

/-- In the band of the crossings and next to the field the vertical ribbons stand at the slots. -/
theorem warpedPath_slot (above : Bool) {y : ℝ}
    (hy : y ∈ Icc (1 - 59 / 10 * chartEps) (1 - 19 / 5 * chartEps)) :
    warpedPath above y = columnSlot above :=
  warpedPath_of_band above (by linarith [hy.1, chartEps_pos]) (by linarith [hy.2, chartEps_pos])

/-- The places at the bottom of a rectangle without the loop. -/
theorem BaseCoupon.passing_lt (c : BaseCoupon) :
    (c.passing.1.Pairwise fun r r' =>
        r.toExit.place c.toExit.rect.2.1 < r'.toExit.place c.toExit.rect.2.1) ∧
    (c.passing.2.Pairwise fun r r' =>
        r.toExit.place c.toExit.rect.2.1 < r'.toExit.place c.toExit.rect.2.1) ∧
    (∀ r ∈ c.passing.1, r.toExit.place c.toExit.rect.2.1 < c.toExit.rect.1.1 ∧
      0 ≤ r.toExit.place c.toExit.rect.2.1) ∧
    ∀ r ∈ c.passing.2, c.toExit.rect.1.2 < r.toExit.place c.toExit.rect.2.1 ∧
      r.toExit.place c.toExit.rect.2.1 ≤ 4 := by
  have := chartEps_pos
  cases c
  case field => simp [passing]
  all_goals
    simp only [passing, toExit, ExitCoupon.rect, List.pairwise_cons, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, BaseRibbon.toExit,
      ExitRibbon.place]
    rw [warpedPath_slot true ⟨by linarith, by linarith⟩,
      warpedPath_slot false ⟨by linarith, by linarith⟩]
    simp [columnSlot]
    norm_num

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A] {U V : C}
  (f : (U ⊗ A) ⊗ V ⟶ A)

/-- **The four windows with one rectangle.** -/
theorem isCouponSlab_baseSketch (c : BaseCoupon) :
    (baseSketch A f).IsCouponSlab c.window.1 c.window.2 c c.passing.1 c.passing.2 := by
  have := chartEps_pos
  have := chartEps_le
  obtain ⟨p1, p2, p3, p4⟩ := c.passing_lt
  refine
    { coupon_mem := ?_
      only := fun c' h1 h2 => ?_
      legs_ne := ?_
      mem_all := fun r h1 h2 => c.mem_window r h1 h2
      through := fun r hr => c.passing_through r hr
      planar := fun r y _ hr => (congrFun r.depth_eq y).trans (r.planar hr)
      left_sorted := p1.imp fun h => loopPlace_lt.2
        (((BaseRibbon.place_eq _ c.bot_le).trans_lt h).trans_eq
          (BaseRibbon.place_eq _ c.bot_le).symm)
      right_sorted := p2.imp fun h => loopPlace_lt.2
        (((BaseRibbon.place_eq _ c.bot_le).trans_lt h).trans_eq
          (BaseRibbon.place_eq _ c.bot_le).symm)
      left_lt := fun r hr => loopPlace_lt.2
        ((BaseRibbon.place_eq _ c.bot_le).trans_lt (p3 r hr).1)
      right_lt := fun r hr => loopPlace_lt.2
        ((p4 r hr).1.trans_eq (BaseRibbon.place_eq _ c.bot_le).symm) }
  · cases c <;> simp only [baseSketch, BaseCoupon.window, BaseCoupon.toExit, ExitCoupon.rect] <;>
      constructor <;> linarith
  · cases c <;> cases c' <;>
      simp only [baseSketch, BaseCoupon.window, BaseCoupon.toExit, ExitCoupon.rect] at h1 h2 <;>
      first
        | rfl
        | (exfalso; linarith)
  · cases c <;> simp [baseSketch, BaseCoupon.below, BaseCoupon.above]

/-- The places at the bottom of a rectangle with the loop. -/
theorem LoopCoupon.passing_lt (c : LoopCoupon) :
    (c.passing.1.Pairwise fun r r' => r.place c.rect.2.1 < r'.place c.rect.2.1) ∧
    (c.passing.2.Pairwise fun r r' => r.place c.rect.2.1 < r'.place c.rect.2.1) ∧
    (∀ r ∈ c.passing.1, r.place c.rect.2.1 < c.rect.1.1) ∧
    ∀ r ∈ c.passing.2, c.rect.1.2 < r.place c.rect.2.1 := by
  have := chartEps_pos
  cases c
  case base c =>
    obtain ⟨p1, p2, p3, p4⟩ := c.passing_lt
    have hw : 23 / 10 ≤ loopWidth c.toExit.rect.2.1 :=
      (loopWidth_ge (by cases c <;> simp only [BaseCoupon.toExit, ExitCoupon.rect] <;>
        linarith)).2 (by cases c <;> simp only [BaseCoupon.toExit, ExitCoupon.rect] <;>
          linarith [chartEps_le])
    have hr : c.toExit.rect.1 ≤ (4, 4) ∧ (0, 0) ≤ c.toExit.rect.1 := by
      cases c <;> simp [BaseCoupon.toExit, ExitCoupon.rect, Prod.le_def] <;> norm_num
    simp only [passing, rect, List.pairwise_cons, List.pairwise_map, List.pairwise_append,
      List.mem_map, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, forall_eq]
    refine ⟨⟨fun r hr' => ?_, p1⟩, ⟨p2, ⟨fun _ h => h.elim, List.Pairwise.nil⟩,
      fun r hr' => ?_⟩, ⟨?_, fun r hr' => (p3 r hr').1⟩,
      ?_⟩
    · show 2 - loopWidth _ < r.toExit.place _
      linarith [(p3 r hr').2]
    · show r.toExit.place _ < 2 + loopWidth _
      linarith [(p4 r hr').2]
    · show 2 - loopWidth _ < c.toExit.rect.1.1
      linarith [hr.2.1]
    · rintro r (⟨q, hq, rfl⟩ | rfl)
      · exact (p4 q hq).1
      · show c.toExit.rect.1.2 < 2 + loopWidth _
        linarith [hr.1.2]
  all_goals simp [passing, rect, LoopRibbon.place, BaseRibbon.toExit, ExitRibbon.place,
    exitPath_of_ge (le_refl (3 : ℝ)),
    loopWidth_of_ge (show (14 / 5 : ℝ) ≤ 3 by norm_num),
    loopWidth_of_ge (show (14 / 5 : ℝ) ≤ 61 / 20 by norm_num),
    loopWidth_of_ge (show (14 / 5 : ℝ) ≤ 63 / 20 by norm_num),
    warpedPath_slot true (y := 1 - 59 / 10 * chartEps) ⟨le_rfl, by linarith⟩,
    warpedPath_slot false (y := 1 - 59 / 10 * chartEps) ⟨le_rfl, by linarith⟩, columnSlot]
  all_goals norm_num

/-- **The nine windows with one rectangle.** -/
theorem isCouponSlab_loopSketch (c : LoopCoupon) :
    (loopSketch A f).IsCouponSlab c.window.1 c.window.2 c c.passing.1 c.passing.2 := by
  have := chartEps_pos
  have := chartEps_le
  obtain ⟨p1, p2, p3, p4⟩ := c.passing_lt
  refine
    { coupon_mem := ?_
      only := fun c' h1 h2 => ?_
      legs_ne := ?_
      mem_all := fun r h1 h2 => c.mem_window r h1 h2
      through := fun r hr => c.passing_through r hr
      planar := fun r y hy hr => r.planar hr
        (c.window_mem.2.2.2.imp hy.2.trans fun h => h.trans hy.1)
      left_sorted := p1.imp fun h => loopPlace_lt.2 h
      right_sorted := p2.imp fun h => loopPlace_lt.2 h
      left_lt := fun r hr => loopPlace_lt.2 (p3 r hr)
      right_lt := fun r hr => loopPlace_lt.2 (p4 r hr) }
  · rcases c with c | _ | _ | _ | _ | _
    all_goals try cases c
    all_goals simp only [loopSketch, LoopCoupon.window, BaseCoupon.window, LoopCoupon.rect,
      BaseCoupon.toExit, ExitCoupon.rect]
    all_goals constructor <;> linarith
  · rcases c with c | _ | _ | _ | _ | _
    all_goals try cases c
    all_goals rcases c' with c' | _ | _ | _ | _ | _
    all_goals try cases c'
    all_goals simp only [loopSketch, LoopCoupon.window, BaseCoupon.window, LoopCoupon.rect,
      BaseCoupon.toExit, ExitCoupon.rect] at h1 h2
    all_goals first
      | rfl
      | (exfalso; linarith)
  · rcases c with c | _ | _ | _ | _ | _
    all_goals try cases c
    all_goals simp [loopSketch, LoopCoupon.below, LoopCoupon.above, BaseCoupon.below,
      BaseCoupon.above]

end DefectTQFT.FRS

end
