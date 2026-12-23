/-
The two sketches of a loop around the fragment of a bulk insertion.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.Models
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.LoopSketch.Width

/-!
# The sketches of a loop around a fragment

Around the field of a bulk insertion the fragment with one exit shows the pair with an edge and a
one-legged vertex, the field, and the ribbon that leaves it straight upwards.  With a loop, a second
pair stands below, between the two vertical ribbons; its legs pass under the ribbon of `U` and
over that of `V`, rise beside the field along a circle around the insertion, and are joined above
it to the exit by a vertex with four legs and three edges.

## Main definitions

* `DefectTQFT.FRS.baseSketch`: the sketch without the loop.
* `DefectTQFT.FRS.loopSketch`: the sketch with the loop.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The place in the cube of a first coordinate of the plane of the chart of a loop. -/
def loopPlace (x : ℝ) : ℝ :=
  (x + 1) / 6

theorem loopPlace_lt {x x' : ℝ} : loopPlace x < loopPlace x' ↔ x < x' := by
  simp only [loopPlace]
  constructor <;> intro h <;> linarith

theorem loopPlace_le {x x' : ℝ} : loopPlace x ≤ loopPlace x' ↔ x ≤ x' := by
  simp only [loopPlace]
  constructor <;> intro h <;> linarith

theorem loopPlace_inj {x x' : ℝ} : loopPlace x = loopPlace x' ↔ x = x' := by
  simp only [loopPlace]
  constructor <;> intro h <;> linarith

/-- Over a slot the slice lies off the middle plane, on the side of the slot. -/
theorem sliceDepth_warpedPath (above : Bool) {y : ℝ} (h : y ∈ Ico (1 - 8 * chartEps) 1) :
    sliceDepth (warpedPath above y) y = 1 / 2 - liftProfile y * columnSide above ∧
      0 < liftProfile y := by
  have := chartEps_pos
  have := chartEps_le
  obtain ⟨h1, h2⟩ := warpedPath_mem above (Ico_subset_Icc_self h)
  rw [sliceDepth, (columnWeights_of_near above (x := warpedPath above y)
    (abs_le.2 ⟨by linarith, by linarith⟩)).2]
  exact ⟨rfl, liftProfile_pos (by linarith [h.1]) h.2⟩

/-- The ribbons without the loop. -/
inductive BaseRibbon
  | left
  | right
  | pairField
  | pairEdge
  | stub
  | exit
  deriving DecidableEq

instance : Fintype BaseRibbon :=
  ⟨{.left, .right, .pairField, .pairEdge, .stub, .exit}, fun r => by cases r <;> simp⟩

/-- The rectangles without the loop. -/
inductive BaseCoupon
  | pair
  | stub
  | stubEdge
  | field
  deriving DecidableEq

instance : Fintype BaseCoupon :=
  ⟨{.pair, .stub, .stubEdge, .field}, fun c => by cases c <;> simp⟩

/-- The ribbons with the loop. -/
inductive LoopRibbon
  | base (r : BaseRibbon)
  | armLeft
  | armRight
  | legExit
  | legLeft
  | out
  | legRight
  deriving DecidableEq

instance : Fintype LoopRibbon :=
  ⟨Finset.univ.image LoopRibbon.base ∪ {.armLeft, .armRight, .legExit, .legLeft, .out, .legRight},
    fun r => by cases r <;> simp⟩

/-- The rectangles with the loop. -/
inductive LoopCoupon
  | base (c : BaseCoupon)
  | loopPair
  | fan
  | edgeExit
  | edgeRight
  | edgeLeft
  deriving DecidableEq

instance : Fintype LoopCoupon :=
  ⟨Finset.univ.image LoopCoupon.base ∪ {.loopPair, .fan, .edgeExit, .edgeRight, .edgeLeft},
    fun c => by cases c <;> simp⟩

namespace BaseRibbon

/-- The ribbon of the fragment with one exit. -/
def toExit : BaseRibbon → ExitRibbon
  | left => .left
  | right => .right
  | pairField => .pairField
  | pairEdge => .pairEdge
  | stub => .stub
  | exit => .exit

/-- The levels at which a ribbon starts and ends; the exit runs to the top. -/
def levels : BaseRibbon → ℝ × ℝ
  | exit => (2, 19 / 4)
  | r => r.toExit.levels

/-- The first coordinate in the plane of the chart: without the loop the exit is straight. -/
def place : BaseRibbon → ℝ → ℝ
  | exit => fun _ => 2
  | r => r.toExit.place

/-- The depth: the two vertical ribbons run in the middle plane, the others in the slice. -/
def depth : BaseRibbon → ℝ → ℝ
  | left => fun _ => 1 / 2
  | right => fun _ => 1 / 2
  | r => fun y => sliceDepth (r.place y) y

/-- Up to the level `59 / 20` the places are those of the fragment with one exit. -/
theorem place_eq (r : BaseRibbon) {y : ℝ} (h : y ≤ 59 / 20) : r.place y = r.toExit.place y := by
  cases r
  case exit => exact (exitPath_of_le h).symm
  all_goals rfl

theorem depth_eq (r : BaseRibbon) : r.depth = r.toExit.depth := by
  cases r
  case exit =>
    funext y
    show sliceDepth 2 y = sliceDepth (exitPath y) y
    rcases le_or_gt y (59 / 20) with h | h
    · rw [exitPath_of_le h]
    · rw [sliceDepth_of_one_le _ (by linarith), sliceDepth_of_one_le _ (by linarith)]
  all_goals rfl

theorem contDiff_place (r : BaseRibbon) : ContDiff ℝ ∞ r.place := by
  have h := r.toExit.contDiff_place
  cases r
  case exit => exact contDiff_const
  all_goals exact h

/-- An interval which holds the places of a ribbon. -/
def range (r : BaseRibbon) : ℝ × ℝ :=
  r.toExit.range

theorem place_mem_range (r : BaseRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2) :
    r.toExit.place y ∈ Icc r.range.1 r.range.2 := by
  cases r
  case exit => exact exitPath_mem y
  all_goals exact ExitRibbon.place_mem_range _ hy

/-- Two ribbons never meet. -/
theorem apart (r r' : BaseRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2)
    (hy' : y ∈ Icc r'.levels.1 r'.levels.2) (hp : r.toExit.place y = r'.toExit.place y) :
    r = r' := by
  obtain ⟨a, b⟩ := r.place_mem_range hy
  obtain ⟨a', b'⟩ := r'.place_mem_range hy'
  have := chartEps_pos
  have := chartEps_le
  cases r <;> cases r' <;> first
    | rfl
    | (exfalso; simp only [levels, range, toExit, ExitRibbon.levels, ExitRibbon.range, mem_Icc]
          at hy hy' a b a' b'
       simp only [toExit] at hp
       linarith [hy.1, hy.2, hy'.1, hy'.2])

theorem place_bounds (r : BaseRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2) :
    r.place y ∈ Ioo (-1 : ℝ) 5 := by
  obtain ⟨h1, h2⟩ := r.place_mem_range hy
  cases r
  case exit => simp [place]; norm_num
  all_goals
    simp only [range, toExit, ExitRibbon.range] at h1 h2
    simp only [place, toExit, mem_Ioo]
    constructor <;> linarith

end BaseRibbon

namespace LoopRibbon

/-- The first coordinate in the plane of the chart. -/
def place : LoopRibbon → ℝ → ℝ
  | base r => r.toExit.place
  | armLeft => fun y => 2 - loopWidth y
  | armRight => fun y => 2 + loopWidth y
  | legExit => fun _ => 27 / 20
  | legLeft => fun _ => 7 / 4
  | out => fun _ => 2
  | legRight => fun _ => 5 / 2

/-- The depth: the two vertical ribbons run in the middle plane, the others in the slice. -/
def depth : LoopRibbon → ℝ → ℝ
  | base r => r.toExit.depth
  | r => fun y => sliceDepth (r.place y) y

/-- The levels at which the ribbon starts and ends; the exit ends on its edge. -/
def levels : LoopRibbon → ℝ × ℝ
  | base .exit => (2, 61 / 20)
  | base r => r.levels
  | armLeft => (1 - 23 / 4 * chartEps, 13 / 4)
  | armRight => (1 - 23 / 4 * chartEps, 63 / 20)
  | legExit => (121 / 40, 61 / 20)
  | legLeft => (121 / 40, 13 / 4)
  | out => (121 / 40, 19 / 4)
  | legRight => (121 / 40, 63 / 20)

theorem contDiff_place (r : LoopRibbon) : ContDiff ℝ ∞ r.place := by
  cases r
  exacts [ExitRibbon.contDiff_place _, contDiff_const.sub contDiff_loopWidth,
    contDiff_const.add contDiff_loopWidth, contDiff_const, contDiff_const, contDiff_const,
    contDiff_const]

theorem contDiff_depth (r : LoopRibbon) : ContDiff ℝ ∞ r.depth := by
  cases r
  case base r => exact r.toExit.contDiff_depth
  all_goals exact contDiff_sliceDepth (contDiff_place _)

/-- From the level `1` on every ribbon lies in the middle plane. -/
theorem depth_of_one_le (r : LoopRibbon) {y : ℝ} (h : 1 ≤ y) :
    r.depth y = 1 / 2 ∧ deriv r.depth y = 0 := by
  cases r
  case base b =>
    cases b <;> first
      | exact ⟨rfl, deriv_const _ _⟩
      | exact ⟨sliceDepth_of_one_le _ h,
          deriv_sliceDepth_of_one_le (ExitRibbon.contDiff_place _) h⟩
  all_goals exact ⟨sliceDepth_of_one_le _ h, deriv_sliceDepth_of_one_le (contDiff_place _) h⟩

/-- An interval which holds the places of a ribbon. -/
def range : LoopRibbon → ℝ × ℝ
  | base r => r.range
  | armLeft => (-19 / 20, 19 / 10)
  | armRight => (21 / 10, 99 / 20)
  | legExit => (27 / 20, 27 / 20)
  | legLeft => (7 / 4, 7 / 4)
  | out => (2, 2)
  | legRight => (5 / 2, 5 / 2)

theorem levels_base_le (r : BaseRibbon) :
    (base r).levels.1 = r.levels.1 ∧ (base r).levels.2 ≤ r.levels.2 := by
  cases r <;> first
    | exact ⟨rfl, le_rfl⟩
    | exact ⟨rfl, by simp [levels, BaseRibbon.levels]; norm_num⟩

theorem place_mem_range (r : LoopRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2) :
    r.place y ∈ Icc r.range.1 r.range.2 := by
  obtain ⟨w1, w2⟩ := loopWidth_mem y
  cases r
  case base r =>
    obtain ⟨e1, e2⟩ := levels_base_le r
    exact r.place_mem_range ⟨e1 ▸ hy.1, hy.2.trans e2⟩
  all_goals
    simp only [place, range, mem_Icc]
    constructor <;> linarith

/-- The place of a ribbon from the level `3` on. -/
def highPlace : LoopRibbon → ℝ
  | base _ => 1
  | armLeft => 0
  | armRight => 4
  | legExit => 27 / 20
  | legLeft => 7 / 4
  | out => 2
  | legRight => 5 / 2

/-- Between the field and the last edge the ribbons stand still. -/
theorem place_high (r : LoopRibbon) {y : ℝ} (h₁ : 3 ≤ y)
    (hy : y ∈ Icc r.levels.1 r.levels.2) :
    r.place y = r.highPlace ∧ ∀ b, r = base b → b = .exit := by
  have := chartEps_pos
  cases r
  case base b =>
    cases b
    case exit => exact ⟨exitPath_of_ge (by linarith), fun b h => (LoopRibbon.base.inj h).symm⟩
    all_goals
      simp only [levels, BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels, mem_Icc] at hy
      exfalso
      linarith
  all_goals refine ⟨?_, fun b h => nomatch h⟩
  case armLeft | armRight =>
    simp only [place, highPlace, loopWidth_of_ge (show (14 / 5 : ℝ) ≤ y by linarith)]
    norm_num
  all_goals rfl

/-- Below the legs the ribbons are those of the field alone and the two sides of the loop. -/
theorem low_cases (r : LoopRibbon) {y : ℝ} (h : y < 3) (hy : y ∈ Icc r.levels.1 r.levels.2) :
    (∃ b, r = base b) ∨ r = armLeft ∨ r = armRight := by
  cases r
  case base b => exact Or.inl ⟨b, rfl⟩
  case armLeft => exact Or.inr (Or.inl rfl)
  case armRight => exact Or.inr (Or.inr rfl)
  all_goals
    simp only [levels, mem_Icc] at hy
    exfalso
    linarith [hy.1]

/-- A side of the loop does not meet the ribbons of the field. -/
theorem arm_apart {r : LoopRibbon} (hr : r = armLeft ∨ r = armRight) (b : BaseRibbon) {y : ℝ}
    (hy : y ∈ Icc r.levels.1 r.levels.2) (hy' : y ∈ Icc (base b).levels.1 (base b).levels.2)
    (hd : r.depth y = (base b).depth y) (hp : r.place y = (base b).place y) : False := by
  have := chartEps_pos
  have := chartEps_le
  have hcross : ∀ above x, y ∈ Icc (1 - 8 * chartEps) 1 → x = warpedPath above y →
      sliceDepth x y = 1 / 2 → x = columnSlot above ∧ y = 1 := by
    intro above x h hx hd
    rcases h.2.lt_or_eq with hlt | rfl
    · obtain ⟨e, hpos⟩ := sliceDepth_warpedPath above ⟨h.1, hlt⟩
      rw [hx, e] at hd
      cases above <;> simp [columnSide] at hd <;> linarith
    · exact ⟨hx.trans (warpedPath_one _), rfl⟩
  have hw := loopWidth_mem y
  obtain ⟨a', b'⟩ := (base b).place_mem_range hy'
  rcases hr with rfl | rfl <;> cases b <;>
    simp only [levels, BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels, range,
      BaseRibbon.range, ExitRibbon.range, mem_Icc] at hy hy' a' b' <;>
    simp only [place, depth, BaseRibbon.toExit, ExitRibbon.place, ExitRibbon.depth]
      at hp hd a' b' <;>
    first
      | linarith [hw.1]
      | linarith [(loopWidth_ge (y := y) (by linarith)).1]
      | (obtain ⟨e, rfl⟩ := hcross true _ ⟨by linarith, by linarith⟩ hp hd
         rw [columnSlot, if_pos rfl] at e
         linarith [(loopWidth_ge (y := 1) (by linarith)).1])
      | (obtain ⟨e, rfl⟩ := hcross false _ ⟨by linarith, by linarith⟩ hp hd
         simp only [columnSlot, Bool.false_eq_true, if_false] at e
         linarith [(loopWidth_ge (y := 1) (by linarith)).1])

/-- Two ribbons never meet. -/
theorem apart (r r' : LoopRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2)
    (hy' : y ∈ Icc r'.levels.1 r'.levels.2) (hd : r.depth y = r'.depth y)
    (hp : r.place y = r'.place y) : r = r' := by
  rcases lt_or_ge y 3 with h | h
  · rcases r.low_cases h hy with ⟨b, rfl⟩ | hr <;> rcases r'.low_cases h hy' with ⟨b', rfl⟩ | hr'
    · obtain ⟨e1, e2⟩ := levels_base_le b
      obtain ⟨e1', e2'⟩ := levels_base_le b'
      rw [b.apart b' ⟨e1 ▸ hy.1, hy.2.trans e2⟩ ⟨e1' ▸ hy'.1, hy'.2.trans e2'⟩ hp]
    · exact (arm_apart hr' b hy' hy hd.symm hp.symm).elim
    · exact (arm_apart hr b' hy hy' hd hp).elim
    · have := (loopWidth_mem y).1
      rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl <;> first
        | rfl
        | (simp only [place] at hp; linarith)
  rcases le_or_gt y (13 / 4) with h' | h'
  · obtain ⟨e, he⟩ := r.place_high (by linarith) hy
    obtain ⟨e', he'⟩ := r'.place_high (by linarith) hy'
    rw [e, e'] at hp
    cases r <;> cases r' <;> simp only [highPlace] at hp <;> first
      | rfl
      | rw [he _ rfl, he' _ rfl]
      | (exfalso; linarith)
  · have key : ∀ q : LoopRibbon, y ≤ q.levels.2 → q = out := fun q hq => by
      have := chartEps_le
      rcases q with q | _ | _ | _ | _ | _ | _
      all_goals try cases q
      all_goals first
        | rfl
        | (simp only [levels, BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels] at hq
           exfalso
           linarith [chartEps_pos])
    rw [key r hy.2, key r' hy'.2]

/-- Bounds for the places. -/
theorem place_bounds (r : LoopRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2) :
    r.place y ∈ Ioo (-1 : ℝ) 5 := by
  obtain ⟨h1, h2⟩ := r.place_mem_range hy
  rcases r with r | _ | _ | _ | _ | _ | _
  all_goals try cases r
  all_goals
    simp only [range, BaseRibbon.range, BaseRibbon.toExit, ExitRibbon.range] at h1 h2
    constructor <;> linarith

end LoopRibbon

namespace BaseCoupon

/-- The rectangle of the fragment with one exit. -/
def toExit : BaseCoupon → ExitCoupon
  | pair => .pair
  | stub => .stub
  | stubEdge => .stubEdge
  | field => .field

open BaseRibbon in
/-- The ribbons which enter a rectangle. -/
def below : BaseCoupon → List BaseRibbon
  | pair => []
  | .stub => []
  | stubEdge => [pairEdge, BaseRibbon.stub]
  | field => [left, pairField, right]

open BaseRibbon in
/-- The ribbons which leave a rectangle. -/
def above : BaseCoupon → List BaseRibbon
  | pair => [pairField, pairEdge]
  | .stub => [BaseRibbon.stub]
  | stubEdge => []
  | field => [exit]

theorem map_below (c : BaseCoupon) : c.below.map BaseRibbon.toExit = c.toExit.below := by
  cases c <;> rfl

theorem map_above (c : BaseCoupon) : c.above.map BaseRibbon.toExit = c.toExit.above := by
  cases c <;> rfl

theorem rect_bounds (c : BaseCoupon) : -1 < c.toExit.rect.1.1 ∧ c.toExit.rect.1.2 < 5 := by
  cases c <;> norm_num [toExit, ExitCoupon.rect]

/-- Apart from its legs no ribbon meets a rectangle in the middle plane. -/
theorem avoid (r : BaseRibbon) (c : BaseCoupon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2)
    (hc : y ∈ Icc c.toExit.rect.2.1 c.toExit.rect.2.2)
    (hp : r.toExit.place y ∈ Icc c.toExit.rect.1.1 c.toExit.rect.1.2) :
    (r ∈ c.below ∧ y = r.levels.2) ∨ (r ∈ c.above ∧ y = r.levels.1) := by
  have := chartEps_pos
  have := chartEps_le
  cases r
  case exit =>
    cases c <;> simp only [BaseRibbon.levels, toExit, ExitCoupon.rect, mem_Icc] at hy hc <;> first
      | (exfalso; linarith [hy.1, hy.2, hc.1, hc.2])
      | exact Or.inr ⟨by simp [above], le_antisymm hc.2 hy.1⟩
  all_goals
    rcases c.toExit.avoid _ hy hc hp with ⟨hm, e⟩ | ⟨hm, e⟩
    · exact Or.inl ⟨by cases c <;> simp_all [below, toExit, ExitCoupon.below, BaseRibbon.toExit], e⟩
    · exact Or.inr ⟨by cases c <;> simp_all [above, toExit, ExitCoupon.above, BaseRibbon.toExit], e⟩

theorem finish_below (c : BaseCoupon) (r : BaseRibbon) (hr : r ∈ c.below) :
    r.levels.2 = c.toExit.rect.2.1 ∧ r.toExit.depth c.toExit.rect.2.1 = 1 / 2 ∧
      deriv r.toExit.depth c.toExit.rect.2.1 = 0 ∧
      r.toExit.place c.toExit.rect.2.1 ∈ Ioo c.toExit.rect.1.1 c.toExit.rect.1.2 := by
  obtain ⟨h1, h⟩ := c.toExit.finish_below _ (c.map_below ▸ List.mem_map_of_mem hr)
  refine ⟨Eq.trans ?_ h1, h⟩
  cases r with
  | exit => cases c <;> simp [below] at hr
  | _ => rfl

theorem start_above (c : BaseCoupon) (r : BaseRibbon) (hr : r ∈ c.above) :
    r.levels.1 = c.toExit.rect.2.2 ∧ r.toExit.depth c.toExit.rect.2.2 = 1 / 2 ∧
      deriv r.toExit.depth c.toExit.rect.2.2 = 0 ∧
      r.toExit.place c.toExit.rect.2.2 ∈ Ioo c.toExit.rect.1.1 c.toExit.rect.1.2 := by
  obtain ⟨h1, h⟩ := c.toExit.start_above _ (c.map_above ▸ List.mem_map_of_mem hr)
  refine ⟨Eq.trans ?_ h1, h⟩
  cases r <;> rfl

theorem below_sorted (c : BaseCoupon) :
    c.below.Pairwise fun r r' =>
      r.toExit.place c.toExit.rect.2.1 < r'.toExit.place c.toExit.rect.2.1 := by
  cases c <;> simp [below, toExit, BaseRibbon.toExit, ExitCoupon.rect, ExitRibbon.place,
    warpedPath_one, columnSlot] <;> norm_num

theorem above_sorted (c : BaseCoupon) :
    c.above.Pairwise fun r r' =>
      r.toExit.place c.toExit.rect.2.2 < r'.toExit.place c.toExit.rect.2.2 := by
  cases c <;> simp [above, toExit, BaseRibbon.toExit, ExitCoupon.rect, ExitRibbon.place]
  norm_num

theorem top_le (c : BaseCoupon) : c.toExit.rect.2.2 ≤ 59 / 20 := by
  have := chartEps_pos
  cases c <;> simp only [toExit, ExitCoupon.rect] <;> linarith

theorem bot_le (c : BaseCoupon) : c.toExit.rect.2.1 ≤ 59 / 20 :=
  c.toExit.rect_bounds.2.2.2.le.trans c.top_le

theorem rect_disjoint {c c' : BaseCoupon} (h : c ≠ c') :
    c.toExit.rect.1.2 < c'.toExit.rect.1.1 ∨ c'.toExit.rect.1.2 < c.toExit.rect.1.1 ∨
      c.toExit.rect.2.2 < c'.toExit.rect.2.1 ∨ c'.toExit.rect.2.2 < c.toExit.rect.2.1 :=
  ExitCoupon.rect_disjoint fun e => h (by cases c <;> cases c' <;> first | rfl | cases e)

end BaseCoupon

namespace LoopCoupon

/-- The sides and bases of a rectangle in the plane of the chart. -/
def rect : LoopCoupon → (ℝ × ℝ) × (ℝ × ℝ)
  | base c => c.toExit.rect
  | loopPair => ((7 / 4, 9 / 4), (1 - 59 / 10 * chartEps, 1 - 23 / 4 * chartEps))
  | fan => ((5 / 4, 11 / 4), (3, 121 / 40))
  | edgeExit => ((4 / 5, 3 / 2), (61 / 20, 31 / 10))
  | edgeRight => ((9 / 4, 17 / 4), (63 / 20, 16 / 5))
  | edgeLeft => ((-1 / 5, 9 / 5), (13 / 4, 33 / 10))

open LoopRibbon in
/-- The ribbons which enter a rectangle. -/
def below : LoopCoupon → List LoopRibbon
  | .base c => c.below.map LoopRibbon.base
  | loopPair => []
  | fan => []
  | edgeExit => [LoopRibbon.base .exit, legExit]
  | edgeRight => [legRight, armRight]
  | edgeLeft => [armLeft, legLeft]

open LoopRibbon in
/-- The ribbons which leave a rectangle. -/
def above : LoopCoupon → List LoopRibbon
  | .base c => c.above.map LoopRibbon.base
  | loopPair => [armLeft, armRight]
  | fan => [legExit, legLeft, out, legRight]
  | _ => []

theorem rect_bounds (c : LoopCoupon) :
    -1 < c.rect.1.1 ∧ c.rect.1.1 < c.rect.1.2 ∧ c.rect.1.2 < 5 ∧ c.rect.2.1 < c.rect.2.2 := by
  have := chartEps_pos
  cases c
  case base c =>
    exact ⟨c.rect_bounds.1, c.toExit.rect_bounds.2.1, c.rect_bounds.2, c.toExit.rect_bounds.2.2.2⟩
  all_goals simp only [rect]; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem rect_disjoint {c c' : LoopCoupon} (h : c ≠ c') :
    c.rect.1.2 < c'.rect.1.1 ∨ c'.rect.1.2 < c.rect.1.1 ∨ c.rect.2.2 < c'.rect.2.1 ∨
      c'.rect.2.2 < c.rect.2.1 := by
  have := chartEps_pos
  have := chartEps_le
  rcases c with c | _ | _ | _ | _ | _ <;> rcases c' with c' | _ | _ | _ | _ | _
  case base.base => exact BaseCoupon.rect_disjoint fun e => h (e ▸ rfl)
  all_goals try cases c
  all_goals try cases c'
  all_goals first
    | exact absurd rfl h
    | (simp only [rect, BaseCoupon.toExit, ExitCoupon.rect]; first
        | exact Or.inr (Or.inr (Or.inl (by linarith)))
        | exact Or.inr (Or.inr (Or.inr (by linarith))))

theorem finish_below (c : LoopCoupon) (r : LoopRibbon) (hr : r ∈ c.below) :
    r.levels.2 = c.rect.2.1 ∧ r.depth c.rect.2.1 = 1 / 2 ∧ deriv r.depth c.rect.2.1 = 0 ∧
      r.place c.rect.2.1 ∈ Ioo c.rect.1.1 c.rect.1.2 := by
  cases c
  case base c =>
    obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
    obtain ⟨h1, h⟩ := c.finish_below r hr'
    refine ⟨Eq.trans ?_ h1, h⟩
    cases r with
    | exit => cases c <;> simp [BaseCoupon.below] at hr'
    | _ => rfl
  all_goals simp only [below, List.mem_cons, List.not_mem_nil, or_false] at hr
  all_goals rcases hr with rfl | rfl
  all_goals
    refine ⟨rfl, (LoopRibbon.depth_of_one_le _ (by norm_num [rect])).1,
      (LoopRibbon.depth_of_one_le _ (by norm_num [rect])).2, ?_⟩
    simp only [LoopRibbon.place, BaseRibbon.toExit, ExitRibbon.place, rect, mem_Ioo,
      exitPath_of_ge (show (3 : ℝ) ≤ 61 / 20 by norm_num),
      loopWidth_of_ge (show (14 / 5 : ℝ) ≤ 13 / 4 by norm_num),
      loopWidth_of_ge (show (14 / 5 : ℝ) ≤ 63 / 20 by norm_num)]
    norm_num

theorem start_above (c : LoopCoupon) (r : LoopRibbon) (hr : r ∈ c.above) :
    r.levels.1 = c.rect.2.2 ∧ r.depth c.rect.2.2 = 1 / 2 ∧ deriv r.depth c.rect.2.2 = 0 ∧
      r.place c.rect.2.2 ∈ Ioo c.rect.1.1 c.rect.1.2 := by
  have hε := chartEps_pos
  cases c
  case base c =>
    obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
    obtain ⟨h1, h⟩ := c.start_above r hr'
    exact ⟨(LoopRibbon.levels_base_le r).1.trans h1, h⟩
  case loopPair =>
    simp only [above, List.mem_cons, List.not_mem_nil, or_false] at hr
    have hw : ∀ᶠ y in 𝓝 (1 - 23 / 4 * chartEps), loopWidth y = 1 / 10 :=
      mem_of_superset (Iio_mem_nhds (show 1 - 23 / 4 * chartEps < 1 - 28 / 5 * chartEps by
        linarith)) fun y hy => loopWidth_of_le (le_of_lt hy)
    rcases hr with rfl | rfl
    all_goals
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only [LoopRibbon.depth, LoopRibbon.place, rect, mem_Ioo,
        hw.self_of_nhds]
      · exact sliceDepth_of_far _ (by norm_num) (by norm_num)
      · refine (Filter.EventuallyEq.deriv_eq (hw.mono fun y hy => ?_)).trans
          (deriv_const _ (1 / 2 : ℝ))
        rw [hy]
        exact sliceDepth_of_far _ (by norm_num) (by norm_num)
      · norm_num
  case fan =>
    simp only [above, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    all_goals
      refine ⟨rfl, (LoopRibbon.depth_of_one_le _ (by norm_num [rect])).1,
        (LoopRibbon.depth_of_one_le _ (by norm_num [rect])).2, ?_⟩
      simp only [LoopRibbon.place, rect, mem_Ioo]
      norm_num
  all_goals simp [above] at hr

/-- Apart from its legs no ribbon meets a rectangle in the middle plane. -/
theorem avoid (r : LoopRibbon) (c : LoopCoupon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2)
    (hc : y ∈ Icc c.rect.2.1 c.rect.2.2) (hp : r.place y ∈ Icc c.rect.1.1 c.rect.1.2) :
    (r ∈ c.below ∧ y = r.levels.2) ∨ (r ∈ c.above ∧ y = r.levels.1) := by
  have := chartEps_pos
  have := chartEps_le
  cases c
  case base c =>
    have hy2 : y ≤ 2 := hc.2.trans (by
      cases c <;> simp only [rect, BaseCoupon.toExit, ExitCoupon.rect] <;> linarith)
    rcases r.low_cases (by linarith) hy with ⟨b, rfl⟩ | hr
    · obtain ⟨e1, e2⟩ := LoopRibbon.levels_base_le b
      rcases c.avoid b ⟨e1 ▸ hy.1, hy.2.trans e2⟩ hc hp with ⟨hm, e⟩ | ⟨hm, e⟩
      · exact Or.inl ⟨List.mem_map_of_mem hm, le_antisymm hy.2 (e ▸ e2)⟩
      · exact Or.inr ⟨List.mem_map_of_mem hm, e.trans e1.symm⟩
    · exfalso
      obtain ⟨w1, w2⟩ := loopWidth_ge (y := y) (le_trans (by
        cases c <;> simp only [rect, BaseCoupon.toExit, ExitCoupon.rect] <;> linarith) hc.1)
      rcases hr with rfl | rfl <;> cases c <;>
        simp only [rect, BaseCoupon.toExit, ExitCoupon.rect, LoopRibbon.place, mem_Icc] at hc hp <;>
        linarith [hp.1, hp.2, w2 hy2]
  case loopPair =>
    obtain ⟨a, b⟩ := r.place_mem_range hy
    have hy1 : y < 3 := hc.2.trans_lt (by simp only [rect]; linarith)
    rcases r.low_cases hy1 hy with ⟨q, rfl⟩ | hr
    · cases q <;>
        simp only [LoopRibbon.levels, LoopRibbon.range, BaseRibbon.levels, BaseRibbon.range,
          BaseRibbon.toExit, ExitRibbon.levels, ExitRibbon.range, rect, mem_Icc]
          at hy hc hp a b <;>
        (exfalso; linarith [hy.1, hy.2, hc.1, hc.2, hp.1, hp.2])
    · rcases hr with rfl | rfl <;>
        exact Or.inr ⟨by simp [above], le_antisymm (hc.2.trans_eq rfl) hy.1⟩
  all_goals
    simp only [rect, mem_Icc] at hc
    obtain ⟨e, he⟩ := r.place_high (by linarith) hy
    rw [e] at hp
    rcases r with q | _ | _ | _ | _ | _ | _
    all_goals try obtain rfl := he q rfl
    all_goals simp only [rect, LoopRibbon.highPlace, LoopRibbon.levels, mem_Icc] at hy hp
    all_goals first
      | (exfalso; linarith [hy.1, hy.2, hp.1, hp.2])
      | exact Or.inl ⟨by simp [below], le_antisymm hy.2 hc.1⟩
      | exact Or.inr ⟨by simp [above], le_antisymm hc.2 hy.1⟩

theorem below_sorted (c : LoopCoupon) :
    c.below.Pairwise fun r r' => r.place c.rect.2.1 < r'.place c.rect.2.1 := by
  cases c
  case base c => exact List.pairwise_map.2 c.below_sorted
  all_goals simp [below, rect, LoopRibbon.place, BaseRibbon.toExit, ExitRibbon.place,
    exitPath_of_ge (show (3 : ℝ) ≤ 61 / 20 by norm_num),
    loopWidth_of_ge (show (14 / 5 : ℝ) ≤ 13 / 4 by norm_num),
    loopWidth_of_ge (show (14 / 5 : ℝ) ≤ 63 / 20 by norm_num)]
  all_goals norm_num

theorem above_sorted (c : LoopCoupon) :
    c.above.Pairwise fun r r' => r.place c.rect.2.2 < r'.place c.rect.2.2 := by
  have hε := chartEps_pos
  cases c
  case base c => exact List.pairwise_map.2 c.above_sorted
  all_goals simp [above, rect, LoopRibbon.place,
    loopWidth_of_le (show 1 - 23 / 4 * chartEps ≤ 1 - 28 / 5 * chartEps by linarith)]
  all_goals norm_num

end LoopCoupon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A] {U V : C}

/-- **The sketch without the loop.** -/
def baseSketch (f : (U ⊗ A) ⊗ V ⟶ A) : GraphSketch C where
  Ribbon := BaseRibbon
  Coupon := BaseCoupon
  path r y := loopPlace (r.place y)
  depth r := r.depth
  start r := r.levels.1
  finish r := r.levels.2
  colour
    | .left => U
    | .right => V
    | _ => A
  left c := loopPlace c.toExit.rect.1.1
  right c := loopPlace c.toExit.rect.1.2
  bot c := c.toExit.rect.2.1
  top c := c.toExit.rect.2.2
  below := BaseCoupon.below
  above := BaseCoupon.above
  morph
    | .pair => pairMorphism A
    | .stub => FrobeniusNetwork.fan A 0
    | .stubEdge => FrobeniusNetwork.pairing A
    | .field => (α_ U A V).inv ≫ f
  contDiff_path r := (r.contDiff_place.add contDiff_const).div_const _
  contDiff_depth r := r.depth_eq ▸ r.toExit.contDiff_depth
  start_lt_finish r := by
    have := chartEps_pos
    have := chartEps_le
    cases r <;> simp only [BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels] <;> linarith
  point_mem r y hy := by
    obtain ⟨h1, h2⟩ := r.place_bounds hy
    refine ⟨?_, by simp only [loopPlace]; linarith, by simp only [loopPlace]; linarith⟩
    cases r <;> first
      | exact sliceDepth_mem _ _
      | (simp only [BaseRibbon.depth]; norm_num)
  apart r r' y hy hy' _ hp := by
    replace hp := loopPlace_inj.1 hp
    rcases le_or_gt y (59 / 20) with h | h
    · exact r.apart r' hy hy' (by rwa [← r.place_eq h, ← r'.place_eq h])
    · have key : ∀ q : BaseRibbon, y ≤ q.levels.2 → q = .exit := fun q hq => by
        have := chartEps_pos
        cases q <;> first
          | rfl
          | (simp only [BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels] at hq
             exfalso
             linarith)
      rw [key r hy.2, key r' hy'.2]
  left_pos c := by
    simp only [loopPlace]
    linarith [c.rect_bounds.1]
  left_lt_right c := loopPlace_lt.2 c.toExit.rect_bounds.2.1
  right_lt_one c := by
    simp only [loopPlace]
    linarith [c.rect_bounds.2]
  bot_lt_top c := c.toExit.rect_bounds.2.2.2
  rect_disjoint c c' h := by
    simp only [loopPlace_lt]
    exact BaseCoupon.rect_disjoint h
  avoid r c y hy hc _ hp := c.avoid r hy hc (r.place_eq (hc.2.trans c.top_le) ▸
    ⟨loopPlace_le.1 hp.1, loopPlace_le.1 hp.2⟩)
  finish_below c r hr := by
    obtain ⟨h1, h2, h3, h4⟩ := c.finish_below r hr
    rw [r.depth_eq, r.place_eq c.bot_le]
    exact ⟨h1, h2, h3, loopPlace_lt.2 h4.1, loopPlace_lt.2 h4.2⟩
  start_above c r hr := by
    obtain ⟨h1, h2, h3, h4⟩ := c.start_above r hr
    rw [r.depth_eq, r.place_eq c.top_le]
    exact ⟨h1, h2, h3, loopPlace_lt.2 h4.1, loopPlace_lt.2 h4.2⟩
  below_sorted c := by
    simpa only [loopPlace_lt, BaseRibbon.place_eq _ c.bot_le] using c.below_sorted
  above_sorted c := by
    simpa only [loopPlace_lt, BaseRibbon.place_eq _ c.top_le] using c.above_sorted

/-- **The sketch with the loop.** -/
def loopSketch (f : (U ⊗ A) ⊗ V ⟶ A) : GraphSketch C where
  Ribbon := LoopRibbon
  Coupon := LoopCoupon
  path r y := loopPlace (r.place y)
  depth r := r.depth
  start r := r.levels.1
  finish r := r.levels.2
  colour
    | .base .left => U
    | .base .right => V
    | _ => A
  left c := loopPlace c.rect.1.1
  right c := loopPlace c.rect.1.2
  bot c := c.rect.2.1
  top c := c.rect.2.2
  below := LoopCoupon.below
  above := LoopCoupon.above
  morph
    | .base .pair => pairMorphism A
    | .base .stub => FrobeniusNetwork.fan A 0
    | .base .stubEdge => FrobeniusNetwork.pairing A
    | .base .field => (α_ U A V).inv ≫ f
    | .loopPair => FrobeniusNetwork.fan A 1
    | .fan => FrobeniusNetwork.fan A 3
    | .edgeExit => FrobeniusNetwork.pairing A
    | .edgeRight => FrobeniusNetwork.pairing A
    | .edgeLeft => FrobeniusNetwork.pairing A
  contDiff_path r := (r.contDiff_place.add contDiff_const).div_const _
  contDiff_depth r := r.contDiff_depth
  start_lt_finish r := by
    have := chartEps_pos
    have := chartEps_le
    rcases r with r | _ | _ | _ | _ | _ | _
    all_goals try cases r
    all_goals
      simp only [LoopRibbon.levels, BaseRibbon.levels, BaseRibbon.toExit, ExitRibbon.levels]
      linarith
  point_mem r y hy := by
    obtain ⟨h1, h2⟩ := r.place_bounds hy
    refine ⟨?_, by simp only [loopPlace]; linarith, by simp only [loopPlace]; linarith⟩
    rcases r with r | _ | _ | _ | _ | _ | _
    all_goals try cases r
    all_goals first
      | exact sliceDepth_mem _ _
      | (simp only [LoopRibbon.depth, BaseRibbon.toExit, ExitRibbon.depth]; norm_num)
  apart r r' y hy hy' hd hp := r.apart r' hy hy' hd (loopPlace_inj.1 hp)
  left_pos c := by
    simp only [loopPlace]
    linarith [c.rect_bounds.1]
  left_lt_right c := loopPlace_lt.2 c.rect_bounds.2.1
  right_lt_one c := by
    simp only [loopPlace]
    linarith [c.rect_bounds.2.2.1]
  bot_lt_top c := c.rect_bounds.2.2.2
  rect_disjoint c c' h := by
    simp only [loopPlace_lt]
    exact LoopCoupon.rect_disjoint h
  avoid r c y hy hc _ hp := c.avoid r hy hc ⟨loopPlace_le.1 hp.1, loopPlace_le.1 hp.2⟩
  finish_below c r hr := by
    obtain ⟨h1, h2, h3, h4⟩ := c.finish_below r hr
    exact ⟨h1, h2, h3, loopPlace_lt.2 h4.1, loopPlace_lt.2 h4.2⟩
  start_above c r hr := by
    obtain ⟨h1, h2, h3, h4⟩ := c.start_above r hr
    exact ⟨h1, h2, h3, loopPlace_lt.2 h4.1, loopPlace_lt.2 h4.2⟩
  below_sorted c := by simpa only [loopPlace_lt] using c.below_sorted
  above_sorted c := by simpa only [loopPlace_lt] using c.above_sorted

end DefectTQFT.FRS

end
