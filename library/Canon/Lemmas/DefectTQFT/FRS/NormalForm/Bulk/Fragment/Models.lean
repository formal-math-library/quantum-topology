/-
The two sketches of a fragment around the field of a bulk insertion.
-/
import Canon.DefectTQFT.FRS.Fragments
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Bulk.Fragment.Shapes
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Basic
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Network

/-!
# The sketches of a fragment

In the chart around the field of a bulk insertion a prepared network shows the field on the straight
line through it and the two standard vertical ribbons.  The fragment with a single exit shows
instead the straight line bent over the ribbon of `V` to the far right, the pair next to the field
with an edge and a one-legged vertex, and the vertex with three legs and two edges which multiply
the ribbon of the field with the bent line.

## Main definitions

* `DefectTQFT.FRS.bareSketch`: the field alone.
* `DefectTQFT.FRS.exitSketch`: the fragment with one exit.
-/

open CategoryTheory MonoidalCategory Set Real
open scoped ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The place in the cube of a first coordinate of the plane of the chart. -/
def framePlace (x : ℝ) : ℝ :=
  (x + 1) / 10

theorem framePlace_lt {x x' : ℝ} : framePlace x < framePlace x' ↔ x < x' := by
  simp only [framePlace]
  constructor <;> intro h <;> linarith

theorem framePlace_le {x x' : ℝ} : framePlace x ≤ framePlace x' ↔ x ≤ x' := by
  simp only [framePlace]
  constructor <;> intro h <;> linarith

theorem framePlace_inj {x x' : ℝ} : framePlace x = framePlace x' ↔ x = x' := by
  simp only [framePlace]
  constructor <;> intro h <;> linarith

/-- The depth in the cube of a point of the middle slice. -/
def sliceDepth (x y : ℝ) : ℝ :=
  1 / 2 - liftProfile y * liftWeight x

theorem sliceDepth_mem (x y : ℝ) : sliceDepth x y ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := liftProfile_mem y
  obtain ⟨h2, h3⟩ := abs_le.1 (abs_liftWeight_le x)
  exact ⟨by rw [sliceDepth]; nlinarith, by rw [sliceDepth]; nlinarith⟩

theorem sliceDepth_of_one_le (x : ℝ) {y : ℝ} (h : 1 ≤ y) : sliceDepth x y = 1 / 2 := by
  simp [sliceDepth, liftProfile_of_one_le h]

theorem sliceDepth_of_far {x : ℝ} (y : ℝ) (h1 : 2 / 5 ≤ |x - 1|) (h3 : 2 / 5 ≤ |x - 3|) :
    sliceDepth x y = 1 / 2 := by
  simp [sliceDepth, (weights_of_far h1 h3).2]

theorem contDiff_sliceDepth {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun y => sliceDepth (g y) y :=
  contDiff_const.sub (contDiff_liftProfile.mul (contDiff_liftWeight.comp hg))

/-- From the level `1` on the depth of a smooth curve of the slice has no derivative. -/
theorem deriv_sliceDepth_of_one_le {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {y : ℝ} (h : 1 ≤ y) :
    deriv (fun y => sliceDepth (g y) y) y = 0 :=
  ((uniqueDiffOn_Ici 1 y h).eq_deriv (Ici 1)
    (((contDiff_sliceDepth hg).differentiable (by simp) y).hasDerivAt.hasDerivWithinAt)
    ((hasDerivWithinAt_const y (Ici 1) (1 / 2 : ℝ)).congr
      (fun z hz => sliceDepth_of_one_le _ hz) (sliceDepth_of_one_le _ h)))

/-- The first coordinate over which a standard vertical ribbon passes a level. -/
def warpedPath (above : Bool) (y : ℝ) : ℝ :=
  columnSlot above * (y - warpGain y)

theorem contDiff_warpedPath (above : Bool) : ContDiff ℝ ∞ (warpedPath above) :=
  contDiff_const.mul (contDiff_id.sub contDiff_warpGain)

theorem warpedPath_one (above : Bool) : warpedPath above 1 = columnSlot above := by
  rw [warpedPath, warpGain_eq_zero (Or.inr (by linarith [chartEps_pos]))]
  ring

theorem warpedPath_of_band (above : Bool) {y : ℝ} (h₁ : 1 - 7 * chartEps ≤ y)
    (h₂ : y ≤ 1 - 5 / 2 * chartEps) : warpedPath above y = columnSlot above := by
  rw [warpedPath, warpGain_eq_sub h₁ h₂]
  ring

theorem warpedPath_mem (above : Bool) {y : ℝ} (h : y ∈ Icc (1 - 8 * chartEps) 1) :
    warpedPath above y ∈ Icc (columnSlot above - 24 * chartEps) (columnSlot above) := by
  obtain ⟨g1, g2⟩ := warpGain_mem h.2
  have := chartEps_pos
  cases above <;> simp only [warpedPath, columnSlot, Bool.false_eq_true, if_false, if_true] <;>
    constructor <;> linarith [h.1]

/-- The ribbon which comes from below the field, bent to the far right. -/
def intoPath (y : ℝ) : ℝ :=
  2 + 26 / 5 * smoothStep (1 - 29 / 5 * chartEps) (1 - 53 / 10 * chartEps) y

theorem contDiff_intoPath : ContDiff ℝ ∞ intoPath :=
  contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))

theorem intoPath_mem (y : ℝ) : intoPath y ∈ Icc (2 : ℝ) (36 / 5) :=
  ⟨le_add_of_nonneg_right (mul_nonneg (by norm_num) (smoothTransition.nonneg _)), by
    have h : smoothStep (1 - 29 / 5 * chartEps) (1 - 53 / 10 * chartEps) y ≤ 1 :=
      smoothTransition.le_one _
    rw [intoPath]
    linarith⟩

theorem intoPath_of_le {y : ℝ} (h : y ≤ 1 - 29 / 5 * chartEps) : intoPath y = 2 := by
  rw [intoPath, smoothStep_of_le (by linarith [chartEps_pos]) h]
  ring

theorem intoPath_of_ge {y : ℝ} (h : 1 - 53 / 10 * chartEps ≤ y) : intoPath y = 36 / 5 := by
  rw [intoPath, smoothStep_of_ge (by linarith [chartEps_pos]) h]
  ring

/-- The ribbon which leaves the field, straight up to the level `59 / 20` and then moved to the
left. -/
def exitPath (y : ℝ) : ℝ :=
  2 - smoothStep (59 / 20) 3 y

theorem contDiff_exitPath : ContDiff ℝ ∞ exitPath :=
  contDiff_const.sub (contDiff_smoothStep _ _)

theorem exitPath_mem (y : ℝ) : exitPath y ∈ Icc (1 : ℝ) 2 :=
  ⟨(le_sub_comm.1 ((smoothTransition.le_one _).trans_eq (by norm_num))),
    sub_le_self _ (smoothTransition.nonneg _)⟩

theorem exitPath_of_le {y : ℝ} (h : y ≤ 59 / 20) : exitPath y = 2 := by
  rw [exitPath, smoothStep_of_le (by norm_num) h, sub_zero]

theorem exitPath_of_ge {y : ℝ} (h : 3 ≤ y) : exitPath y = 1 := by
  rw [exitPath, smoothStep_of_ge (by norm_num) h]
  ring

/-- The third leg of the vertex, bent to the ray through `(2, 0)` of slope `2`. -/
def fanPath (y : ℝ) : ℝ :=
  11 / 4 + (2 + y / 2 - 11 / 4) * smoothStep (18 / 5) (39 / 10) y

theorem contDiff_fanPath : ContDiff ℝ ∞ fanPath :=
  contDiff_const.add (((contDiff_const.add (contDiff_id.div_const _)).sub contDiff_const).mul
    (contDiff_smoothStep _ _))

theorem fanPath_of_le {y : ℝ} (h : y ≤ 18 / 5) : fanPath y = 11 / 4 := by
  rw [fanPath, smoothStep_of_le (by norm_num) h]
  ring

theorem fanPath_of_ge {y : ℝ} (h : 39 / 10 ≤ y) : fanPath y = 2 + y / 2 := by
  rw [fanPath, smoothStep_of_ge (by norm_num) h]
  ring

theorem fanPath_mem {y : ℝ} (h : y ∈ Icc (3 : ℝ) (49 / 10)) :
    fanPath y ∈ Icc (11 / 4 : ℝ) (89 / 20) := by
  rcases le_or_gt y (18 / 5) with h' | h'
  · rw [fanPath_of_le h']
    norm_num
  · have h0 : 0 ≤ smoothStep (18 / 5) (39 / 10) y := smoothTransition.nonneg _
    have h1 : smoothStep (18 / 5) (39 / 10) y ≤ 1 := smoothTransition.le_one _
    rw [fanPath]
    constructor <;> nlinarith [h.2, mul_nonneg h0 (show (0 : ℝ) ≤ 2 + y / 2 - 11 / 4 by linarith),
      mul_le_of_le_one_right (show (0 : ℝ) ≤ 2 + y / 2 - 11 / 4 by linarith) h1]

/-- The ribbons of the field alone. -/
inductive BareRibbon
  | left
  | into
  | right
  | exit
  deriving DecidableEq

instance : Fintype BareRibbon :=
  ⟨{.left, .into, .right, .exit}, fun r => by cases r <;> simp⟩

/-- The ribbons of the fragment with one exit. -/
inductive ExitRibbon
  | left
  | into
  | right
  | pairField
  | pairEdge
  | stub
  | exit
  | fanLeft
  | out
  | fanRight
  deriving DecidableEq

instance : Fintype ExitRibbon :=
  ⟨{.left, .into, .right, .pairField, .pairEdge, .stub, .exit, .fanLeft, .out, .fanRight},
    fun r => by cases r <;> simp⟩

/-- The rectangles of the fragment with one exit. -/
inductive ExitCoupon
  | pair
  | stub
  | stubEdge
  | field
  | fan
  | leftEdge
  | rightEdge
  deriving DecidableEq

instance : Fintype ExitCoupon :=
  ⟨{.pair, .stub, .stubEdge, .field, .fan, .leftEdge, .rightEdge}, fun r => by cases r <;> simp⟩

namespace ExitRibbon

/-- The first coordinate in the plane of the chart. -/
def place : ExitRibbon → ℝ → ℝ
  | left => warpedPath true
  | into => intoPath
  | right => warpedPath false
  | pairField => fun _ => 2
  | pairEdge => fun _ => 11 / 5
  | stub => fun _ => 12 / 5
  | exit => exitPath
  | fanLeft => fun _ => 5 / 4
  | out => fun _ => 2
  | fanRight => fanPath

/-- The levels at which the ribbon starts and ends. -/
def levels : ExitRibbon → ℝ × ℝ
  | left => (1 - 8 * chartEps, 1)
  | into => (1 - 8 * chartEps, 49 / 10)
  | right => (1 - 8 * chartEps, 1)
  | pairField => (1 - 24 / 5 * chartEps, 1)
  | pairEdge => (1 - 24 / 5 * chartEps, 1 - 19 / 5 * chartEps)
  | stub => (1 - 21 / 5 * chartEps, 1 - 19 / 5 * chartEps)
  | exit => (2, 33 / 10)
  | fanLeft => (63 / 20, 33 / 10)
  | out => (63 / 20, 6)
  | fanRight => (63 / 20, 49 / 10)

/-- The depth: the two vertical ribbons run in the middle plane, the others in the slice. -/
def depth : ExitRibbon → ℝ → ℝ
  | left => fun _ => 1 / 2
  | right => fun _ => 1 / 2
  | r => fun y => sliceDepth (r.place y) y

theorem contDiff_place (r : ExitRibbon) : ContDiff ℝ ∞ r.place := by
  cases r
  exacts [contDiff_warpedPath _, contDiff_intoPath, contDiff_warpedPath _, contDiff_const,
    contDiff_const, contDiff_const, contDiff_exitPath, contDiff_const, contDiff_const,
    contDiff_fanPath]

theorem contDiff_depth (r : ExitRibbon) : ContDiff ℝ ∞ r.depth := by
  cases r
  exacts [contDiff_const, contDiff_sliceDepth contDiff_intoPath, contDiff_const,
    contDiff_sliceDepth contDiff_const, contDiff_sliceDepth contDiff_const,
    contDiff_sliceDepth contDiff_const, contDiff_sliceDepth contDiff_exitPath,
    contDiff_sliceDepth contDiff_const, contDiff_sliceDepth contDiff_const,
    contDiff_sliceDepth contDiff_fanPath]

/-- Bounds for the places on the levels of a ribbon. -/
theorem place_bounds (r : ExitRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2) :
    r.place y ∈ Ioo (-1 : ℝ) 9 := by
  have := chartEps_pos
  have := chartEps_le
  cases r <;> simp only [levels] at hy <;> simp only [place, mem_Ioo]
  · have h := warpedPath_mem true hy
    simp only [columnSlot, if_true, mem_Icc] at h
    constructor <;> linarith [h.1, h.2]
  · have h := intoPath_mem y
    constructor <;> linarith [h.1, h.2]
  · have h := warpedPath_mem false hy
    simp only [columnSlot, Bool.false_eq_true, if_false, mem_Icc] at h
    constructor <;> linarith [h.1, h.2]
  · norm_num
  · norm_num
  · norm_num
  · have h := exitPath_mem y
    constructor <;> linarith [h.1, h.2]
  · norm_num
  · norm_num
  · have h := fanPath_mem (y := y) ⟨by linarith [hy.1], hy.2⟩
    constructor <;> linarith [h.1, h.2]

end ExitRibbon

namespace ExitCoupon

/-- The sides and bases of a rectangle in the plane of the chart. -/
def rect : ExitCoupon → (ℝ × ℝ) × (ℝ × ℝ)
  | pair => ((17 / 10, 5 / 2), (1 - 5 * chartEps, 1 - 24 / 5 * chartEps))
  | stub => ((23 / 10, 5 / 2), (1 - 22 / 5 * chartEps, 1 - 21 / 5 * chartEps))
  | stubEdge => ((21 / 10, 5 / 2), (1 - 19 / 5 * chartEps, 1 - 18 / 5 * chartEps))
  | field => ((0, 4), (1, 2))
  | fan => ((23 / 20, 3), (3, 63 / 20))
  | leftEdge => ((3 / 4, 3 / 2), (33 / 10, 69 / 20))
  | rightEdge => ((21 / 5, 15 / 2), (49 / 10, 51 / 10))

open ExitRibbon in
/-- The ribbons which enter a rectangle. -/
def below : ExitCoupon → List ExitRibbon
  | pair => []
  | .stub => []
  | stubEdge => [pairEdge, ExitRibbon.stub]
  | field => [left, pairField, right]
  | fan => []
  | leftEdge => [exit, fanLeft]
  | rightEdge => [fanRight, into]

open ExitRibbon in
/-- The ribbons which leave a rectangle. -/
def above : ExitCoupon → List ExitRibbon
  | pair => [pairField, pairEdge]
  | .stub => [ExitRibbon.stub]
  | stubEdge => []
  | field => [exit]
  | fan => [fanLeft, out, fanRight]
  | leftEdge => []
  | rightEdge => []

theorem finish_below (c : ExitCoupon) (r : ExitRibbon) (hr : r ∈ c.below) :
    r.levels.2 = c.rect.2.1 ∧ r.depth c.rect.2.1 = 1 / 2 ∧ deriv r.depth c.rect.2.1 = 0 ∧
      r.place c.rect.2.1 ∈ Ioo c.rect.1.1 c.rect.1.2 := by
  have := chartEps_pos
  have := chartEps_le
  cases c <;> simp only [below, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl <;> refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp only [ExitRibbon.depth, ExitRibbon.place, rect, mem_Ioo]
    · exact sliceDepth_of_far _ (by norm_num) (by norm_num)
    · simp only [sliceDepth_of_far (x := 11 / 5) _ (by norm_num) (by norm_num), deriv_const]
    · norm_num
    · exact sliceDepth_of_far _ (by norm_num) (by norm_num)
    · simp only [sliceDepth_of_far (x := 12 / 5) _ (by norm_num) (by norm_num), deriv_const]
    · norm_num
  · rcases hr with rfl | rfl | rfl <;> refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp only [ExitRibbon.depth, ExitRibbon.place, rect, mem_Ioo, deriv_const, warpedPath_one,
        columnSlot, Bool.false_eq_true, if_false, if_true] <;>
      first
        | exact sliceDepth_of_one_le _ le_rfl
        | exact deriv_sliceDepth_of_one_le contDiff_const le_rfl
        | norm_num
  · rcases hr with rfl | rfl <;> refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp only [ExitRibbon.depth, ExitRibbon.place, rect, mem_Ioo,
        exitPath_of_ge (show (3 : ℝ) ≤ 33 / 10 by norm_num)] <;>
      first
        | exact sliceDepth_of_one_le _ (by norm_num)
        | exact deriv_sliceDepth_of_one_le contDiff_exitPath (by norm_num)
        | exact deriv_sliceDepth_of_one_le contDiff_const (by norm_num)
        | norm_num
  · rcases hr with rfl | rfl <;> refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp only [ExitRibbon.depth, ExitRibbon.place, rect, mem_Ioo,
        fanPath_of_ge (show (39 / 10 : ℝ) ≤ 49 / 10 by norm_num),
        intoPath_of_ge (show 1 - 53 / 10 * chartEps ≤ 49 / 10 by linarith)] <;>
      first
        | exact sliceDepth_of_one_le _ (by norm_num)
        | exact deriv_sliceDepth_of_one_le contDiff_fanPath (by norm_num)
        | exact deriv_sliceDepth_of_one_le contDiff_intoPath (by norm_num)
        | norm_num

theorem start_above (c : ExitCoupon) (r : ExitRibbon) (hr : r ∈ c.above) :
    r.levels.1 = c.rect.2.2 ∧ r.depth c.rect.2.2 = 1 / 2 ∧ deriv r.depth c.rect.2.2 = 0 ∧
      r.place c.rect.2.2 ∈ Ioo c.rect.1.1 c.rect.1.2 := by
  have := chartEps_pos
  have := chartEps_le
  cases c <;> simp only [above, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl <;> refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp only [ExitRibbon.depth, ExitRibbon.place, rect, mem_Ioo]
    · exact sliceDepth_of_far _ (by norm_num) (by norm_num)
    · simp only [sliceDepth_of_far (x := 2) _ (by norm_num) (by norm_num), deriv_const]
    · norm_num
    · exact sliceDepth_of_far _ (by norm_num) (by norm_num)
    · simp only [sliceDepth_of_far (x := 11 / 5) _ (by norm_num) (by norm_num), deriv_const]
    · norm_num
  · subst hr
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only [ExitRibbon.depth, ExitRibbon.place, rect, mem_Ioo]
    · exact sliceDepth_of_far _ (by norm_num) (by norm_num)
    · simp only [sliceDepth_of_far (x := 12 / 5) _ (by norm_num) (by norm_num), deriv_const]
    · norm_num
  · subst hr
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only [ExitRibbon.depth, ExitRibbon.place, rect, mem_Ioo,
        exitPath_of_le (show (2 : ℝ) ≤ 59 / 20 by norm_num)] <;>
      first
        | exact sliceDepth_of_one_le _ (by norm_num)
        | exact deriv_sliceDepth_of_one_le contDiff_exitPath (by norm_num)
        | norm_num
  · rcases hr with rfl | rfl | rfl <;> refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp only [ExitRibbon.depth, ExitRibbon.place, rect, mem_Ioo,
        fanPath_of_le (show (63 / 20 : ℝ) ≤ 18 / 5 by norm_num)] <;>
      first
        | exact sliceDepth_of_one_le _ (by norm_num)
        | exact deriv_sliceDepth_of_one_le contDiff_fanPath (by norm_num)
        | exact deriv_sliceDepth_of_one_le contDiff_const (by norm_num)
        | norm_num

theorem rect_bounds (c : ExitCoupon) :
    -1 < c.rect.1.1 ∧ c.rect.1.1 < c.rect.1.2 ∧ c.rect.1.2 < 9 ∧ c.rect.2.1 < c.rect.2.2 := by
  have := chartEps_pos
  cases c <;> simp only [rect] <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem rect_disjoint {c c' : ExitCoupon} (h : c ≠ c') :
    c.rect.1.2 < c'.rect.1.1 ∨ c'.rect.1.2 < c.rect.1.1 ∨ c.rect.2.2 < c'.rect.2.1 ∨
      c'.rect.2.2 < c.rect.2.1 := by
  have := chartEps_pos
  have := chartEps_le
  cases c <;> cases c' <;> first
    | exact absurd rfl h
    | (simp only [rect]; first
        | exact Or.inr (Or.inr (Or.inl (by linarith)))
        | exact Or.inr (Or.inr (Or.inr (by linarith))))

/-- Apart from its legs no ribbon meets a rectangle in the middle plane. -/
theorem avoid (r : ExitRibbon) (c : ExitCoupon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2)
    (hc : y ∈ Icc c.rect.2.1 c.rect.2.2) (hp : r.place y ∈ Icc c.rect.1.1 c.rect.1.2) :
    (r ∈ c.below ∧ y = r.levels.2) ∨ (r ∈ c.above ∧ y = r.levels.1) := by
  have := chartEps_pos
  have := chartEps_le
  have hU := fun h => warpedPath_mem true (y := y) h
  have hV := fun h => warpedPath_mem false (y := y) h
  simp only [columnSlot, Bool.false_eq_true, if_false, if_true] at hU hV
  have hI := intoPath_mem y
  have hE := exitPath_mem y
  cases r <;> cases c <;>
    simp only [ExitRibbon.levels, ExitRibbon.place, rect, mem_Icc] at hy hc hp <;>
    first
      | (exfalso; linarith [hy.1, hy.2, hc.1, hc.2])
      | exact Or.inl ⟨by simp [below], le_antisymm hy.2 hc.1⟩
      | exact Or.inr ⟨by simp [above], le_antisymm hc.2 hy.1⟩
      | (exfalso; rw [intoPath_of_ge (by linarith)] at hp; linarith [hp.1, hp.2])
      | (exfalso; rw [exitPath_of_ge (by linarith)] at hp; linarith [hp.1, hp.2])
      | (exfalso; have h := fanPath_mem (y := y) ⟨by linarith, by linarith⟩;
          linarith [hp.1, hp.2, h.1, h.2])
      | (exfalso; have h := hU ⟨by linarith, by linarith⟩; linarith [hp.1, hp.2, h.1, h.2])
      | (exfalso; have h := hV ⟨by linarith, by linarith⟩; linarith [hp.1, hp.2, h.1, h.2])

end ExitCoupon

namespace ExitRibbon

/-- An interval which holds the places of a ribbon. -/
def range : ExitRibbon → ℝ × ℝ
  | left => (9 / 10, 1)
  | into => (2, 36 / 5)
  | right => (29 / 10, 3)
  | pairField => (2, 2)
  | pairEdge => (11 / 5, 11 / 5)
  | stub => (12 / 5, 12 / 5)
  | exit => (1, 2)
  | fanLeft => (5 / 4, 5 / 4)
  | out => (2, 2)
  | fanRight => (11 / 4, 89 / 20)

theorem place_mem_range (r : ExitRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2) :
    r.place y ∈ Icc r.range.1 r.range.2 := by
  have := chartEps_le
  cases r <;> simp only [levels] at hy <;> simp only [place, range]
  · exact Icc_subset_Icc (by simp [columnSlot]; linarith) (by simp [columnSlot])
      (warpedPath_mem true hy)
  · exact intoPath_mem y
  · exact Icc_subset_Icc (by simp [columnSlot]; linarith) (by simp [columnSlot])
      (warpedPath_mem false hy)
  · simp
  · simp
  · simp
  · exact exitPath_mem y
  · simp
  · simp
  · exact fanPath_mem ⟨by linarith [hy.1], hy.2⟩

/-- Where the bent ribbon passes over that of `V` it is above it. -/
theorem sliceDepth_cross {y : ℝ} (h : y ∈ Icc (1 - 8 * chartEps) 1)
    (he : intoPath y = warpedPath false y) : sliceDepth (intoPath y) y ≠ 1 / 2 := by
  intro hd
  have := chartEps_pos
  have := chartEps_le
  obtain ⟨h1, h2⟩ := warpedPath_mem false h
  simp only [columnSlot, Bool.false_eq_true, if_false] at h1 h2
  rcases h.2.lt_or_eq with hlt | rfl
  · have hl : 0 < liftProfile y := liftProfile_pos (by linarith [h.1]) hlt
    have hw : liftWeight (intoPath y) = -1 := by
      rw [he]
      exact (columnWeights_of_near false (x := warpedPath false y) (abs_le.2
        ⟨by simp only [columnSlot, Bool.false_eq_true, if_false]; linarith,
         by simp only [columnSlot, Bool.false_eq_true, if_false]; linarith⟩)).2.trans
          (by simp [columnSide])
    rw [sliceDepth, hw] at hd
    linarith
  · rw [intoPath_of_ge (by linarith), warpedPath_one, columnSlot] at he
    norm_num at he

/-- Two ribbons never meet. -/
theorem apart (r r' : ExitRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2)
    (hy' : y ∈ Icc r'.levels.1 r'.levels.2) (hd : r.depth y = r'.depth y)
    (hp : r.place y = r'.place y) : r = r' := by
  obtain ⟨a, b⟩ := r.place_mem_range hy
  obtain ⟨a', b'⟩ := r'.place_mem_range hy'
  have := chartEps_pos
  have := chartEps_le
  cases r <;> cases r' <;> simp only [range] at a b a' b' <;> first
    | rfl
    | (exfalso; linarith)
    | (exfalso; exact sliceDepth_cross hy' hp hd)
    | (exfalso; exact sliceDepth_cross hy hp.symm hd.symm)
    | (exfalso; simp only [levels, mem_Icc] at hy hy'; simp only [place] at hp a b a' b'
       first
        | (linarith [hy.1, hy.2, hy'.1, hy'.2])
        | (rw [intoPath_of_ge (by linarith)] at hp; linarith)
        | (rw [exitPath_of_ge (by linarith)] at hp; linarith))

end ExitRibbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A] {U V : C}

/-- **The sketch of the fragment with one exit.** -/
def exitSketch (f : (U ⊗ A) ⊗ V ⟶ A) : GraphSketch C where
  Ribbon := ExitRibbon
  Coupon := ExitCoupon
  path r y := framePlace (r.place y)
  depth r := r.depth
  start r := r.levels.1
  finish r := r.levels.2
  colour
    | .left => U
    | .right => V
    | _ => A
  left c := framePlace c.rect.1.1
  right c := framePlace c.rect.1.2
  bot c := c.rect.2.1
  top c := c.rect.2.2
  below := ExitCoupon.below
  above := ExitCoupon.above
  morph
    | .pair => pairMorphism A
    | .stub => FrobeniusNetwork.fan A 0
    | .stubEdge => FrobeniusNetwork.pairing A
    | .field => (α_ U A V).inv ≫ f
    | .fan => FrobeniusNetwork.fan A 2
    | .leftEdge => FrobeniusNetwork.pairing A
    | .rightEdge => FrobeniusNetwork.pairing A
  contDiff_path r := (r.contDiff_place.add contDiff_const).div_const _
  contDiff_depth r := r.contDiff_depth
  start_lt_finish r := by
    have := chartEps_pos
    have := chartEps_le
    cases r <;> simp only [ExitRibbon.levels] <;> linarith
  point_mem r y hy := by
    obtain ⟨h1, h2⟩ := r.place_bounds hy
    refine ⟨?_, by simp only [framePlace]; linarith, by simp only [framePlace]; linarith⟩
    cases r <;> first
      | exact sliceDepth_mem _ _
      | (simp only [ExitRibbon.depth]; norm_num)
  apart r r' y hy hy' hd hp := r.apart r' hy hy' hd (framePlace_inj.1 hp)
  left_pos c := by
    simp only [framePlace]
    linarith [c.rect_bounds.1]
  left_lt_right c := framePlace_lt.2 c.rect_bounds.2.1
  right_lt_one c := by
    simp only [framePlace]
    linarith [c.rect_bounds.2.2.1]
  bot_lt_top c := c.rect_bounds.2.2.2
  rect_disjoint c c' h := by
    simp only [framePlace_lt]
    exact ExitCoupon.rect_disjoint h
  avoid r c y hy hc _ hp :=
    c.avoid r hy hc ⟨framePlace_le.1 hp.1, framePlace_le.1 hp.2⟩
  finish_below c r hr := by
    obtain ⟨h1, h2, h3, h4⟩ := c.finish_below r hr
    exact ⟨h1, h2, h3, framePlace_lt.2 h4.1, framePlace_lt.2 h4.2⟩
  start_above c r hr := by
    obtain ⟨h1, h2, h3, h4⟩ := c.start_above r hr
    exact ⟨h1, h2, h3, framePlace_lt.2 h4.1, framePlace_lt.2 h4.2⟩
  below_sorted c := by
    have := chartEps_le
    cases c <;> simp only [ExitCoupon.below, ExitCoupon.rect, ExitRibbon.place, framePlace_lt,
      warpedPath_one, columnSlot, exitPath_of_ge (show (3 : ℝ) ≤ 33 / 10 by norm_num),
      fanPath_of_ge (show (39 / 10 : ℝ) ≤ 49 / 10 by norm_num),
      intoPath_of_ge (show 1 - 53 / 10 * chartEps ≤ 49 / 10 by linarith [chartEps_pos]),
      List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, Bool.false_eq_true, if_false, if_true] <;> norm_num
  above_sorted c := by
    cases c <;> simp only [ExitCoupon.above, ExitCoupon.rect, ExitRibbon.place, framePlace_lt,
      fanPath_of_le (show (63 / 20 : ℝ) ≤ 18 / 5 by norm_num),
      List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp] <;> norm_num

namespace BareRibbon

/-- The first coordinate in the plane of the chart. -/
def place : BareRibbon → ℝ → ℝ
  | left => warpedPath true
  | into => fun _ => 2
  | right => warpedPath false
  | exit => fun _ => 2

/-- The levels at which the ribbon starts and ends. -/
def levels : BareRibbon → ℝ × ℝ
  | exit => (2, 6)
  | _ => (1 - 8 * chartEps, 1)

theorem contDiff_place (r : BareRibbon) : ContDiff ℝ ∞ r.place := by
  cases r
  exacts [contDiff_warpedPath _, contDiff_const, contDiff_warpedPath _, contDiff_const]

theorem place_bounds (r : BareRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2) :
    r.place y ∈ Ioo (-1 : ℝ) 9 := by
  have := chartEps_le
  cases r <;> simp only [levels] at hy <;> simp only [place, mem_Ioo]
  · have h := warpedPath_mem true hy
    simp only [columnSlot, if_true, mem_Icc] at h
    constructor <;> linarith [h.1, h.2]
  · norm_num
  · have h := warpedPath_mem false hy
    simp only [columnSlot, Bool.false_eq_true, if_false, mem_Icc] at h
    constructor <;> linarith [h.1, h.2]
  · norm_num

end BareRibbon

/-- **The sketch of the field alone.** -/
def bareSketch (f : (U ⊗ A) ⊗ V ⟶ A) : GraphSketch C where
  Ribbon := BareRibbon
  Coupon := Unit
  path r y := framePlace (r.place y)
  depth _ _ := 1 / 2
  start r := r.levels.1
  finish r := r.levels.2
  colour
    | .left => U
    | .right => V
    | _ => A
  left _ := framePlace 0
  right _ := framePlace 4
  bot _ := 1
  top _ := 2
  below _ := [.left, .into, .right]
  above _ := [.exit]
  morph _ := (α_ U A V).inv ≫ f
  contDiff_path r := (r.contDiff_place.add contDiff_const).div_const _
  contDiff_depth _ := contDiff_const
  start_lt_finish r := by
    have := chartEps_pos
    have := chartEps_le
    cases r <;> simp only [BareRibbon.levels] <;> linarith
  point_mem r y hy := by
    obtain ⟨h1, h2⟩ := r.place_bounds hy
    exact ⟨by norm_num, by simp only [framePlace]; linarith, by simp only [framePlace]; linarith⟩
  apart r r' y hy hy' _ hp := by
    replace hp := framePlace_inj.1 hp
    have := chartEps_pos
    have := chartEps_le
    have hU := fun h => warpedPath_mem true (y := y) h
    have hV := fun h => warpedPath_mem false (y := y) h
    simp only [columnSlot, Bool.false_eq_true, if_false, if_true] at hU hV
    cases r <;> cases r' <;> simp only [BareRibbon.levels, mem_Icc] at hy hy' <;>
      simp only [BareRibbon.place] at hp <;> first
      | rfl
      | (exfalso; linarith [hy.1, hy.2, hy'.1, hy'.2])
      | (exfalso; have h := hU ⟨by linarith, by linarith⟩
         have h' := hV ⟨by linarith, by linarith⟩
         linarith [h.1, h.2, h'.1, h'.2])
  left_pos _ := by norm_num [framePlace]
  left_lt_right _ := framePlace_lt.2 (by norm_num)
  right_lt_one _ := by norm_num [framePlace]
  bot_lt_top _ := one_lt_two
  rect_disjoint c c' h := absurd (Subsingleton.elim c c') h
  avoid r _ y hy hc _ _ := by
    cases r <;> simp only [BareRibbon.levels, mem_Icc] at hy hc ⊢
    all_goals first
      | exact Or.inl ⟨by simp, le_antisymm hy.2 hc.1⟩
      | exact Or.inr ⟨by simp, le_antisymm hc.2 hy.1⟩
  finish_below _ r hr := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> refine ⟨rfl, rfl, deriv_const _ _, ?_⟩ <;>
      simp only [BareRibbon.place, warpedPath_one, columnSlot, mem_Ioo, framePlace_lt] <;> norm_num
  start_above _ r hr := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    refine ⟨rfl, rfl, deriv_const _ _, ?_⟩
    simp only [BareRibbon.place, mem_Ioo, framePlace_lt]
    norm_num
  below_sorted _ := by
    simp only [BareRibbon.place, framePlace_lt, warpedPath_one, columnSlot, List.pairwise_cons,
      List.Pairwise.nil, List.mem_cons, List.not_mem_nil, forall_eq_or_imp, Bool.false_eq_true,
      if_false, if_true]
    norm_num
  above_sorted _ := List.pairwise_singleton _ _

end DefectTQFT.FRS

end
