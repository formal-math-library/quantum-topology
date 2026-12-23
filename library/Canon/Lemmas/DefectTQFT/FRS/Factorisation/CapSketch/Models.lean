/-
The sketch of the loop at a pole of a cut with its field.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Models

/-!
# The sketch of a cap

At a pole of a cut the lines of `U` and `V` rise left of a pair.  The left leg of the pair crosses
the line of `V` in front of it and enters the field between them.  Above, a vertex has the exit in
the middle, and two edges, one below the other, join its outer legs to the ribbon of the field and
to the right leg of the pair.

All places are given in the first coordinate `x ∈ (-3, 3)` of the window of the cap; the place in
the cube is `(x + 3) / 6`.

## Main definitions

* `DefectTQFT.FRS.capSketch`: the sketch.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The place in the cube of a first coordinate of the window of a cap. -/
def capPlace (x : ℝ) : ℝ :=
  (x + 3) / 6

theorem capPlace_lt {x x' : ℝ} : capPlace x < capPlace x' ↔ x < x' := by
  simp only [capPlace]
  constructor <;> intro h <;> linarith

theorem capPlace_le {x x' : ℝ} : capPlace x ≤ capPlace x' ↔ x ≤ x' := by
  simp only [capPlace]
  constructor <;> intro h <;> linarith

theorem capPlace_inj {x x' : ℝ} : capPlace x = capPlace x' ↔ x = x' := by
  simp only [capPlace]
  constructor <;> intro h <;> linarith

/-- The ribbons of the sketch of a cap. -/
inductive CapRibbon
  | left
  | right
  | pairLeft
  | pairRight
  | out
  | fanLeft
  | exit
  | fanRight
  deriving DecidableEq

instance : Fintype CapRibbon :=
  ⟨{.left, .right, .pairLeft, .pairRight, .out, .fanLeft, .exit, .fanRight},
    fun r => by cases r <;> simp⟩

/-- The rectangles of the sketch of a cap. -/
inductive CapCoupon
  | pair
  | field
  | fan
  | edgeLeft
  | edgeRight
  deriving DecidableEq

instance : Fintype CapCoupon :=
  ⟨{.pair, .field, .fan, .edgeLeft, .edgeRight}, fun r => by cases r <;> simp⟩

namespace CapRibbon

/-- The first coordinates below and above the height at which the legs of the pair move. -/
def ends : CapRibbon → ℝ × ℝ
  | left => (-2, -2)
  | right => (-7 / 4, -1)
  | pairLeft => (-1 / 2, -3 / 2)
  | pairRight => (1 / 2, 3 / 2)
  | out => (-3 / 2, -3 / 2)
  | fanLeft => (-1, -1)
  | exit => (0, 0)
  | fanRight => (1, 1)

/-- The first coordinate in the window. -/
def place (r : CapRibbon) (y : ℝ) : ℝ :=
  r.ends.1 + (r.ends.2 - r.ends.1) * smoothStep 2 (5 / 2) y

/-- The depth: the left leg of the pair comes towards the viewer while it moves. -/
def depth : CapRibbon → ℝ → ℝ
  | pairLeft => fun y => 1 / 2 + moveLift 2 (5 / 2) y
  | _ => fun _ => 1 / 2

/-- The heights at which the ribbon starts and ends. -/
def levels : CapRibbon → ℝ × ℝ
  | left => (0, 3)
  | right => (0, 3)
  | pairLeft => (3 / 2, 3)
  | pairRight => (3 / 2, 29 / 5)
  | out => (4, 27 / 5)
  | fanLeft => (21 / 4, 27 / 5)
  | exit => (21 / 4, 8)
  | fanRight => (21 / 4, 29 / 5)

theorem contDiff_place (r : CapRibbon) : ContDiff ℝ ∞ r.place :=
  contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))

theorem contDiff_depth (r : CapRibbon) : ContDiff ℝ ∞ r.depth := by
  cases r
  case pairLeft => exact contDiff_const.add (contDiff_moveLift _ _)
  all_goals exact contDiff_const

theorem place_of_le (r : CapRibbon) {y : ℝ} (h : y ≤ 2) : r.place y = r.ends.1 := by
  simp [place, smoothStep_of_le (show (2 : ℝ) < 5 / 2 by norm_num) h]

theorem place_of_ge (r : CapRibbon) {y : ℝ} (h : 5 / 2 ≤ y) : r.place y = r.ends.2 := by
  simp [place, smoothStep_of_ge (show (2 : ℝ) < 5 / 2 by norm_num) h]

theorem place_bounds (r : CapRibbon) (y : ℝ) : r.place y ∈ Icc (-2 : ℝ) (3 / 2) := by
  have h0 := smoothStep_nonneg 2 (5 / 2) y
  have h1 := smoothStep_le_one 2 (5 / 2) y
  cases r <;> simp only [place, ends, mem_Icc] <;> constructor <;> linarith

/-- Off the move every depth is that of the centres. -/
theorem eventually_still (r : CapRibbon) {y : ℝ} (h : y < 2 ∨ 5 / 2 < y) :
    ∀ᶠ z in 𝓝 y, r.place z = r.place y ∧ r.depth z = 1 / 2 := by
  have hs : ∀ᶠ z in 𝓝 y, smoothStep 2 (5 / 2) z = smoothStep 2 (5 / 2) y := by
    rcases h with h | h
    · exact mem_of_superset (Iio_mem_nhds h) fun z hz =>
        (smoothStep_of_le (by norm_num) (le_of_lt hz)).trans
          (smoothStep_of_le (by norm_num) h.le).symm
    · exact mem_of_superset (Ioi_mem_nhds h) fun z hz =>
        (smoothStep_of_ge (by norm_num) (le_of_lt hz)).trans
          (smoothStep_of_ge (by norm_num) h.le).symm
  filter_upwards [hs, moveLift_eventually (show (2 : ℝ) < 5 / 2 by norm_num) h] with z hz hl
  exact ⟨by rw [place, place, hz], by cases r <;> simp [depth, hl]⟩

/-- Where the line of `V` meets the left leg of the pair, the leg is in front. -/
theorem pairLeft_over_right {y : ℝ} (h : pairLeft.place y = right.place y) :
    right.depth y < pairLeft.depth y := by
  simp only [place, ends] at h
  simp only [depth, moveLift, show smoothStep 2 (5 / 2) y = 5 / 7 by linarith]
  norm_num

/-- The ribbons which meet are the line of `V` and the left leg of the pair. -/
theorem apart (r r' : CapRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2)
    (hy' : y ∈ Icc r'.levels.1 r'.levels.2) (hd : r.depth y = r'.depth y)
    (hp : r.place y = r'.place y) : r = r' := by
  have h0 := smoothStep_nonneg 2 (5 / 2) y
  have h1 := smoothStep_le_one 2 (5 / 2) y
  cases r <;> cases r'
  case pairLeft.right => exact absurd hd (pairLeft_over_right hp).ne'
  case right.pairLeft => exact absurd hd (pairLeft_over_right hp.symm).ne
  all_goals simp only [levels, mem_Icc] at hy hy'
  all_goals first
    | rfl
    | (exfalso; linarith [hy.1, hy.2, hy'.1, hy'.2])
    | (exfalso; simp only [place, ends] at hp; linarith)
    | (exfalso; rw [place_of_ge _ (by linarith), place_of_ge _ (by linarith)] at hp
       norm_num [ends] at hp)

end CapRibbon

namespace CapCoupon

/-- The sides and bases of a rectangle in the window. -/
def rect : CapCoupon → (ℝ × ℝ) × (ℝ × ℝ)
  | pair => ((-1, 1), (1 / 2, 3 / 2))
  | field => ((-5 / 2, -1 / 2), (3, 4))
  | fan => ((-5 / 4, 5 / 4), (19 / 4, 21 / 4))
  | edgeLeft => ((-21 / 10, -3 / 4), (27 / 5, 28 / 5))
  | edgeRight => ((3 / 4, 21 / 10), (29 / 5, 6))

open CapRibbon in
/-- The ribbons which enter a rectangle. -/
def below : CapCoupon → List CapRibbon
  | field => [left, pairLeft, right]
  | edgeLeft => [out, fanLeft]
  | edgeRight => [fanRight, pairRight]
  | _ => []

open CapRibbon in
/-- The ribbons which leave a rectangle. -/
def above : CapCoupon → List CapRibbon
  | pair => [pairLeft, pairRight]
  | field => [out]
  | fan => [fanLeft, exit, fanRight]
  | _ => []

theorem rect_bounds (c : CapCoupon) :
    -3 < c.rect.1.1 ∧ c.rect.1.1 < c.rect.1.2 ∧ c.rect.1.2 < 3 ∧ c.rect.2.1 < c.rect.2.2 := by
  cases c <;> simp only [rect] <;> norm_num

theorem rect_disjoint {c c' : CapCoupon} (h : c ≠ c') :
    c.rect.1.2 < c'.rect.1.1 ∨ c'.rect.1.2 < c.rect.1.1 ∨ c.rect.2.2 < c'.rect.2.1 ∨
      c'.rect.2.2 < c.rect.2.1 := by
  cases c <;> cases c' <;> first
    | exact absurd rfl h
    | (simp only [rect]; norm_num)

/-- The bases lie off the move. -/
theorem bases_off (c : CapCoupon) :
    (c.rect.2.1 < 2 ∨ 5 / 2 < c.rect.2.1) ∧ (c.rect.2.2 < 2 ∨ 5 / 2 < c.rect.2.2) := by
  cases c <;> simp only [rect] <;> norm_num

theorem finish_below (c : CapCoupon) (r : CapRibbon) (hr : r ∈ c.below) :
    r.levels.2 = c.rect.2.1 ∧ r.depth c.rect.2.1 = 1 / 2 ∧ deriv r.depth c.rect.2.1 = 0 ∧
      r.place c.rect.2.1 ∈ Ioo c.rect.1.1 c.rect.1.2 := by
  have h := (r.eventually_still c.bases_off.1).mono fun z hz => hz.2
  refine ⟨?_, h.self_of_nhds, ?_, ?_⟩
  · cases c <;> simp only [below, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
      rcases hr with rfl | rfl | rfl <;> rfl
  · exact (EventuallyEq.deriv_eq (f := fun _ => (1 / 2 : ℝ)) h).trans (deriv_const _ _)
  · cases c <;> simp only [below, List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl | rfl <;> rw [CapRibbon.place_of_ge _ (by norm_num [rect])] <;>
        norm_num [rect, CapRibbon.ends]
    · rcases hr with rfl | rfl <;> rw [CapRibbon.place_of_ge _ (by norm_num [rect])] <;>
        norm_num [rect, CapRibbon.ends]
    · rcases hr with rfl | rfl <;> rw [CapRibbon.place_of_ge _ (by norm_num [rect])] <;>
        norm_num [rect, CapRibbon.ends]

theorem start_above (c : CapCoupon) (r : CapRibbon) (hr : r ∈ c.above) :
    r.levels.1 = c.rect.2.2 ∧ r.depth c.rect.2.2 = 1 / 2 ∧ deriv r.depth c.rect.2.2 = 0 ∧
      r.place c.rect.2.2 ∈ Ioo c.rect.1.1 c.rect.1.2 := by
  have h := (r.eventually_still c.bases_off.2).mono fun z hz => hz.2
  refine ⟨?_, h.self_of_nhds, ?_, ?_⟩
  · cases c <;> simp only [above, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
      rcases hr with rfl | rfl | rfl <;> rfl
  · exact (EventuallyEq.deriv_eq (f := fun _ => (1 / 2 : ℝ)) h).trans (deriv_const _ _)
  · cases c <;> simp only [above, List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl <;> rw [CapRibbon.place_of_le _ (by norm_num [rect])] <;>
        norm_num [rect, CapRibbon.ends]
    · subst hr
      rw [CapRibbon.place_of_ge _ (by norm_num [rect])]
      norm_num [rect, CapRibbon.ends]
    · rcases hr with rfl | rfl | rfl <;> rw [CapRibbon.place_of_ge _ (by norm_num [rect])] <;>
        norm_num [rect, CapRibbon.ends]

/-- Apart from its legs no ribbon meets a rectangle. -/
theorem avoid (r : CapRibbon) (c : CapCoupon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2)
    (hc : y ∈ Icc c.rect.2.1 c.rect.2.2) (hp : r.place y ∈ Icc c.rect.1.1 c.rect.1.2) :
    (r ∈ c.below ∧ y = r.levels.2) ∨ (r ∈ c.above ∧ y = r.levels.1) := by
  cases r <;> cases c <;>
    simp only [CapRibbon.levels, rect, mem_Icc] at hy hc hp <;>
    first
      | (exfalso; linarith [hy.1, hy.2, hc.1, hc.2])
      | exact Or.inl ⟨by simp [below], le_antisymm hy.2 hc.1⟩
      | exact Or.inr ⟨by simp [above], le_antisymm hc.2 hy.1⟩
      | (exfalso; rw [CapRibbon.place_of_le _ (by linarith)] at hp
         norm_num [CapRibbon.ends] at hp)
      | (exfalso; rw [CapRibbon.place_of_ge _ (by linarith)] at hp
         norm_num [CapRibbon.ends] at hp)

end CapCoupon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A] {U V : C}

/-- **The sketch of a cap.** -/
def capSketch (f : (U ⊗ A) ⊗ V ⟶ A) : GraphSketch C where
  Ribbon := CapRibbon
  Coupon := CapCoupon
  path r y := capPlace (r.place y)
  depth r := r.depth
  start r := r.levels.1
  finish r := r.levels.2
  colour
    | .left => U
    | .right => V
    | _ => A
  left c := capPlace c.rect.1.1
  right c := capPlace c.rect.1.2
  bot c := c.rect.2.1
  top c := c.rect.2.2
  below := CapCoupon.below
  above := CapCoupon.above
  morph
    | .pair => FrobeniusNetwork.copairing A
    | .field => (α_ U A V).inv ≫ f
    | .fan => FrobeniusNetwork.fan A 2
    | .edgeLeft => FrobeniusNetwork.pairing A
    | .edgeRight => FrobeniusNetwork.pairing A
  contDiff_path r := (r.contDiff_place.add contDiff_const).div_const _
  contDiff_depth r := r.contDiff_depth
  start_lt_finish r := by cases r <;> simp only [CapRibbon.levels] <;> norm_num
  point_mem r y _ := by
    obtain ⟨h1, h2⟩ := r.place_bounds y
    obtain ⟨h3, h4⟩ := moveLift_mem 2 (5 / 2) y
    refine ⟨?_, by simp only [capPlace]; linarith, by simp only [capPlace]; linarith⟩
    cases r <;> simp only [CapRibbon.depth] <;> constructor <;> linarith
  apart r r' y hy hy' hd hp := r.apart r' hy hy' hd (capPlace_inj.1 hp)
  left_pos c := by
    simp only [capPlace]
    linarith [c.rect_bounds.1]
  left_lt_right c := capPlace_lt.2 c.rect_bounds.2.1
  right_lt_one c := by
    simp only [capPlace]
    linarith [c.rect_bounds.2.2.1]
  bot_lt_top c := c.rect_bounds.2.2.2
  rect_disjoint c c' h := by
    simp only [capPlace_lt]
    exact CapCoupon.rect_disjoint h
  avoid r c y hy hc _ hp := c.avoid r hy hc ⟨capPlace_le.1 hp.1, capPlace_le.1 hp.2⟩
  finish_below c r hr := by
    obtain ⟨h1, h2, h3, h4⟩ := c.finish_below r hr
    exact ⟨h1, h2, h3, capPlace_lt.2 h4.1, capPlace_lt.2 h4.2⟩
  start_above c r hr := by
    obtain ⟨h1, h2, h3, h4⟩ := c.start_above r hr
    exact ⟨h1, h2, h3, capPlace_lt.2 h4.1, capPlace_lt.2 h4.2⟩
  below_sorted c := by
    cases c <;> simp (discharger := norm_num) [CapCoupon.below, CapCoupon.rect, capPlace_lt,
      CapRibbon.place_of_ge, CapRibbon.ends] <;> norm_num
  above_sorted c := by
    cases c <;> simp (discharger := norm_num) [CapCoupon.above, CapCoupon.rect, capPlace_lt,
      CapRibbon.place_of_ge, CapRibbon.place_of_le, CapRibbon.ends]
    norm_num

end DefectTQFT.FRS

end
