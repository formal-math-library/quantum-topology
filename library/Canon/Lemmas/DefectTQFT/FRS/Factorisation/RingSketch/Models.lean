/-
The sketch of the ring about the descending end of the arch.
-/
import Canon.DefectTQFT.FRS.Fragments
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Basic
import Canon.Lemmas.DefectTQFT.FRS.Slicing.Network

/-!
# The sketch of the ring

The lower part of the column with the ring: the lines of `V` and `V'` rise, the lower vertex of
the ring starts left of the line of `V'` with one leg over it, its middle leg passes over the left
leg and later over the line of `V` to the left top, the line of `V'` passes over the left leg, and
the upper vertex and two edges close the ring, whose exit rises to the right top.

All places are given in the first coordinate `x ∈ (-5 / 2, 15 / 2)` of the column; the place in the
cube is `(x + 5 / 2) / 10`, so that `0` and `5` lie over the quarters.

## Main definitions

* `DefectTQFT.FRS.ringSketch`: the sketch.

## Main results

* `DefectTQFT.FRS.RingRibbon.cross`: where two ribbons meet the one of higher rank is in front.
-/

open CategoryTheory Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The place in the cube of a first coordinate of the column. -/
def ringPlace (x : ℝ) : ℝ :=
  (x + 5 / 2) / 10

theorem ringPlace_lt {x x' : ℝ} : ringPlace x < ringPlace x' ↔ x < x' := by
  simp only [ringPlace]
  constructor <;> intro h <;> linarith

theorem ringPlace_le {x x' : ℝ} : ringPlace x ≤ ringPlace x' ↔ x ≤ x' := by
  simp only [ringPlace]
  constructor <;> intro h <;> linarith

theorem ringPlace_inj {x x' : ℝ} : ringPlace x = ringPlace x' ↔ x = x' := by
  simp only [ringPlace]
  constructor <;> intro h <;> linarith

/-- The lift of a ribbon towards the viewer while it moves between two heights. -/
def moveLift (lo hi y : ℝ) : ℝ :=
  smoothStep lo hi y * (1 - smoothStep lo hi y) / 2

theorem moveLift_mem (lo hi y : ℝ) : moveLift lo hi y ∈ Icc (0 : ℝ) (1 / 8) := by
  have h0 := smoothStep_nonneg lo hi y
  have h1 := smoothStep_le_one lo hi y
  rw [moveLift]
  constructor
  · exact div_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (by norm_num)
  · nlinarith [sq_nonneg (2 * smoothStep lo hi y - 1)]

theorem contDiff_moveLift (lo hi : ℝ) : ContDiff ℝ ∞ (moveLift lo hi) :=
  ((contDiff_smoothStep lo hi).mul (contDiff_const.sub (contDiff_smoothStep lo hi))).div_const _

theorem moveLift_of_le {lo hi y : ℝ} (h : lo < hi) (hy : y ≤ lo) : moveLift lo hi y = 0 := by
  simp [moveLift, smoothStep_of_le h hy]

theorem moveLift_of_ge {lo hi y : ℝ} (h : lo < hi) (hy : hi ≤ y) : moveLift lo hi y = 0 := by
  simp [moveLift, smoothStep_of_ge h hy]

/-- Off the heights of the move the lift vanishes nearby. -/
theorem moveLift_eventually {lo hi y : ℝ} (h : lo < hi) (hy : y < lo ∨ hi < y) :
    moveLift lo hi =ᶠ[𝓝 y] fun _ => 0 := by
  rcases hy with hy | hy
  · exact mem_of_superset (Iio_mem_nhds hy) fun z hz => moveLift_of_le h (le_of_lt hz)
  · exact mem_of_superset (Ioi_mem_nhds hy) fun z hz => moveLift_of_ge h (le_of_lt hz)

/-- The ribbons of the ring sketch. -/
inductive RingRibbon
  | line
  | core
  | left
  | middle
  | right
  | upLeft
  | exit
  | upRight
  deriving DecidableEq

instance : Fintype RingRibbon :=
  ⟨{.line, .core, .left, .middle, .right, .upLeft, .exit, .upRight},
    fun r => by cases r <;> simp⟩

/-- The rectangles of the ring sketch. -/
inductive RingCoupon
  | lowFan
  | upFan
  | edgeLeft
  | edgeRight
  deriving DecidableEq

instance : Fintype RingCoupon :=
  ⟨{.lowFan, .upFan, .edgeLeft, .edgeRight}, fun r => by cases r <;> simp⟩

namespace RingRibbon

/-- The first coordinate in the column. -/
def place : RingRibbon → ℝ → ℝ
  | line => fun y => 3 / 2 * smoothStep (1 / 2) (9 / 10) y
  | core => fun y => 5 - 5 / 2 * smoothStep (37 / 5) (43 / 5) y
  | left => fun _ => 3
  | middle => fun y => 7 / 2 - 3 / 2 * smoothStep (27 / 5) (33 / 5) y - 2 * smoothStep 14 15 y
  | right => fun y => 4 + 2 * smoothStep (17 / 5) (23 / 5) y
  | upLeft => fun _ => 4
  | exit => fun _ => 5
  | upRight => fun _ => 11 / 2

/-- The depth: a moving ribbon comes towards the viewer. -/
def depth : RingRibbon → ℝ → ℝ
  | core => fun y => 1 / 2 + moveLift (37 / 5) (43 / 5) y
  | middle => fun y => 1 / 2 + (moveLift (27 / 5) (33 / 5) y + moveLift 14 15 y)
  | right => fun y => 1 / 2 + moveLift (17 / 5) (23 / 5) y
  | _ => fun _ => 1 / 2

/-- The heights at which the ribbon starts and ends. -/
def levels : RingRibbon → ℝ × ℝ
  | line => (-2, 69 / 4)
  | core => (-2, 19)
  | left => (2, 11)
  | middle => (2, 21)
  | right => (2, 25 / 2)
  | upLeft => (10, 11)
  | exit => (10, 21)
  | upRight => (10, 25 / 2)

/-- The order in depth: the ribbon of higher rank passes in front. -/
def rank : RingRibbon → ℝ
  | line => 0
  | left => 1
  | core => 2
  | middle => 3
  | right => 4
  | upLeft => 5
  | exit => 6
  | upRight => 7

theorem rank_injective : Function.Injective rank := by
  intro r r' h
  cases r <;> cases r' <;> first
    | rfl
    | (simp only [rank] at h; norm_num at h)

theorem contDiff_place (r : RingRibbon) : ContDiff ℝ ∞ r.place := by
  cases r
  exacts [contDiff_const.mul (contDiff_smoothStep _ _),
    contDiff_const.sub (contDiff_const.mul (contDiff_smoothStep _ _)), contDiff_const,
    (contDiff_const.sub (contDiff_const.mul (contDiff_smoothStep _ _))).sub
      (contDiff_const.mul (contDiff_smoothStep _ _)),
    contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _)), contDiff_const,
    contDiff_const, contDiff_const]

theorem contDiff_depth (r : RingRibbon) : ContDiff ℝ ∞ r.depth := by
  cases r
  exacts [contDiff_const, contDiff_const.add (contDiff_moveLift _ _), contDiff_const,
    contDiff_const.add ((contDiff_moveLift _ _).add (contDiff_moveLift _ _)),
    contDiff_const.add (contDiff_moveLift _ _), contDiff_const, contDiff_const, contDiff_const]

/-- An interval which holds the places of a ribbon. -/
def range : RingRibbon → ℝ × ℝ
  | line => (0, 3 / 2)
  | core => (5 / 2, 5)
  | left => (3, 3)
  | middle => (0, 7 / 2)
  | right => (4, 6)
  | upLeft => (4, 4)
  | exit => (5, 5)
  | upRight => (11 / 2, 11 / 2)

theorem place_mem_range (r : RingRibbon) (y : ℝ) : r.place y ∈ Icc r.range.1 r.range.2 := by
  have h := fun lo hi => And.intro (smoothStep_nonneg lo hi y) (smoothStep_le_one lo hi y)
  cases r <;> simp only [place, range, mem_Icc] <;> constructor <;>
    linarith [h (1 / 2) (9 / 10), h (37 / 5) (43 / 5), h (27 / 5) (33 / 5), h 14 15,
      h (17 / 5) (23 / 5)]

theorem depth_mem (r : RingRibbon) (y : ℝ) : r.depth y ∈ Ioo (0 : ℝ) 1 := by
  have h := fun lo hi => moveLift_mem lo hi y
  cases r <;> simp only [depth, mem_Ioo] <;> constructor <;>
    linarith [(h (37 / 5) (43 / 5)).1, (h (37 / 5) (43 / 5)).2, (h (27 / 5) (33 / 5)).1,
      (h (27 / 5) (33 / 5)).2, (h 14 15).1, (h 14 15).2, (h (17 / 5) (23 / 5)).1,
      (h (17 / 5) (23 / 5)).2]

/-- The middle leg crosses the line of `V` in front of it. -/
theorem middle_over_line {y : ℝ} (h : middle.place y = line.place y) :
    line.depth y < middle.depth y := by
  simp only [place] at h
  have a1 := smoothStep_le_one (1 / 2) (9 / 10) y
  have a2 := smoothStep_le_one (27 / 5) (33 / 5) y
  have hy : 14 < y := lt_of_not_ge fun hy => by
    rw [smoothStep_of_le (by norm_num) hy] at h
    linarith
  rw [smoothStep_of_ge (by norm_num) (show (33 / 5 : ℝ) ≤ y by linarith),
    smoothStep_of_ge (by norm_num) (show (9 / 10 : ℝ) ≤ y by linarith)] at h
  simp only [depth, moveLift_of_ge (show (27 / 5 : ℝ) < 33 / 5 by norm_num)
    (show (33 / 5 : ℝ) ≤ y by linarith)]
  rw [moveLift, show smoothStep 14 15 y = 1 / 4 by linarith]
  norm_num

/-- The line of `V'` crosses the left leg in front of it. -/
theorem core_over_left {y : ℝ} (h : core.place y = left.place y) :
    left.depth y < core.depth y := by
  simp only [place] at h
  simp only [depth, moveLift, show smoothStep (37 / 5) (43 / 5) y = 4 / 5 by linarith]
  norm_num

/-- The middle leg crosses the left leg in front of it. -/
theorem middle_over_left {y : ℝ} (hy : y ≤ 11) (h : middle.place y = left.place y) :
    left.depth y < middle.depth y := by
  simp only [place, smoothStep_of_le (show (14 : ℝ) < 15 by norm_num)
    (show y ≤ 14 by linarith)] at h
  simp only [depth, moveLift_of_le (show (14 : ℝ) < 15 by norm_num) (show y ≤ 14 by linarith)]
  rw [moveLift, show smoothStep (27 / 5) (33 / 5) y = 1 / 3 by linarith]
  norm_num

/-- The right leg crosses the line of `V'` in front of it. -/
theorem right_over_core {y : ℝ} (h : right.place y = core.place y) :
    core.depth y < right.depth y := by
  simp only [place] at h
  have hy : y < 37 / 5 := lt_of_not_ge fun hy => by
    rw [smoothStep_of_ge (by norm_num) (show (23 / 5 : ℝ) ≤ y by linarith)] at h
    linarith [smoothStep_nonneg (37 / 5) (43 / 5) y]
  rw [smoothStep_of_le (by norm_num) hy.le] at h
  simp only [depth, moveLift_of_le (show (37 / 5 : ℝ) < 43 / 5 by norm_num) hy.le]
  rw [moveLift, show smoothStep (17 / 5) (23 / 5) y = 1 / 2 by linarith]
  norm_num

/-- The middle leg and the line of `V'` do not meet. -/
theorem middle_ne_core (y : ℝ) : middle.place y ≠ core.place y := by
  intro h
  simp only [place] at h
  have a1 := smoothStep_nonneg (27 / 5) (33 / 5) y
  have a2 := smoothStep_nonneg 14 15 y
  have a3 := smoothStep_le_one (37 / 5) (43 / 5) y
  rcases le_or_gt y (37 / 5) with hy | hy
  · rw [smoothStep_of_le (by norm_num) hy] at h
    linarith
  · rw [smoothStep_of_ge (by norm_num) (show (33 / 5 : ℝ) ≤ y by linarith)] at h
    linarith

/-- Where the right leg has moved. -/
theorem right_place_of_ge {y : ℝ} (h : 23 / 5 ≤ y) : right.place y = 6 := by
  simp only [place, smoothStep_of_ge (show (17 / 5 : ℝ) < 23 / 5 by norm_num) h]
  norm_num

/-- Where the line of `V'` has moved. -/
theorem core_place_of_ge {y : ℝ} (h : 43 / 5 ≤ y) : core.place y = 5 / 2 := by
  simp only [place, smoothStep_of_ge (show (37 / 5 : ℝ) < 43 / 5 by norm_num) h]
  norm_num

/-- **Where two ribbons meet the one of higher rank is in front.** -/
theorem cross {r r' : RingRibbon} {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2)
    (hy' : y ∈ Icc r'.levels.1 r'.levels.2) (hp : r.place y = r'.place y)
    (hr : r.rank < r'.rank) : r.depth y < r'.depth y := by
  cases r <;> cases r' <;> simp only [rank] at hr
  case line.middle => exact middle_over_line hp.symm
  case left.core => exact core_over_left hp.symm
  case left.middle => exact middle_over_left hy.2 hp.symm
  case core.right => exact right_over_core hp.symm
  case core.middle => exact absurd hp.symm (middle_ne_core y)
  all_goals (exfalso; simp only [levels, mem_Icc] at hy hy')
  all_goals first
    | linarith
    | (have h₁ := place_mem_range line y; have h₂ := place_mem_range middle y
       have h₃ := place_mem_range core y; have h₄ := place_mem_range right y
       simp only [range, mem_Icc] at h₁ h₂ h₃ h₄
       simp only [place] at hp h₁ h₂ h₃ h₄
       linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, h₄.1, h₄.2])
    | (rw [right_place_of_ge (by linarith)] at hp; simp only [place] at hp; linarith)
    | (rw [core_place_of_ge (by linarith)] at hp; simp only [place] at hp; linarith)

/-- Two ribbons never meet. -/
theorem apart (r r' : RingRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2)
    (hy' : y ∈ Icc r'.levels.1 r'.levels.2) (hd : r.depth y = r'.depth y)
    (hp : r.place y = r'.place y) : r = r' := by
  rcases lt_trichotomy r.rank r'.rank with h | h | h
  · exact absurd hd (cross hy hy' hp h).ne
  · exact rank_injective h
  · exact absurd hd.symm (cross hy' hy hp.symm h).ne

end RingRibbon

namespace RingCoupon

/-- The sides and bases of a rectangle in the column. -/
def rect : RingCoupon → (ℝ × ℝ) × (ℝ × ℝ)
  | lowFan => ((13 / 5, 22 / 5), (1, 2))
  | upFan => ((19 / 5, 57 / 10), (19 / 2, 10))
  | edgeLeft => ((14 / 5, 21 / 5), (11, 23 / 2))
  | edgeRight => ((53 / 10, 31 / 5), (25 / 2, 13))

/-- The ribbons which enter a rectangle. -/
def below : RingCoupon → List RingRibbon
  | edgeLeft => [.left, .upLeft]
  | edgeRight => [.upRight, .right]
  | _ => []

/-- The ribbons which leave a rectangle. -/
def above : RingCoupon → List RingRibbon
  | lowFan => [.left, .middle, .right]
  | upFan => [.upLeft, .exit, .upRight]
  | _ => []

theorem rect_bounds (c : RingCoupon) :
    -1 < c.rect.1.1 ∧ c.rect.1.1 < c.rect.1.2 ∧ c.rect.1.2 < 7 ∧ c.rect.2.1 < c.rect.2.2 := by
  cases c <;> simp only [rect] <;> norm_num

theorem rect_disjoint {c c' : RingCoupon} (h : c ≠ c') :
    c.rect.1.2 < c'.rect.1.1 ∨ c'.rect.1.2 < c.rect.1.1 ∨ c.rect.2.2 < c'.rect.2.1 ∨
      c'.rect.2.2 < c.rect.2.1 := by
  cases c <;> cases c' <;> first
    | exact absurd rfl h
    | (simp only [rect]; norm_num)

theorem finish_below (c : RingCoupon) (r : RingRibbon) (hr : r ∈ c.below) :
    r.levels.2 = c.rect.2.1 ∧ r.depth c.rect.2.1 = 1 / 2 ∧ deriv r.depth c.rect.2.1 = 0 ∧
      r.place c.rect.2.1 ∈ Ioo c.rect.1.1 c.rect.1.2 := by
  cases c <;> simp only [below, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl <;> refine ⟨rfl, rfl, deriv_const _ _, ?_⟩ <;>
      simp only [RingRibbon.place, rect, mem_Ioo] <;> norm_num
  · rcases hr with rfl | rfl
    · refine ⟨rfl, rfl, deriv_const _ _, ?_⟩
      simp only [RingRibbon.place, rect, mem_Ioo]
      norm_num
    · have hev : RingRibbon.right.depth =ᶠ[𝓝 (25 / 2)] fun _ => 1 / 2 :=
        (moveLift_eventually (show (17 / 5 : ℝ) < 23 / 5 by norm_num) (Or.inr (by norm_num))).mono
          fun z hz => by simp [RingRibbon.depth, hz]
      refine ⟨rfl, hev.self_of_nhds, by rw [rect, hev.deriv_eq, deriv_const], ?_⟩
      rw [rect, RingRibbon.right_place_of_ge (by norm_num), mem_Ioo]
      norm_num

theorem start_above (c : RingCoupon) (r : RingRibbon) (hr : r ∈ c.above) :
    r.levels.1 = c.rect.2.2 ∧ r.depth c.rect.2.2 = 1 / 2 ∧ deriv r.depth c.rect.2.2 = 0 ∧
      r.place c.rect.2.2 ∈ Ioo c.rect.1.1 c.rect.1.2 := by
  cases c <;> simp only [above, List.mem_cons, List.not_mem_nil, or_false] at hr
  · rcases hr with rfl | rfl | rfl
    · refine ⟨rfl, rfl, deriv_const _ _, ?_⟩
      simp only [RingRibbon.place, rect, mem_Ioo]
      norm_num
    · have hev : RingRibbon.middle.depth =ᶠ[𝓝 2] fun _ => 1 / 2 :=
        ((moveLift_eventually (show (27 / 5 : ℝ) < 33 / 5 by norm_num) (Or.inl (by norm_num))).and
          (moveLift_eventually (show (14 : ℝ) < 15 by norm_num) (Or.inl (by norm_num)))).mono
          fun z hz => by simp [RingRibbon.depth, hz.1, hz.2]
      refine ⟨rfl, hev.self_of_nhds, by rw [rect, hev.deriv_eq, deriv_const], ?_⟩
      simp only [RingRibbon.place, rect, mem_Ioo,
        smoothStep_of_le (show (27 / 5 : ℝ) < 33 / 5 by norm_num)
          (show (2 : ℝ) ≤ 27 / 5 by norm_num),
        smoothStep_of_le (show (14 : ℝ) < 15 by norm_num) (show (2 : ℝ) ≤ 14 by norm_num)]
      norm_num
    · have hev : RingRibbon.right.depth =ᶠ[𝓝 2] fun _ => 1 / 2 :=
        (moveLift_eventually (show (17 / 5 : ℝ) < 23 / 5 by norm_num) (Or.inl (by norm_num))).mono
          fun z hz => by simp [RingRibbon.depth, hz]
      refine ⟨rfl, hev.self_of_nhds, by rw [rect, hev.deriv_eq, deriv_const], ?_⟩
      simp only [RingRibbon.place, rect, mem_Ioo,
        smoothStep_of_le (show (17 / 5 : ℝ) < 23 / 5 by norm_num)
          (show (2 : ℝ) ≤ 17 / 5 by norm_num)]
      norm_num
  · rcases hr with rfl | rfl | rfl <;> refine ⟨rfl, rfl, deriv_const _ _, ?_⟩ <;>
      simp only [RingRibbon.place, rect, mem_Ioo] <;> norm_num

/-- Apart from its legs no ribbon meets a rectangle. -/
theorem avoid (r : RingRibbon) (c : RingCoupon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2)
    (hc : y ∈ Icc c.rect.2.1 c.rect.2.2) (hp : r.place y ∈ Icc c.rect.1.1 c.rect.1.2) :
    (r ∈ c.below ∧ y = r.levels.2) ∨ (r ∈ c.above ∧ y = r.levels.1) := by
  obtain ⟨a, b⟩ := r.place_mem_range y
  cases r <;> cases c <;>
    simp only [RingRibbon.levels, RingRibbon.range, rect, mem_Icc] at hy hc hp a b <;>
    first
      | (exfalso; linarith [hy.1, hy.2, hc.1, hc.2, hp.1, hp.2])
      | exact Or.inl ⟨by simp [below], le_antisymm hy.2 hc.1⟩
      | exact Or.inr ⟨by simp [above], le_antisymm hc.2 hy.1⟩
      | (exfalso; rw [RingRibbon.core_place_of_ge (by linarith)] at hp; linarith [hp.1, hp.2])
      | (exfalso; rw [RingRibbon.right_place_of_ge (by linarith)] at hp; linarith [hp.1, hp.2])
      | (exfalso; simp only [RingRibbon.place,
          smoothStep_of_le (show (37 / 5 : ℝ) < 43 / 5 by norm_num)
            (show y ≤ 37 / 5 by linarith)] at hp
         linarith [hp.1, hp.2])
      | (exfalso; simp only [RingRibbon.place,
          smoothStep_of_ge (show (27 / 5 : ℝ) < 33 / 5 by norm_num)
            (show (33 / 5 : ℝ) ≤ y by linarith)] at hp
         linarith [hp.1, hp.2, smoothStep_nonneg 14 15 y])

end RingCoupon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]

/-- **The sketch of the ring.** -/
def ringSketch (V V' : C) : GraphSketch C where
  Ribbon := RingRibbon
  Coupon := RingCoupon
  path r y := ringPlace (r.place y)
  depth r := r.depth
  start r := r.levels.1
  finish r := r.levels.2
  colour
    | .line => V
    | .core => V'
    | _ => A
  left c := ringPlace c.rect.1.1
  right c := ringPlace c.rect.1.2
  bot c := c.rect.2.1
  top c := c.rect.2.2
  below := RingCoupon.below
  above := RingCoupon.above
  morph
    | .lowFan => FrobeniusNetwork.fan A 2
    | .upFan => FrobeniusNetwork.fan A 2
    | .edgeLeft => FrobeniusNetwork.pairing A
    | .edgeRight => FrobeniusNetwork.pairing A
  contDiff_path r := (r.contDiff_place.add contDiff_const).div_const _
  contDiff_depth r := r.contDiff_depth
  start_lt_finish r := by cases r <;> simp only [RingRibbon.levels] <;> norm_num
  point_mem r y _ := by
    obtain ⟨h1, h2⟩ := r.place_mem_range y
    refine ⟨r.depth_mem y, ?_⟩
    cases r <;> simp only [RingRibbon.range] at h1 h2 <;>
      exact ⟨by simp only [ringPlace]; linarith, by simp only [ringPlace]; linarith⟩
  apart r r' y hy hy' hd hp := r.apart r' hy hy' hd (ringPlace_inj.1 hp)
  left_pos c := by
    simp only [ringPlace]
    linarith [c.rect_bounds.1]
  left_lt_right c := ringPlace_lt.2 c.rect_bounds.2.1
  right_lt_one c := by
    simp only [ringPlace]
    linarith [c.rect_bounds.2.2.1]
  bot_lt_top c := c.rect_bounds.2.2.2
  rect_disjoint c c' h := by
    simp only [ringPlace_lt]
    exact RingCoupon.rect_disjoint h
  avoid r c y hy hc _ hp := c.avoid r hy hc ⟨ringPlace_le.1 hp.1, ringPlace_le.1 hp.2⟩
  finish_below c r hr := by
    obtain ⟨h1, h2, h3, h4⟩ := c.finish_below r hr
    exact ⟨h1, h2, h3, ringPlace_lt.2 h4.1, ringPlace_lt.2 h4.2⟩
  start_above c r hr := by
    obtain ⟨h1, h2, h3, h4⟩ := c.start_above r hr
    exact ⟨h1, h2, h3, ringPlace_lt.2 h4.1, ringPlace_lt.2 h4.2⟩
  below_sorted c := by
    cases c <;> simp only [RingCoupon.below, RingCoupon.rect, ringPlace_lt, List.pairwise_cons,
      List.Pairwise.nil, List.mem_cons, List.not_mem_nil, forall_eq_or_imp,
      RingRibbon.right_place_of_ge (show (23 / 5 : ℝ) ≤ 25 / 2 by norm_num)] <;>
      simp only [RingRibbon.place] <;> norm_num
  above_sorted c := by
    cases c <;> simp only [RingCoupon.above, RingCoupon.rect, RingRibbon.place, ringPlace_lt,
      List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil, forall_eq_or_imp,
      smoothStep_of_le (show (27 / 5 : ℝ) < 33 / 5 by norm_num) (show (2 : ℝ) ≤ 27 / 5 by norm_num),
      smoothStep_of_le (show (14 : ℝ) < 15 by norm_num) (show (2 : ℝ) ≤ 14 by norm_num),
      smoothStep_of_le (show (17 / 5 : ℝ) < 23 / 5 by norm_num)
        (show (2 : ℝ) ≤ 17 / 5 by norm_num)] <;> norm_num

end DefectTQFT.FRS

end
