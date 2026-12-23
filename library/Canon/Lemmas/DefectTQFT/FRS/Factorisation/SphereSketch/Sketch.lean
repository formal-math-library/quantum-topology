/-
The sketch of the sphere with two bulk insertions, closed at the bottom.
-/
import Canon.DefectTQFT.FRS.Fragments
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.SphereSketch.Shapes
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Basic

/-!
# The sketch of the two-point sphere

A sphere with two bulk fields, its four columns closed below by two morphisms out of the unit,
one for the upper and one for the lower columns, is drawn as a sketch.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.sketch`: the sketch.

## Main results

* `DefectTQFT.FRS.SphereSketch.Ribbon.eventually_still_start`,
  `DefectTQFT.FRS.SphereSketch.Ribbon.eventually_still_finish`: the ribbons meet the rectangles in
  the plane of the centres.
-/

open CategoryTheory MonoidalCategory Set Real Filter
open scoped Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS.SphereSketch

theorem eventually_ge {a Z : ℝ} (h : a < Z) : ∀ᶠ Z' in 𝓝 Z, a ≤ Z' :=
  (eventually_gt_nhds h).mono fun _ => le_of_lt

theorem eventually_le {a Z : ℝ} (h : Z < a) : ∀ᶠ Z' in 𝓝 Z, Z' ≤ a :=
  (eventually_lt_nhds h).mono fun _ => le_of_lt

namespace Ribbon

/-- A column is in the plane of the centres above the crossing at the bottom. -/
theorem column_lift (b a : Bool) {Z : ℝ} (h : -(12 / 5) ≤ Z) :
    lift ((column b a).place Z) Z = (column b a).elevation Z :=
  lift_column b a h

/-- The second ribbon of a pair is in the plane of the centres below the crossing. -/
theorem leg_lift_of_le (b : Bool) {Z : ℝ} (h₁ : poleLevel b - 3 / 4 ≤ Z)
    (h₂ : Z ≤ poleLevel b - 9 / 20) : lift ((leg b).place Z) Z = 0 := by
  have hε : scale = 1 / 100 := rfl
  have hb : -1 ≤ poleLevel b ∧ poleLevel b ≤ 1 := by cases b <;> norm_num [poleLevel]
  have h : -(12 / 5) ≤ Z := by linarith
  have hg : segment b Z ≤ -1 := segment_le_iff.2 (h₂.trans (by rw [hε]; linarith))
  simp only [place]
  rw [legPlace_of_le b h₂, lift_of_clear (by linarith)]
  have hown : poleLift b (stand b + 5 / 4 * scale) Z = 0 := poleLift_eq_zero fun a => by
    rw [columnPlace_of_ge b a h, standPlace_of_le b a hg, gap_of_le (by linarith), mul_one]
    cases a <;> norm_num [hε]
  cases b
  · rw [hown, poleLift_of_far fun _ a => ?_, zero_add]
    rw [columnPlace_north_of_le a h (by simp [poleLevel] at h₂; linarith)]
    cases a <;> norm_num [stand, hε]
  · rw [hown, poleLift_of_level, add_zero]
    simp only [poleLevel, if_true] at h₁
    rw [le_segment_iff]
    simp only [poleLevel, Bool.false_eq_true, if_false, hε]
    linarith

/-- Above the crossings the ribbons on the right are in the plane of the centres. -/
theorem lift_right {X Z : ℝ} (hX : 7 / 20 ≤ X) (h : -(12 / 5) ≤ Z) : lift X Z = 0 := by
  refine lift_eq_zero (by linarith) fun b hb a => le_abs.2 (Or.inl ?_)
  have := (columnPlace_mem b a hb.le).2
  rw [show scale = 1 / 100 from rfl] at this
  linarith

theorem leg_lift_of_ge (b : Bool) {Z : ℝ} (h : poleLevel b - 7 / 20 ≤ Z) :
    lift ((leg b).place Z) Z = 0 := by
  simp only [place]
  rw [legPlace_of_ge b h]
  refine lift_right ?_ ?_ <;> cases b <;> simp only [legTarget, poleLevel, Bool.false_eq_true,
    if_false, if_true] at h ⊢ <;> linarith

theorem out_lift (b : Bool) {Z : ℝ} (h : poleLevel b + scale ≤ Z) :
    lift ((out b).place Z) Z = 0 := by
  have hε : scale = 1 / 100 := rfl
  have hb : -1 ≤ poleLevel b ∧ poleLevel b ≤ 1 := by cases b <;> norm_num [poleLevel]
  refine lift_eq_zero (by linarith) fun b' hb' a => ?_
  cases b
  · cases b'
    · exfalso
      have := segment_le_iff.1 hb'.le
      rcases (show Z ≤ poleLevel false + scale * 1 from this).eq_or_lt with e | e
      · rw [e, segment, add_sub_cancel_left, mul_one, div_self scale_pos.ne'] at hb'
        exact lt_irrefl _ hb'
      · linarith
    · simp only [place]
      have hx := (outPlace_south_mem Z).1
      refine le_abs.2 (Or.inl ?_)
      simp only [poleLevel, Bool.false_eq_true, if_false] at h
      rcases le_or_gt Z (49 / 50) with hZ | hZ
      · rw [columnPlace_north_of_le a (by linarith) hZ]
        rw [hε] at hx ⊢
        cases a <;> norm_num <;> linarith
      · rw [outPlace_south_of_ge (by linarith)]
        have := (columnPlace_mem true a hb'.le).2
        rw [hε] at this
        linarith
  · exfalso
    simp only [poleLevel, if_true] at h
    cases b'
    · have := segment_le_iff.1 hb'.le
      simp only [poleLevel, Bool.false_eq_true, if_false, hε] at this
      linarith
    · have := (segment_le_iff (g := 1)).1 hb'.le
      have e : Z = poleLevel true + scale * 1 := le_antisymm this (by
        simp only [poleLevel, if_true]; linarith)
      rw [e, segment, add_sub_cancel_left, mul_one, div_self scale_pos.ne'] at hb'
      exact lt_irrefl _ hb'

/-- Near its start a ribbon is in the plane of the centres. -/
theorem eventually_still_start (r : Ribbon) :
    ∀ᶠ Z in 𝓝 r.ends.1, r.depth Z = 1 / 2 := by
  suffices h : ∀ᶠ Z in 𝓝 r.ends.1, lift (r.place Z) Z = r.elevation Z from
    h.mono fun Z hZ => by simp [depth, drawDepth, hZ]
  have hε : scale = 1 / 100 := rfl
  rcases r with ⟨b, a⟩ | b | b | b
  · have hlow : ∀ᶠ Z in 𝓝 (column b a).ends.1, Z ≤ -(37 / 10) :=
      eventually_le (by cases a <;> simp only [ends] <;> norm_num)
    filter_upwards [hlow] with Z hZ
    have hf : followed Z = 0 := smoothStep_of_le (by norm_num) hZ
    have hg : segment b Z ≤ -1 := segment_le_iff.2 (hZ.trans (by
      cases b <;> norm_num [poleLevel, hε]))
    simp only [place, elevation]
    rw [lift, hf, columnPlace_of_le b a (by linarith), level_of_le a hg]
    cases a
    · rw [smoothStep_of_ge (by norm_num) (by cases b <;> norm_num [bottomPlace, hε])]
      norm_num [side]
    · rw [smoothStep_of_le (by norm_num) (by cases b <;> norm_num [bottomPlace])]
      norm_num [side]
  · filter_upwards [eventually_ge (a := poleLevel b - 3 / 4) (by simp only [ends]; linarith),
      eventually_le (a := poleLevel b + 2 * scale) (by
      simp only [ends, hε]
      linarith)]
      with Z h1 h2 using lift_middle b h1 h2
  · filter_upwards [eventually_ge (a := poleLevel b - 3 / 4) (by simp only [ends]; linarith),
      eventually_le (a := poleLevel b - 9 / 20) (by simp only [ends]; linarith)]
      with Z h1 h2 using leg_lift_of_le b h1 h2
  · filter_upwards [eventually_ge (a := poleLevel b + scale) (by
      simp only [ends, hε]
      linarith)] with Z h1 using out_lift b h1

/-- Near its end a ribbon is in the plane of the centres. -/
theorem eventually_still_finish (r : Ribbon) :
    ∀ᶠ Z in 𝓝 r.ends.2, r.depth Z = 1 / 2 := by
  suffices h : ∀ᶠ Z in 𝓝 r.ends.2, lift (r.place Z) Z = r.elevation Z from
    h.mono fun Z hZ => by simp [depth, drawDepth, hZ]
  have hε : scale = 1 / 100 := rfl
  rcases r with ⟨b, a⟩ | b | b | b
  · filter_upwards [eventually_ge (a := -(12 / 5)) (by
      cases b <;> cases a <;> norm_num [ends, poleLevel, hε])] with Z hZ using column_lift b a hZ
  · filter_upwards [eventually_ge (a := poleLevel b - 3 / 4) (by
      simp only [ends, hε]
      linarith), eventually_le (a := poleLevel b + 2 * scale) (by
      simp only [ends, hε]
      linarith)] with Z h1 h2 using lift_middle b h1 h2
  · filter_upwards [eventually_ge (a := poleLevel b - 7 / 20) (by
      cases b <;> norm_num [ends, poleLevel])] with Z h1 using leg_lift_of_ge b h1
  · filter_upwards [eventually_ge (a := poleLevel b + scale) (by
      cases b <;> norm_num [ends, poleLevel, hε])] with Z h1 using out_lift b h1

theorem depth_mem (r : Ribbon) (Z : ℝ) : r.depth Z ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨l1, l2⟩ := abs_le.1 (abs_lift_le (r.place Z) Z)
  obtain ⟨e1, e2⟩ : -2 ≤ r.elevation Z ∧ r.elevation Z ≤ 2 := by
    cases r
    exacts [abs_le.1 (abs_level_le _ _), ⟨by norm_num [elevation], by norm_num [elevation]⟩,
      ⟨by norm_num [elevation], by norm_num [elevation]⟩,
      ⟨by norm_num [elevation], by norm_num [elevation]⟩]
  simp only [depth, drawDepth]
  constructor <;> linarith

theorem place_mem (r : Ribbon) {Z : ℝ} (h : Z ∈ Icc r.ends.1 r.ends.2) :
    r.place Z ∈ Ioo (-10 : ℝ) 3 := by
  have hε : scale = 1 / 100 := rfl
  rcases r with ⟨b, a⟩ | b | b | b
  · obtain ⟨h1, h2⟩ := columnPlace_mem b a (segment_le_one h)
    rw [hε] at h2
    exact ⟨by simp only [place]; linarith, by simp only [place]; linarith⟩
  · have h2 := (middle_ne_leg b h).2
    simp only [ends, mem_Icc] at h
    have hb : -1 ≤ poleLevel b := by cases b <;> norm_num [poleLevel]
    have h' : -(12 / 5) ≤ Z := by linarith [h.1]
    obtain ⟨m1, -⟩ := middlePlace_mem b h'
    have h3 := (columnPlace_mem b true (Z := Z) (segment_le_iff.2 (by linarith [h.2]))).1
    have := mul_pos scale_pos (gap_pos (segment b Z))
    simp only [place] at h2 ⊢
    rw [hε] at h2
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨h1, h2⟩ := legPlace_mem b Z
    simp only [place]
    cases b <;> norm_num [stand, legTarget, hε] at h1 h2 <;>
      exact ⟨by linarith, by linarith⟩
  · cases b
    · obtain ⟨h1, h2⟩ := outPlace_south_mem Z
      rw [hε] at h1
      exact ⟨by simp only [place]; linarith, by simp only [place]; linarith⟩
    · simp only [place]
      rw [outPlace_north, hε]
      norm_num

end Ribbon

namespace Rect

theorem finish_below (c : Rect) (r : Ribbon) (hr : r ∈ c.below) :
    r.ends.2 = c.sides.2.1 ∧ r.place c.sides.2.1 ∈ Ioo c.sides.1.1 c.sides.1.2 := by
  have hε : scale = 1 / 100 := rfl
  rcases c with ⟨u⟩ | ⟨u⟩ | ⟨u⟩ | ⟨u⟩
  · simp [below] at hr
  · simp [below] at hr
  · simp only [below, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> refine ⟨rfl, ?_⟩ <;>
      simp only [Ribbon.place, sides, columnPlace_end, middlePlace_end, mem_Ioo] <;>
      norm_num [hε]
  · cases u <;> simp only [below, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
      rcases hr with rfl | rfl <;> refine ⟨rfl, ?_⟩ <;> simp only [Ribbon.place, sides]
    · rw [outPlace_north]
      norm_num [hε]
    · rw [legPlace_of_ge false (by norm_num [poleLevel])]
      norm_num [legTarget]
    · rw [legPlace_of_ge true (by norm_num [poleLevel])]
      norm_num [legTarget]
    · rw [outPlace_south_of_ge (by norm_num)]
      norm_num

theorem start_above (c : Rect) (r : Ribbon) (hr : r ∈ c.above) :
    r.ends.1 = c.sides.2.2 ∧ r.place c.sides.2.2 ∈ Ioo c.sides.1.1 c.sides.1.2 := by
  have hε : scale = 1 / 100 := rfl
  rcases c with ⟨u⟩ | ⟨u⟩ | ⟨u⟩ | ⟨u⟩
  · cases u <;> simp only [above, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
      rcases hr with rfl | rfl <;> refine ⟨rfl, ?_⟩ <;> simp only [Ribbon.place, sides] <;>
      rw [columnPlace_of_le _ _ (by norm_num)] <;> norm_num [bottomPlace, hε]
  · simp only [above, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> refine ⟨rfl, ?_⟩ <;> simp only [Ribbon.place, sides]
    · rw [middlePlace_of_le u (by linarith)]
      norm_num [hε]
    · rw [legPlace_of_le u (by linarith)]
      norm_num [hε]
  · simp only [above, List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    refine ⟨rfl, ?_⟩
    simp only [Ribbon.place, sides, mem_Ioo]
    cases u
    · simp only [poleLevel, Bool.false_eq_true, if_false, outPlace,
        smoothStep_of_le (show (-(9 / 10) : ℝ) < -(4 / 5) by norm_num)
          (show (-1 : ℝ) + 2 * scale ≤ -(9 / 10) by norm_num [hε])]
      norm_num [hε]
    · rw [outPlace_north]
      norm_num [hε]
  · simp [above] at hr

theorem below_sorted (c : Rect) :
    c.below.Pairwise fun r r' => r.place c.sides.2.1 < r'.place c.sides.2.1 := by
  have hε : scale = 1 / 100 := rfl
  rcases c with ⟨u⟩ | ⟨u⟩ | ⟨u⟩ | ⟨u⟩
  · simp [below]
  · simp [below]
  · simp only [below, List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, Ribbon.place, sides, columnPlace_end, middlePlace_end]
    norm_num [hε]
  · cases u <;> simp only [below, List.pairwise_cons, List.Pairwise.nil, List.mem_cons,
      List.not_mem_nil, forall_eq_or_imp, Ribbon.place, sides]
    · rw [outPlace_north, legPlace_of_ge false (by norm_num [poleLevel])]
      norm_num [legTarget, hε]
    · rw [legPlace_of_ge true (by norm_num [poleLevel]), outPlace_south_of_ge (by norm_num)]
      norm_num [legTarget]

theorem above_sorted (c : Rect) :
    c.above.Pairwise fun r r' => r.place c.sides.2.2 < r'.place c.sides.2.2 := by
  have hε : scale = 1 / 100 := rfl
  rcases c with ⟨u⟩ | ⟨u⟩ | ⟨u⟩ | ⟨u⟩
  · cases u <;> simp only [above, List.pairwise_cons, List.Pairwise.nil, List.mem_cons,
      List.not_mem_nil, forall_eq_or_imp, Ribbon.place, sides,
      columnPlace_of_le _ _ (show (-(24 / 5) : ℝ) ≤ -(13 / 5) by norm_num),
      columnPlace_of_le _ _ (show (-(19 / 5) : ℝ) ≤ -(13 / 5) by norm_num)] <;>
      norm_num [bottomPlace, hε]
  · simp only [above, List.pairwise_cons, List.Pairwise.nil, List.mem_cons, List.not_mem_nil,
      forall_eq_or_imp, Ribbon.place, sides, middlePlace_of_le u (show poleLevel u - 11 / 20 ≤
        poleLevel u - 1 / 5 by linarith), legPlace_of_le u (show poleLevel u - 11 / 20 ≤
        poleLevel u - 9 / 20 by linarith)]
    norm_num [hε]
  · simp [above]
  · simp [above]

end Rect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]
  {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (a : 𝟙_ C ⟶ l true ⊗ l false)
  (c : 𝟙_ C ⟶ r true ⊗ r false)

/-- **The sketch of the two-point sphere**, closed below by `a` and `c`. -/
def sketch : GraphSketch C where
  Ribbon := Ribbon
  Coupon := Rect
  path r Z := screen (r.place Z)
  depth r := r.depth
  start r := r.ends.1
  finish r := r.ends.2
  colour
    | .column b true => l b
    | .column b false => r b
    | _ => A
  left c := screen c.sides.1.1
  right c := screen c.sides.1.2
  bot c := c.sides.2.1
  top c := c.sides.2.2
  below := Rect.below
  above := Rect.above
  morph
    | .cap true => a
    | .cap false => c
    | .pair _ => pairMorphism A
    | .field b => (α_ (l b) A (r b)).inv ≫ φ b
    | .edge true => edgeMorphism A
    | .edge false => edgeMorphism A
  contDiff_path r := (r.contDiff_place.add contDiff_const).div_const _
  contDiff_depth r := r.contDiff_depth
  start_lt_finish r := r.ends_lt
  point_mem r Z hZ := by
    obtain ⟨h1, h2⟩ := r.place_mem hZ
    exact ⟨r.depth_mem Z, by simp only [screen]; linarith, by simp only [screen]; linarith⟩
  apart r r' Z hZ hZ' hd hp := r.apart r' hZ hZ' hd (screen_inj.1 hp)
  left_pos c := by
    simp only [screen]
    linarith [c.sides_mem.1]
  left_lt_right c := screen_lt.2 c.sides_mem.2.1
  right_lt_one c := by
    simp only [screen]
    linarith [c.sides_mem.2.2.1]
  bot_lt_top c := c.sides_mem.2.2.2
  rect_disjoint c c' h := Or.inr (Or.inr (Rect.sides_disjoint h))
  avoid r c Z hZ hc _ hp := Rect.avoid r c hZ hc
    ⟨not_lt.1 fun h => not_lt.2 hp.1 (screen_lt.2 h),
      not_lt.1 fun h => not_lt.2 hp.2 (screen_lt.2 h)⟩
  finish_below c r hr := by
    obtain ⟨h1, h2⟩ := c.finish_below r hr
    have hev := r.eventually_still_finish
    rw [h1] at hev
    exact ⟨h1, hev.self_of_nhds, (EventuallyEq.deriv_eq hev).trans (deriv_const _ _),
      screen_lt.2 h2.1, screen_lt.2 h2.2⟩
  start_above c r hr := by
    obtain ⟨h1, h2⟩ := c.start_above r hr
    have hev := r.eventually_still_start
    rw [h1] at hev
    exact ⟨h1, hev.self_of_nhds, (EventuallyEq.deriv_eq hev).trans (deriv_const _ _),
      screen_lt.2 h2.1, screen_lt.2 h2.2⟩
  below_sorted c := c.below_sorted.imp screen_lt.2
  above_sorted c := c.above_sorted.imp screen_lt.2

end DefectTQFT.FRS.SphereSketch

end
