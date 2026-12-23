/-
Sketches with straight ribbons.
-/
import Canon.Lemmas.DefectTQFT.FRS.Sketch.CouponSlab
import Canon.Lemmas.DefectTQFT.FRS.Sketch.Figure

/-!
# Sketches with straight ribbons

In these sketches every ribbon stands at one place in the plane of the centres and carries one
colour, so all conditions on cuts and windows are comparisons of places and heights.

## Main definitions

* `FieldTheoryResults.RTDefect.StraightData`: the places and heights.
* `FieldTheoryResults.RTDefect.StraightData.sketch`: the sketch.

This file is a lemma library.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB DefectTQFT.FRS
open scoped ContDiff Topology

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C}

/-- Places and heights of straight ribbons of colour `A` between upright rectangles. -/
structure StraightData (A : C) where
  /-- The ribbons. -/
  Ribbon : Type
  /-- The rectangles. -/
  Coupon : Type
  [fintypeRibbon : Fintype Ribbon]
  [fintypeCoupon : Fintype Coupon]
  /-- The place of a ribbon. -/
  place : Ribbon → ℝ
  /-- The heights at which a ribbon starts and ends. -/
  levels : Ribbon → ℝ × ℝ
  /-- The sides and the bases of a rectangle. -/
  rect : Coupon → (ℝ × ℝ) × (ℝ × ℝ)
  /-- The ribbons entering a rectangle. -/
  below : Coupon → List Ribbon
  /-- The ribbons leaving it. -/
  above : Coupon → List Ribbon
  /-- Its morphism. -/
  morph : ∀ c, tensorList ((below c).map fun _ => A) ⟶ tensorList ((above c).map fun _ => A)
  place_mem : ∀ r, place r ∈ Ioo (0 : ℝ) 1
  place_injective : Function.Injective place
  levels_lt : ∀ r, (levels r).1 < (levels r).2
  rect_mem : ∀ c, 0 < (rect c).1.1 ∧ (rect c).1.1 < (rect c).1.2 ∧ (rect c).1.2 < 1 ∧
    (rect c).2.1 < (rect c).2.2
  rect_disjoint : ∀ c c', c ≠ c' → (rect c).1.2 < (rect c').1.1 ∨ (rect c').1.2 < (rect c).1.1 ∨
    (rect c).2.2 < (rect c').2.1 ∨ (rect c').2.2 < (rect c).2.1
  below_end : ∀ c, ∀ r ∈ below c,
    (levels r).2 = (rect c).2.1 ∧ place r ∈ Ioo (rect c).1.1 (rect c).1.2
  above_end : ∀ c, ∀ r ∈ above c,
    (levels r).1 = (rect c).2.2 ∧ place r ∈ Ioo (rect c).1.1 (rect c).1.2
  apart : ∀ r c, r ∈ below c ∨ r ∈ above c ∨ place r < (rect c).1.1 ∨ (rect c).1.2 < place r ∨
    (levels r).2 < (rect c).2.1 ∨ (rect c).2.2 < (levels r).1
  below_sorted : ∀ c, (below c).Pairwise fun r r' => place r < place r'
  above_sorted : ∀ c, (above c).Pairwise fun r r' => place r < place r'

instance StraightData.instFintypeRibbon (T : StraightData A) : Fintype T.Ribbon :=
  T.fintypeRibbon

instance StraightData.instFintypeCoupon (T : StraightData A) : Fintype T.Coupon :=
  T.fintypeCoupon

namespace StraightData

variable (T : StraightData A)

/-- The sketch of straight ribbons. -/
abbrev sketch : GraphSketch C where
  Ribbon := T.Ribbon
  Coupon := T.Coupon
  path r _ := T.place r
  depth _ _ := 1 / 2
  start r := (T.levels r).1
  finish r := (T.levels r).2
  colour _ := A
  left c := (T.rect c).1.1
  right c := (T.rect c).1.2
  bot c := (T.rect c).2.1
  top c := (T.rect c).2.2
  below := T.below
  above := T.above
  morph := T.morph
  contDiff_path _ := contDiff_const
  contDiff_depth _ := contDiff_const
  start_lt_finish := T.levels_lt
  point_mem r _ _ := ⟨⟨by norm_num, by norm_num⟩, T.place_mem r⟩
  apart _ _ _ _ _ _ h := T.place_injective h
  left_pos c := (T.rect_mem c).1
  left_lt_right c := (T.rect_mem c).2.1
  right_lt_one c := (T.rect_mem c).2.2.1
  bot_lt_top c := (T.rect_mem c).2.2.2
  rect_disjoint := T.rect_disjoint
  avoid r c h hr hc _ hp := by
    rcases T.apart r c with hm | hm | hm | hm | hm | hm
    · exact Or.inl ⟨hm, le_antisymm hr.2 ((T.below_end c r hm).1 ▸ hc.1)⟩
    · exact Or.inr ⟨hm, le_antisymm ((T.above_end c r hm).1 ▸ hc.2) hr.1⟩
    all_goals exfalso
    · linarith [hp.1]
    · linarith [hp.2]
    · linarith [hr.2, hc.1]
    · linarith [hr.1, hc.2]
  finish_below c r hr := ⟨(T.below_end c r hr).1, rfl, by simp, (T.below_end c r hr).2⟩
  start_above c r hr := ⟨(T.above_end c r hr).1, rfl, by simp, (T.above_end c r hr).2⟩
  below_sorted := T.below_sorted
  above_sorted := T.above_sorted

/-- A height at which no rectangle and no end lies is a cut. -/
theorem isCut {a : ℝ} (hr : ∀ r, (T.levels r).1 ≠ a ∧ (T.levels r).2 ≠ a)
    (hc : ∀ c, a < (T.rect c).2.1 ∨ (T.rect c).2.2 < a) : T.sketch.IsCut a where
  ends := hr
  rects c h := by
    rcases hc c with h' | h'
    · exact h'.not_ge h.1
    · exact h'.not_ge h.2
  vertical _ _ _ := ⟨rfl, Eventually.of_forall fun _ => ⟨rfl, rfl⟩⟩

/-- Two cuts are a window when every end between them is on a rectangle. -/
theorem isWindow {a b : ℝ} (hab : a < b) (ha : T.sketch.IsCut a) (hb : T.sketch.IsCut b)
    (h : ∀ r, (((T.levels r).1 ≤ a ∨ b ≤ (T.levels r).1) ∨ ∃ c, r ∈ T.above c) ∧
      (((T.levels r).2 ≤ a ∨ b ≤ (T.levels r).2) ∨ ∃ c, r ∈ T.below c)) :
    T.sketch.IsWindow a b where
  lt := hab
  low := ha
  high := hb
  attached_start r h1 h2 :=
    (h r).1.resolve_left (not_or.2 ⟨not_le.2 h1, not_le.2 h2⟩)
  attached_finish r h1 h2 :=
    (h r).2.resolve_left (not_or.2 ⟨not_le.2 h1, not_le.2 h2⟩)

/-- An interval without ends is still. -/
theorem isStill {lo hi : ℝ} (h : ∀ r, (T.levels r).2 ≤ lo ∨ hi ≤ (T.levels r).1 ∨
    ((T.levels r).1 ≤ lo ∧ hi ≤ (T.levels r).2)) : T.sketch.IsStill lo hi := by
  intro r t ht htm
  rcases h r with h' | h' | ⟨h1, h2⟩
  · exact absurd htm.1 (not_lt.2 (ht.2.trans h'))
  · exact absurd htm.2 (not_lt.2 (h'.trans ht.1))
  · exact ⟨h1, h2, fun _ _ => ⟨rfl, rfl⟩⟩

/-- A window with one rectangle. -/
theorem isCouponSlab {a b : ℝ} {c : T.Coupon} {lefts rights : List T.Ribbon}
    (hc : a < (T.rect c).2.1 ∧ (T.rect c).2.2 < b)
    (only : ∀ c', c' = c ∨ (T.rect c').2.1 ≤ a ∨ b ≤ (T.rect c').2.2)
    (hne : T.below c ≠ [] ∨ T.above c ≠ [])
    (hall : ∀ r, r ∈ lefts ++ T.below c ++ rights ++ T.above c ∨
      b ≤ (T.levels r).1 ∨ (T.levels r).2 ≤ a)
    (hpass : ∀ r ∈ lefts ++ rights, (T.levels r).1 < a ∧ b < (T.levels r).2)
    (hleft : lefts.Pairwise (fun r r' => T.place r < T.place r') ∧
      ∀ r ∈ lefts, T.place r < (T.rect c).1.1)
    (hright : rights.Pairwise (fun r r' => T.place r < T.place r') ∧
      ∀ r ∈ rights, (T.rect c).1.2 < T.place r) :
    T.sketch.IsCouponSlab a b c lefts rights where
  coupon_mem := hc
  only c' h1 h2 := (only c').resolve_right (not_or.2 ⟨not_le.2 h1, not_le.2 h2⟩)
  legs_ne := hne
  mem_all r h1 h2 := (hall r).resolve_right (not_or.2 ⟨not_le.2 h1, not_le.2 h2⟩)
  through := hpass
  planar _ _ _ _ := rfl
  left_sorted := hleft.1
  right_sorted := hright.1
  left_lt := hleft.2
  right_lt := hright.2

/-- The points of a cut. -/
theorem row_pts {a : ℝ} (ha : T.sketch.IsCut a) :
    (T.sketch.row a ha).pts = (fun r => ((1 / 2, T.place r), (1, 0), A, true)) ''
      {r | (T.levels r).1 < a ∧ a < (T.levels r).2} := by
  ext z
  constructor
  · rintro ⟨⟨r, hr⟩, rfl⟩
    exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, rfl⟩

end StraightData

/-- The squares of the diagram of a window of a sketch rise in the plane of the centres. -/
theorem plaque_diagram_upright [RightRigidCategory C] (S : GraphSketch C) {a b : ℝ}
    (h : S.IsWindow a b) (c : Fin (S.diagram h).graph.coupons) (q : ℝ × ℝ) :
    ((S.diagram h).plaque c q).1 = 1 / 2 ∧
      ∃ s : ℝ, 0 < s ∧ fderiv ℝ ((S.diagram h).plaque c) q (0, 1) = (0, 0, s) := by
  set k := ((S.couponNo a b).symm c).1
  have hd : HasFDerivAt ((S.diagram h).plaque c)
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (((S.right k - S.left k) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((S.top k - S.bot k) * (b - a)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
    refine (hasFDerivAt_const ((1 : ℝ) / 2) q).prodMk ((?_ : HasFDerivAt
      (fun p : ℝ × ℝ => S.left k + (S.right k - S.left k) * p.1) _ q).prodMk (?_ : HasFDerivAt
      (fun p : ℝ × ℝ => (S.bot k + (S.top k - S.bot k) * p.2 - a) / (b - a)) _ q))
    · exact (hasFDerivAt_fst.const_mul _).const_add _
    · refine ((((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul
        (S.top k - S.bot k)).const_add (S.bot k)).sub_const a).mul_const (b - a)⁻¹ |>.congr_fderiv ?_
      ext <;> simp [mul_comm]
  refine ⟨rfl, (S.top k - S.bot k) * (b - a)⁻¹,
    mul_pos (sub_pos.2 (S.bot_lt_top k)) (inv_pos.2 (sub_pos.2 h.lt)), ?_⟩
  rw [hd.fderiv]
  simp

end FieldTheoryResults.RTDefect

end
