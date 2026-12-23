/-
The sketch of two fields over their four lines.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapSketch.Models

/-!
# The sketch of two fields

Above four lines with given feet, in the order `V, U, U', V'`, the line of `U` passes in front of
that of `V` to the left; then two caps stand side by side, each in a half of the square, one with
the field of `U` and `V`, the other with that of `U'` and `V'`.

## Main definitions

* `DefectTQFT.FRS.Feet`: four places in order.
* `DefectTQFT.FRS.fieldsSketch`: the sketch.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- Four places in the square in increasing order. -/
structure Feet where
  /-- The foot of `V`. -/
  v : ℝ
  /-- The foot of `U`. -/
  u : ℝ
  /-- The foot of `U'`. -/
  u' : ℝ
  /-- The foot of `V'`. -/
  v' : ℝ
  pos : 0 < v
  lt_u : v < u
  lt_u' : u < u'
  lt_v' : u' < v'
  lt_one : v' < 1

/-- The ribbons of the sketch of two fields: those of two caps. -/
abbrev FieldsRibbon : Type := Bool × CapRibbon

/-- The rectangles of the sketch of two fields: those of two caps. -/
abbrev FieldsCoupon : Type := Bool × CapCoupon

/-- Where the half of a cap begins. -/
def capHalfStart : Bool → ℝ
  | false => 0
  | true => 1 / 2

/-- The place of a first coordinate of the window of a cap in its half. -/
def capHalf (b : Bool) (x : ℝ) : ℝ :=
  capHalfStart b + capPlace x / 2

theorem capHalf_lt {b : Bool} {x x' : ℝ} : capHalf b x < capHalf b x' ↔ x < x' := by
  simp only [capHalf, capPlace]
  constructor <;> intro h <;> linarith

theorem capHalf_mem {b : Bool} {x : ℝ} (hx : x ∈ Icc (-2 : ℝ) (3 / 2)) :
    capHalf b x ∈ Ioo (0 : ℝ) 1 ∧
      (b = false → capHalf b x < 1 / 2) ∧ (b = true → 1 / 2 < capHalf b x) := by
  obtain ⟨h1, h2⟩ := hx
  cases b <;> simp only [capHalf, capHalfStart, capPlace] <;>
    refine ⟨⟨by linarith, by linarith⟩, fun h => ?_, fun h => ?_⟩ <;>
    first | simp at h | linarith

namespace FieldsRibbon

/-- How far the foot of a ribbon is from its place in the cap. -/
def shift (F : Feet) : FieldsRibbon → ℝ
  | (false, .left) => F.u - 1 / 12
  | (false, .right) => F.v - 5 / 48
  | (true, .left) => F.u' - 7 / 12
  | (true, .right) => F.v' - 29 / 48
  | _ => 0

/-- The place in the square. -/
def place (F : Feet) (r : FieldsRibbon) (y : ℝ) : ℝ :=
  capHalf r.1 (r.2.place y) + shift F r * (1 - smoothStep (-2) (-1) y)

/-- The depth: the line of `U` comes towards the viewer while it moves. -/
def depth : FieldsRibbon → ℝ → ℝ
  | (false, .left) => fun y => 1 / 2 + moveLift (-2) (-1) y
  | r => r.2.depth

/-- The heights at which the ribbon starts and ends. -/
def levels : FieldsRibbon → ℝ × ℝ
  | (_, .left) => (-4, 3)
  | (_, .right) => (-4, 3)
  | r => r.2.levels

theorem contDiff_place (F : Feet) (r : FieldsRibbon) : ContDiff ℝ ∞ (r.place F) :=
  (contDiff_const.add ((((r.2.contDiff_place).add contDiff_const).div_const _).div_const _)).add
    (contDiff_const.mul (contDiff_const.sub (contDiff_smoothStep _ _)))

theorem contDiff_depth (r : FieldsRibbon) : ContDiff ℝ ∞ r.depth := by
  obtain ⟨b, r⟩ := r
  cases b <;> cases r <;> simp only [depth] <;> first
    | exact contDiff_const.add (contDiff_moveLift _ _)
    | exact CapRibbon.contDiff_depth _

theorem depth_mem (r : FieldsRibbon) (y : ℝ) : r.depth y ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨b, r⟩ := r
  obtain ⟨h1, h2⟩ := moveLift_mem (-2) (-1) y
  obtain ⟨h3, h4⟩ := moveLift_mem 2 (5 / 2) y
  cases b <;> cases r <;> simp only [depth, CapRibbon.depth] <;> constructor <;> linarith

theorem levels_eq (r : FieldsRibbon) :
    r.levels.2 = r.2.levels.2 ∧ (r.levels.1 = r.2.levels.1 ∨ r.levels.1 = -4 ∧ r.2.levels.1 = 0) :=
  by
  obtain ⟨b, r⟩ := r
  cases r <;> simp [levels, CapRibbon.levels]

/-- Above the crossing at the bottom the ribbons are those of the caps. -/
theorem of_ge (F : Feet) (r : FieldsRibbon) {y : ℝ} (hy : -1 ≤ y) :
    r.place F y = capHalf r.1 (r.2.place y) ∧ r.depth y = r.2.depth y := by
  refine ⟨by simp [place, smoothStep_of_ge (show (-2 : ℝ) < -1 by norm_num) hy], ?_⟩
  obtain ⟨b, r⟩ := r
  cases b <;> cases r <;> first
    | rfl
    | simp [depth, CapRibbon.depth, moveLift, smoothStep_of_ge (show (-2 : ℝ) < -1 by norm_num) hy]

/-- Above the crossing the ribbons are near those of the caps as well. -/
theorem eventually_of_gt (F : Feet) (r : FieldsRibbon) {y : ℝ} (hy : -1 < y) :
    (r.place F =ᶠ[𝓝 y] fun h => capHalf r.1 (r.2.place h)) ∧ r.depth =ᶠ[𝓝 y] r.2.depth :=
  ⟨mem_of_superset (Ioi_mem_nhds hy) fun _ hz => (r.of_ge F (le_of_lt hz)).1,
    mem_of_superset (Ioi_mem_nhds hy) fun _ hz => (r.of_ge F (le_of_lt hz)).2⟩

/-- Below the caps stand four lines. -/
theorem of_le (F : Feet) (r : FieldsRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2)
    (h : y ≤ -1) :
    (r = (false, .right) ∧ r.place F y = F.v + (5 / 48 - F.v) * smoothStep (-2) (-1) y) ∨
    (r = (false, .left) ∧ r.place F y = F.u + (1 / 12 - F.u) * smoothStep (-2) (-1) y) ∨
    (r = (true, .left) ∧ r.place F y = F.u' + (7 / 12 - F.u') * smoothStep (-2) (-1) y) ∨
    (r = (true, .right) ∧ r.place F y = F.v' + (29 / 48 - F.v') * smoothStep (-2) (-1) y) := by
  obtain ⟨b, r⟩ := r
  cases b <;> cases r <;> simp only [levels, CapRibbon.levels, mem_Icc] at hy <;>
    first
      | (exfalso; linarith [hy.1, hy.2])
      | (simp only [place, CapRibbon.place_of_le _ (show y ≤ 2 by linarith)]
         simp [capHalf, capHalfStart, capPlace, shift, CapRibbon.ends]
         ring_nf)

/-- Below the caps the line of `U` stays left of those of `U'` and `V'`. -/
theorem left_lt (F : Feet) {y : ℝ} (hy : y ≤ -1) :
    place F (false, .left) y < place F (true, .left) y ∧
      place F (false, .left) y < place F (true, .right) y := by
  have h0 := smoothStep_nonneg (-2) (-1) y
  have h1 := smoothStep_le_one (-2) (-1) y
  have := F.lt_u'
  have := F.lt_v'
  simp only [place, CapRibbon.place_of_le _ (show y ≤ 2 by linarith), shift, capHalf, capHalfStart,
    capPlace, CapRibbon.ends]
  rcases h0.eq_or_lt with e | e
  · constructor <;> rw [← e] <;> linarith
  · constructor <;> nlinarith

/-- Where the lines of `U` and `V` meet, that of `U` is in front. -/
theorem left_over_right (F : Feet) {y : ℝ} (hy : y ≤ -1)
    (h : place F (false, .left) y = place F (false, .right) y) :
    depth (false, .right) y < depth (false, .left) y := by
  have e1 := of_le F (false, .left) (y := y)
  set s := smoothStep (-2) (-1) y with hs
  have h0 : 0 ≤ s := smoothStep_nonneg _ _ _
  have h1 : s ≤ 1 := smoothStep_le_one _ _ _
  simp only [place, CapRibbon.place_of_le _ (show y ≤ 2 by linarith), shift, capHalf, capHalfStart,
    capPlace, CapRibbon.ends, ← hs] at h
  have hv := F.lt_u
  have hs0 : 0 < s := lt_of_le_of_ne h0 fun e => by rw [← e] at h; linarith
  have hs1 : 0 < 1 - s := sub_pos.2 (lt_of_le_of_ne h1 fun e => by rw [e] at h; linarith)
  simp only [depth, CapRibbon.depth, moveLift, ← hs]
  nlinarith [mul_pos hs0 hs1]

/-- The only ribbons which meet are those which meet in a cap, and the lines of `U` and `V`. -/
theorem apart (F : Feet) (r r' : FieldsRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2)
    (hy' : y ∈ Icc r'.levels.1 r'.levels.2) (hd : r.depth y = r'.depth y)
    (hp : r.place F y = r'.place F y) : r = r' := by
  rcases le_or_gt y (-1) with h | h
  · have h0 := smoothStep_nonneg (-2) (-1) y
    have h1 := smoothStep_le_one (-2) (-1) y
    have := F.lt_u
    have := F.lt_u'
    have := F.lt_v'
    have key : ∀ {a a' b b' : ℝ}, a < b → a' < b' → a + (a' - a) * smoothStep (-2) (-1) y <
        b + (b' - b) * smoothStep (-2) (-1) y := fun {a a' b b'} hab hab' => by
      rcases h0.eq_or_lt with e | e
      · rw [← e]; linarith
      · nlinarith [mul_lt_mul_of_pos_left hab' e,
          mul_le_mul_of_nonneg_left hab.le (sub_nonneg.2 h1)]
    rcases r.of_le F hy h with ⟨e, p⟩ | ⟨e, p⟩ | ⟨e, p⟩ | ⟨e, p⟩ <;>
      rcases r'.of_le F hy' h with ⟨e', p'⟩ | ⟨e', p'⟩ | ⟨e', p'⟩ | ⟨e', p'⟩ <;>
      subst e e' <;> first
        | rfl
        | exact absurd hd (left_over_right F h hp).ne'
        | exact absurd hd (left_over_right F h hp.symm).ne
        | (exfalso; rw [p, p'] at hp; first
            | exact (key (by linarith) (by norm_num)).ne hp
            | exact (key (by linarith) (by norm_num)).ne' hp)
  · obtain ⟨e1, e2⟩ := r.of_ge F h.le
    obtain ⟨e1', e2'⟩ := r'.of_ge F h.le
    rw [e1, e1'] at hp
    rw [e2, e2'] at hd
    obtain ⟨b, r⟩ := r
    obtain ⟨b', r'⟩ := r'
    have m := capHalf_mem (b := b) (r.place_bounds y)
    have m' := capHalf_mem (b := b') (r'.place_bounds y)
    by_cases hb : b = b'
    · subst hb
      have hcap : ∀ r : CapRibbon, y ∈ Icc (levels (b, r)).1 (levels (b, r)).2 → 0 ≤ y →
          y ∈ Icc r.levels.1 r.levels.2 := fun r h' hy0 => by
        obtain ⟨a, c⟩ := levels_eq (b, r)
        refine ⟨?_, a ▸ h'.2⟩
        rcases c with c | ⟨-, c⟩
        · exact c ▸ h'.1
        · exact c.le.trans hy0
      rcases lt_or_ge y 0 with h' | h'
      · refine Prod.ext rfl ?_
        have f1 := r.place_of_le (show y ≤ 2 by linarith)
        have f2 := r'.place_of_le (show y ≤ 2 by linarith)
        simp only [capHalf, capPlace, f1, f2] at hp
        cases r <;> cases r' <;> simp only [levels, CapRibbon.levels, mem_Icc] at hy hy' <;>
          first
            | rfl
            | (exfalso; linarith [hy.1, hy'.1])
            | (exfalso; simp only [CapRibbon.ends] at hp; linarith)
      · exact Prod.ext rfl (r.apart r' (hcap r hy h') (hcap r' hy' h') hd
          (capPlace_inj.1 (by simp only [capHalf] at hp; linarith)))
    · exfalso
      cases b <;> cases b' <;> first
        | exact hb rfl
        | linarith [m.2.1 rfl, m'.2.2 rfl]
        | linarith [m.2.2 rfl, m'.2.1 rfl]

/-- The ribbons stay in the square. -/
theorem place_mem (F : Feet) (r : FieldsRibbon) {y : ℝ} (hy : y ∈ Icc r.levels.1 r.levels.2) :
    r.place F y ∈ Ioo (0 : ℝ) 1 := by
  rcases le_or_gt y (-1) with h | h
  · have h0 := smoothStep_nonneg (-2) (-1) y
    have h1 := smoothStep_le_one (-2) (-1) y
    have := F.pos
    have := F.lt_u
    have := F.lt_u'
    have := F.lt_v'
    have := F.lt_one
    rcases r.of_le F hy h with ⟨-, p⟩ | ⟨-, p⟩ | ⟨-, p⟩ | ⟨-, p⟩ <;> rw [p] <;>
      constructor <;> nlinarith
  · rw [(r.of_ge F h.le).1]
    exact (capHalf_mem (r.2.place_bounds y)).1

end FieldsRibbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [FrobeniusObj A]
  {U V U' V' : C}

/-- The colour of a ribbon of two fields. -/
def fieldsColour (U V U' V' : C) : FieldsRibbon → C
  | (false, .left) => U
  | (false, .right) => V
  | (true, .left) => U'
  | (true, .right) => V'
  | _ => A

/-- The morphisms of the rectangles of two fields. -/
def fieldsMorph (f : (U ⊗ A) ⊗ V ⟶ A) (g : (U' ⊗ A) ⊗ V' ⟶ A) : ∀ c : FieldsCoupon,
    tensorList ((c.2.below.map fun r => (c.1, r)).map (fieldsColour A U V U' V')) ⟶
      tensorList ((c.2.above.map fun r => (c.1, r)).map (fieldsColour A U V U' V'))
  | (false, .pair) => FrobeniusNetwork.copairing A
  | (false, .field) => (α_ U A V).inv ≫ f
  | (false, .fan) => FrobeniusNetwork.fan A 2
  | (false, .edgeLeft) => FrobeniusNetwork.pairing A
  | (false, .edgeRight) => FrobeniusNetwork.pairing A
  | (true, .pair) => FrobeniusNetwork.copairing A
  | (true, .field) => (α_ U' A V').inv ≫ g
  | (true, .fan) => FrobeniusNetwork.fan A 2
  | (true, .edgeLeft) => FrobeniusNetwork.pairing A
  | (true, .edgeRight) => FrobeniusNetwork.pairing A

theorem rect_bot_gt (c : CapCoupon) : -1 < c.rect.2.1 ∧ -1 < c.rect.2.2 := by
  cases c <;> simp only [CapCoupon.rect] <;> norm_num

/-- **The sketch of two fields over their four lines.** -/
def fieldsSketch (F : Feet) (f : (U ⊗ A) ⊗ V ⟶ A) (g : (U' ⊗ A) ⊗ V' ⟶ A) : GraphSketch C where
  Ribbon := FieldsRibbon
  Coupon := FieldsCoupon
  path r := r.place F
  depth r := r.depth
  start r := r.levels.1
  finish r := r.levels.2
  colour := fieldsColour A U V U' V'
  left c := capHalf c.1 c.2.rect.1.1
  right c := capHalf c.1 c.2.rect.1.2
  bot c := c.2.rect.2.1
  top c := c.2.rect.2.2
  below c := c.2.below.map fun r => (c.1, r)
  above c := c.2.above.map fun r => (c.1, r)
  morph := fieldsMorph A f g
  contDiff_path r := r.contDiff_place F
  contDiff_depth r := r.contDiff_depth
  start_lt_finish r := by
    obtain ⟨b, r⟩ := r
    cases r <;> simp only [FieldsRibbon.levels, CapRibbon.levels] <;> norm_num
  point_mem r y hy := ⟨r.depth_mem y, r.place_mem F hy⟩
  apart r r' y hy hy' hd hp := r.apart F r' hy hy' hd hp
  left_pos c := by
    simp only [capHalf, capHalfStart, capPlace]
    cases c.1 <;> simp only <;> linarith [c.2.rect_bounds.1]
  left_lt_right c := capHalf_lt.2 c.2.rect_bounds.2.1
  right_lt_one c := by
    simp only [capHalf, capHalfStart, capPlace]
    cases c.1 <;> simp only <;> linarith [c.2.rect_bounds.2.2.1]
  bot_lt_top c := c.2.rect_bounds.2.2.2
  rect_disjoint := by
    rintro ⟨b, c⟩ ⟨b', c'⟩ h
    have h1 := c.rect_bounds
    have h2 := c'.rect_bounds
    by_cases hb : b = b'
    · subst hb
      simp only [capHalf_lt]
      exact CapCoupon.rect_disjoint fun e => h (by rw [e])
    · cases b <;> cases b' <;> first
        | exact absurd rfl hb
        | (left; simp only [capHalf, capHalfStart, capPlace]; linarith)
        | (right; left; simp only [capHalf, capHalfStart, capPlace]; linarith)
  avoid := by
    rintro ⟨b, r⟩ ⟨b', c⟩ y hy hc _ hp
    have hy1 : -1 ≤ y := le_trans (rect_bot_gt c).1.le hc.1
    have e := (FieldsRibbon.of_ge F (b, r) hy1).1
    change FieldsRibbon.place F (b, r) y ∈
      Icc (capHalf b' c.rect.1.1) (capHalf b' c.rect.1.2) at hp
    rw [e] at hp
    have m := capHalf_mem (b := b) (r.place_bounds y)
    have h1 := c.rect_bounds
    obtain ⟨p1, p2⟩ := hp
    by_cases hb : b = b'
    · subst hb
      have hy0 : (1 : ℝ) / 4 ≤ y := le_trans (by cases c <;> norm_num [CapCoupon.rect]) hc.1
      have hyr : y ∈ Icc r.levels.1 r.levels.2 := by
        obtain ⟨a, d⟩ := FieldsRibbon.levels_eq (b, r)
        refine ⟨?_, a ▸ hy.2⟩
        rcases d with d | ⟨-, d⟩
        · exact d ▸ hy.1
        · exact d.le.trans (le_trans (by norm_num) hy0)
      simp only [capHalf, capPlace] at p1 p2
      rcases c.avoid r hyr hc ⟨by linarith, by linarith⟩ with ⟨hm, hh⟩ | ⟨hm, hh⟩
      · exact Or.inl ⟨List.mem_map.2 ⟨r, hm, rfl⟩, hh.trans (FieldsRibbon.levels_eq (b, r)).1.symm⟩
      · refine Or.inr ⟨List.mem_map.2 ⟨r, hm, rfl⟩, ?_⟩
        rcases (FieldsRibbon.levels_eq (b, r)).2 with d | ⟨-, d⟩
        · exact hh.trans d.symm
        · exact absurd (hh.trans d) (ne_of_gt (lt_of_lt_of_le (by norm_num) hy0))
    · exfalso
      simp only [capHalf, capHalfStart, capPlace] at p1 p2 m
      cases b <;> cases b' <;> first
        | exact hb rfl
        | (simp only at p1 p2 m; linarith [m.2.1 trivial])
        | (simp only at p1 p2 m; linarith [m.2.2 trivial])
  finish_below := by
    rintro ⟨b, c⟩ r hr₀
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr₀
    obtain ⟨h1, h2, h3, h4⟩ := c.finish_below r hr
    obtain ⟨e1, e2⟩ := FieldsRibbon.eventually_of_gt F (b, r) (rect_bot_gt c).1
    exact ⟨(FieldsRibbon.levels_eq (b, r)).1.trans h1, e2.eq_of_nhds.trans h2,
      e2.deriv_eq.trans h3, e1.eq_of_nhds.symm ▸ ⟨capHalf_lt.2 h4.1, capHalf_lt.2 h4.2⟩⟩
  start_above := by
    rintro ⟨b, c⟩ r hr₀
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr₀
    obtain ⟨h1, h2, h3, h4⟩ := c.start_above r hr
    obtain ⟨e1, e2⟩ := FieldsRibbon.eventually_of_gt F (b, r) (rect_bot_gt c).2
    refine ⟨?_, e2.eq_of_nhds.trans h2, e2.deriv_eq.trans h3,
      e1.eq_of_nhds.symm ▸ ⟨capHalf_lt.2 h4.1, capHalf_lt.2 h4.2⟩⟩
    change r ∈ c.above at hr
    cases c <;> cases r <;> first
      | exact h1
      | exact absurd hr (by decide)
  below_sorted := by
    rintro ⟨b, c⟩
    rw [List.pairwise_map]
    refine ((capSketch A f).below_sorted c).imp fun h => ?_
    rw [(FieldsRibbon.of_ge F _ (rect_bot_gt c).1.le).1,
      (FieldsRibbon.of_ge F _ (rect_bot_gt c).1.le).1]
    exact capHalf_lt.2 (capPlace_lt.1 h)
  above_sorted := by
    rintro ⟨b, c⟩
    rw [List.pairwise_map]
    refine ((capSketch A f).above_sorted c).imp fun h => ?_
    rw [(FieldsRibbon.of_ge F _ (rect_bot_gt c).2.le).1,
      (FieldsRibbon.of_ge F _ (rect_bot_gt c).2.le).1]
    exact capHalf_lt.2 (capPlace_lt.1 h)

end DefectTQFT.FRS

end
