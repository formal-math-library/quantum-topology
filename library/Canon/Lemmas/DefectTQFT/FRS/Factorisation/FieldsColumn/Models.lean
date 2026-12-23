/-
The curves of the column of two fields.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsSketch.Value
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.FieldsSketch.Valley

/-!
# The column of two fields

The valley and the sketch of two fields fit on each other in one column: the lines of the valley
go on as those of the sketch.  The height `y` runs from `-11` to `7`, so that the valley takes the
heights up to `-3` and the sketch those above.

## Main definitions

* `DefectTQFT.FRS.FieldsColumn.height`, `DefectTQFT.FRS.FieldsColumn.pos`: a ribbon as a curve.
* `DefectTQFT.FRS.FieldsColumn.rect`, `DefectTQFT.FRS.FieldsColumn.legs`: the coupons.

## Main results

* `DefectTQFT.FRS.FieldsColumn.exists_low`, `DefectTQFT.FRS.FieldsColumn.of_high`: below the level
  `-3` the curves are those of the valley and above it those of the sketch.
* `DefectTQFT.FRS.FieldsColumn.injective`, `DefectTQFT.FRS.FieldsColumn.avoid`: they meet only
  where they are attached.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS.FieldsColumn

/-- The heights at which a ribbon starts and ends, the turning line apart. -/
def span : FieldsRibbon → ℝ × ℝ
  | (false, .left) => (-6, 3)
  | (false, .right) => (-11, 3)
  | (true, .right) => (-11, 3)
  | (_, .exit) => (21 / 4, 7)
  | r => r.levels

/-- The height of a ribbon at a time; the line of `U'` turns. -/
def height : FieldsRibbon → ℝ → ℝ
  | (true, .left) => fun s => quadHeight (-7) (-15) 25 s
  | r => fun s => (span r).1 + ((span r).2 - (span r).1) * s

/-- How far the line of `U'` is left of its foot. -/
def turn (F : Feet) : FieldsRibbon → ℝ → ℝ
  | (true, .left) => fun s => (F.u' - F.u) * (1 - smoothStep (1 / 12) (7 / 12) (5 / 4 * s))
  | _ => fun _ => 0

/-- The place of a ribbon at a time. -/
def pos (F : Feet) (r : FieldsRibbon) (s : ℝ) : ℝ :=
  r.place F (height r s) - turn F r s

/-- The point of a ribbon at a time, the height before it is stretched to the cube. -/
def point (F : Feet) (r : FieldsRibbon) (s : ℝ) : ℝ × ℝ × ℝ :=
  (r.depth (height r s), pos F r s, (height r s + 11) / 18)

/-- The ribbon of the sketch on which a line of the valley goes on. -/
def track : Fin 4 → FieldsRibbon :=
  ![(false, .right), (false, .left), (true, .left), (true, .right)]

/-- The time of the valley at a time of the column. -/
def rate : Fin 4 → ℝ :=
  ![7 / 4, 3, 5 / 4, 7 / 4]

theorem track_cases (r : FieldsRibbon) :
    (∃ k, track k = r) ∨ r ≠ (true, .left) ∧ 0 < (span r).1 := by
  obtain ⟨b, r⟩ := r
  cases b <;> cases r <;> first
    | exact Or.inl ⟨0, rfl⟩
    | exact Or.inl ⟨1, rfl⟩
    | exact Or.inl ⟨2, rfl⟩
    | exact Or.inl ⟨3, rfl⟩
    | exact Or.inr ⟨by simp, by norm_num [span, FieldsRibbon.levels, CapRibbon.levels]⟩

theorem height_of_ne {r : FieldsRibbon} (h : r ≠ (true, .left)) (s : ℝ) :
    height r s = (span r).1 + ((span r).2 - (span r).1) * s := by
  obtain ⟨b, r⟩ := r
  cases b <;> cases r <;> first
    | rfl
    | exact absurd rfl h

theorem turn_of_ne (F : Feet) {r : FieldsRibbon} (h : r ≠ (true, .left)) (s : ℝ) :
    turn F r s = 0 := by
  obtain ⟨b, r⟩ := r
  cases b <;> cases r <;> first
    | rfl
    | exact absurd rfl h

theorem span_lt (r : FieldsRibbon) : (span r).1 < (span r).2 := by
  obtain ⟨b, r⟩ := r
  cases b <;> cases r <;> norm_num [span, FieldsRibbon.levels, CapRibbon.levels]

theorem rate_pos (k : Fin 4) : 0 < rate k := by
  fin_cases k <;> norm_num [rate]

/-- The height of a line in the units of the valley. -/
theorem height_track (k : Fin 4) (s : ℝ) :
    5 * (height (track k) s + 11) = valleyHeight k (rate k * s) := by
  fin_cases k <;> simp [track, rate, height, span, valleyHeight, quadHeight] <;> ring

/-- A line is low while the time of the valley runs. -/
theorem height_track_le_iff (k : Fin 4) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    height (track k) s ≤ -3 ↔ rate k * s ≤ 1 := by
  obtain ⟨h0, h1⟩ := hs
  fin_cases k <;> simp [track, rate, height, span, quadHeight]
  all_goals try constructor <;> intro h <;> linarith
  constructor <;> intro h <;> nlinarith

/-- Below the moves a line of the column is a line of the valley. -/
theorem pos_track (F : Feet) (k : Fin 4) {s : ℝ} (h : height (track k) s ≤ -2) :
    (track k).depth (height (track k) s) = 1 / 2 ∧
      40 * pos F (track k) s = valleyAcross F k (rate k * s) := by
  have e := smoothStep_of_le (show (-2 : ℝ) < -1 by norm_num) h
  have e' : ∀ r : CapRibbon, r.place (height (track k) s) = r.ends.1 :=
    fun r => r.place_of_le (by linarith)
  refine ⟨?_, ?_⟩
  · fin_cases k <;> simp [track] at h e ⊢ <;>
      simp [FieldsRibbon.depth, CapRibbon.depth, moveLift, e]
  · fin_cases k <;> simp [track] at h e e' ⊢ <;>
      simp [pos, turn, rate, valleyAcross, FieldsRibbon.place, FieldsRibbon.shift, e, e', capHalf,
        capHalfStart, capPlace, CapRibbon.ends] <;> ring

/-- Every time at a low height is a time of the valley. -/
theorem exists_low (F : Feet) {r : FieldsRibbon} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : height r s ≤ -3) :
    ∃ k, track k = r ∧ rate k * s ∈ Icc (0 : ℝ) 1 ∧ r.depth (height r s) = 1 / 2 ∧
      40 * pos F r s = valleyAcross F k (rate k * s) ∧
      5 * (height r s + 11) = valleyHeight k (rate k * s) := by
  rcases track_cases r with ⟨k, rfl⟩ | ⟨hne, hp⟩
  · obtain ⟨e1, e2⟩ := pos_track F k (show height (track k) s ≤ -2 by linarith)
    exact ⟨k, rfl, ⟨mul_nonneg (rate_pos k).le hs.1, (height_track_le_iff k hs).1 h⟩, e1, e2,
      height_track k s⟩
  · exfalso
    rw [height_of_ne hne] at h
    nlinarith [mul_nonneg (sub_nonneg.2 (span_lt r).le) hs.1]

/-- The turning line is at a high height only after its turn. -/
theorem turn_eq_zero (F : Feet) {s : ℝ} (hs : 0 ≤ s)
    (h : -3 ≤ height (true, .left) s) : 4 / 5 ≤ s ∧ turn F (true, .left) s = 0 := by
  simp only [height, quadHeight] at h
  have h45 : 4 / 5 ≤ s := by
    by_contra hlt
    nlinarith [mul_pos (sub_pos.2 (not_le.1 hlt)) (show 0 < 5 * s + 1 by linarith)]
  refine ⟨h45, ?_⟩
  show (F.u' - F.u) * (1 - smoothStep (1 / 12) (7 / 12) (5 / 4 * s)) = 0
  rw [smoothStep_of_ge (by norm_num) (by linarith)]
  ring

/-- Above the level a ribbon is one of the sketch. -/
theorem of_high (F : Feet) {r : FieldsRibbon} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : -3 ≤ height r s) :
    pos F r s = r.place F (height r s) ∧ height r s ∈ Icc r.levels.1 r.levels.2 := by
  obtain ⟨h0, h1⟩ := hs
  by_cases hr : r = (true, .left)
  · subst hr
    refine ⟨by rw [pos, (turn_eq_zero F h0 h).2, sub_zero], ?_, ?_⟩
    · exact le_trans (by norm_num [FieldsRibbon.levels]) h
    · simp only [FieldsRibbon.levels, height, quadHeight]
      nlinarith
  · refine ⟨by rw [pos, turn_of_ne F hr, sub_zero], ?_⟩
    rw [height_of_ne hr] at h ⊢
    obtain ⟨b, r⟩ := r
    cases b <;> cases r <;>
      simp only [span, FieldsRibbon.levels, CapRibbon.levels, mem_Icc] at h ⊢ <;>
      constructor <;> linarith

/-- The height rises, but on the line of `U'` before its turn. -/
theorem deriv_height (r : FieldsRibbon) (s : ℝ) :
    deriv (height r) s =
      if r = (true, .left) then 50 * s - 15 else (span r).2 - (span r).1 := by
  split_ifs with hr
  · subst hr
    show deriv (quadHeight (-7) (-15) 25) s = _
    rw [deriv_quadHeight]
    ring
  · rw [show height r = fun s => (span r).1 + ((span r).2 - (span r).1) * s from
      funext (height_of_ne hr)]
    exact (((hasDerivAt_id' s).const_mul _).const_add _).deriv.trans (mul_one _)

theorem contDiff_height (r : FieldsRibbon) : ContDiff ℝ ∞ (height r) := by
  by_cases hr : r = (true, .left)
  · subst hr
    exact contDiff_quadHeight _ _ _
  · rw [show height r = fun s => (span r).1 + ((span r).2 - (span r).1) * s from
      funext (height_of_ne hr)]
    fun_prop

theorem contDiff_turn (F : Feet) (r : FieldsRibbon) : ContDiff ℝ ∞ (turn F r) := by
  by_cases hr : r = (true, .left)
  · subst hr
    exact contDiff_const.mul (contDiff_const.sub ((contDiff_smoothStep _ _).comp
      (contDiff_const.mul contDiff_id)))
  · rw [show turn F r = fun _ => 0 from funext (turn_of_ne F hr)]
    exact contDiff_const

theorem contDiff_pos (F : Feet) (r : FieldsRibbon) : ContDiff ℝ ∞ (pos F r) :=
  ((r.contDiff_place F).comp (contDiff_height r)).sub (contDiff_turn F r)

theorem contDiff_point (F : Feet) (r : FieldsRibbon) : ContDiff ℝ ∞ (point F r) :=
  ((r.contDiff_depth).comp (contDiff_height r)).prodMk ((contDiff_pos F r).prodMk
    (((contDiff_height r).add contDiff_const).div_const _))

/-- The places stay in the square. -/
theorem pos_mem (F : Feet) (r : FieldsRibbon) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    pos F r s ∈ Ioo (0 : ℝ) 1 := by
  rcases le_or_gt (height r s) (-3) with h | h
  · obtain ⟨k, -, ht, -, e, -⟩ := exists_low F hs h
    obtain ⟨-, ⟨a3, a4⟩, -, -⟩ := valley_turn_bounds F ht
    have := F.all_mem 0
    have := F.all_mem 1
    have := F.all_mem 2
    have := F.all_mem 3
    fin_cases k <;> simp [valleyAcross, Feet.all] at * <;> constructor <;> linarith
  · obtain ⟨e, hy⟩ := of_high F hs h.le
    rw [e]
    exact r.place_mem F hy

/-- **Two points of the column differ.** -/
theorem injective (F : Feet) {r r' : FieldsRibbon} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (e : point F r s = point F r' s') : r = r' ∧ s = s' := by
  simp only [point, Prod.mk.injEq] at e
  obtain ⟨ed, ep, ey⟩ := e
  have ey' : height r s = height r' s' := by linarith
  rcases le_or_gt (height r s) (-3) with h | h
  · obtain ⟨k, rfl, ht, -, eu, ew⟩ := exists_low F hs h
    obtain ⟨k', rfl, ht', -, eu', ew'⟩ := exists_low F hs' (ey' ▸ h)
    obtain ⟨rfl, hst⟩ := valley_injective F k k' ht ht' (by rw [← eu, ← eu', ep])
      (by rw [← ew, ← ew', ey'])
    exact ⟨rfl, mul_left_cancel₀ (rate_pos k).ne' hst⟩
  · obtain ⟨e₁, hy⟩ := of_high F hs h.le
    obtain ⟨e₂, hy'⟩ := of_high F hs' (ey' ▸ h.le)
    rw [e₁, e₂, ← ey'] at ep
    rw [← ey'] at ed hy'
    obtain rfl := r.apart F r' hy hy' ed ep
    refine ⟨rfl, ?_⟩
    by_cases hr : r = (true, .left)
    · subst hr
      have a := (turn_eq_zero F hs.1 h.le).1
      have a' := (turn_eq_zero F hs'.1 (ey' ▸ h.le)).1
      simp only [height, quadHeight] at ey'
      have : (s - s') * (25 * (s + s') - 15) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by linarith))
    · rw [height_of_ne hr, height_of_ne hr] at ey'
      exact mul_left_cancel₀ (sub_ne_zero.2 (span_lt r).ne') (add_left_cancel ey')

/-- The velocity is not along the depth. -/
theorem velocity (F : Feet) (r : FieldsRibbon) (s : ℝ) (h : deriv (height r) s = 0) :
    deriv (pos F r) s ≠ 0 := by
  rw [deriv_height] at h
  split_ifs at h with hr
  swap
  · exact absurd h (sub_ne_zero.2 (span_lt r).ne')
  subst hr
  obtain rfl : s = 3 / 10 := by linarith
  have hnear : pos F (true, .left) =ᶠ[𝓝 (3 / 10)]
      fun t => valleyAcross F 2 (5 / 4 * t) / 40 := by
    have hlow : ∀ᶠ t in 𝓝 (3 / 10 : ℝ), height (track 2) t < -2 :=
      (contDiff_height _).continuous.continuousAt.eventually_lt continuousAt_const (by
        show quadHeight (-7) (-15) 25 (3 / 10) < -2
        norm_num [quadHeight])
    filter_upwards [hlow] with t ht
    rw [← show 40 * pos F (true, .left) t = valleyAcross F 2 (5 / 4 * t) from
      (pos_track F 2 ht.le).2]
    ring
  rw [hnear.deriv_eq]
  have hd : HasDerivAt (fun t => valleyAcross F 2 (5 / 4 * t) / 40)
      (deriv (valleyAcross F 2) (5 / 4 * (3 / 10)) * (5 / 4) / 40) (3 / 10) :=
    (((contDiff_valleyAcross F 2).differentiable (by simp) _).hasDerivAt.comp (3 / 10 : ℝ)
      (((hasDerivAt_id' (3 / 10 : ℝ)).const_mul (5 / 4)).congr_deriv (mul_one _))).div_const 40
  rw [hd.deriv]
  refine div_ne_zero (mul_ne_zero (valley_regular F 2 ?_) (by norm_num)) (by norm_num)
  norm_num [valleyHeight, deriv_quadHeight]

/-- The sides and bases of a coupon: that of the valley or one of the sketch. -/
def rect (F : Feet) : Option FieldsCoupon → (ℝ × ℝ) × (ℝ × ℝ)
  | none => ((F.u - valleyWidth F / 40, F.u + valleyWidth F / 40), (-7, -6))
  | some (b, c) => ((capHalf b c.rect.1.1, capHalf b c.rect.1.2), c.rect.2)

theorem rect_bounds (F : Feet) (c : Option FieldsCoupon) :
    0 < (rect F c).1.1 ∧ (rect F c).1.1 < (rect F c).1.2 ∧ (rect F c).1.2 < 1 ∧
      -11 < (rect F c).2.1 ∧ (rect F c).2.1 < (rect F c).2.2 ∧ (rect F c).2.2 < 7 := by
  obtain ⟨p, p1, p2⟩ := valleyWidth_bounds F
  have := F.pos
  have := F.lt_u'
  have := F.lt_v'
  have := F.lt_u
  have := F.lt_one
  rcases c with _ | ⟨b, c⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [rect] <;> linarith
  · obtain ⟨h1, h2, h3, h4⟩ := c.rect_bounds
    refine ⟨?_, capHalf_lt.2 h2, ?_, ?_, h4, ?_⟩
    · simp only [rect, capHalf, capHalfStart, capPlace]
      cases b <;> simp only <;> linarith
    · simp only [rect, capHalf, capHalfStart, capPlace]
      cases b <;> simp only <;> linarith
    · cases c <;> norm_num [rect, CapCoupon.rect]
    · cases c <;> norm_num [rect, CapCoupon.rect]

theorem rect_disjoint (F : Feet) {c c' : Option FieldsCoupon} (h : c ≠ c') :
    (rect F c).1.2 < (rect F c').1.1 ∨ (rect F c').1.2 < (rect F c).1.1 ∨
      (rect F c).2.2 < (rect F c').2.1 ∨ (rect F c').2.2 < (rect F c).2.1 := by
  rcases c with _ | ⟨b, c⟩ <;> rcases c' with _ | ⟨b', c'⟩
  · exact absurd rfl h
  · exact Or.inr (Or.inr (Or.inl (by
      show (-6 : ℝ) < c'.rect.2.1
      linarith [(rect_bot_gt c').1])))
  · exact Or.inr (Or.inr (Or.inr (by
      show (-6 : ℝ) < c.rect.2.1
      linarith [(rect_bot_gt c).1])))
  · have h1 := c.rect_bounds
    have h2 := c'.rect_bounds
    by_cases hb : b = b'
    · subst hb
      simp only [rect, capHalf_lt]
      exact CapCoupon.rect_disjoint fun e => h (by rw [e])
    · cases b <;> cases b' <;> first
        | exact absurd rfl hb
        | (left; simp only [rect, capHalf, capHalfStart, capPlace]; linarith)
        | (right; left; simp only [rect, capHalf, capHalfStart, capPlace]; linarith)

/-- The legs at a base of a coupon. -/
def legs : Option FieldsCoupon → Bool → List (FieldsRibbon × Bool)
  | none, true => [((false, .left), false)]
  | none, false => [((true, .left), false)]
  | some (b, c), true => c.above.map fun r => ((b, r), false)
  | some (b, c), false => c.below.map fun r => ((b, r), true)

/-- The level of a base of a coupon. -/
def base (F : Feet) (c : Option FieldsCoupon) (top : Bool) : ℝ :=
  bif top then (rect F c).2.2 else (rect F c).2.1

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **A ribbon meets a coupon where it is attached.** -/
theorem avoid (A : C) [FrobeniusObj A] {U V U' V' : C} (F : Feet) (f : (U ⊗ A) ⊗ V ⟶ A)
    (g : (U' ⊗ A) ⊗ V' ⟶ A) {r : FieldsRibbon} {c : Option FieldsCoupon} {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hd : r.depth (height r s) = 1 / 2)
    (hx : pos F r s ∈ Icc (rect F c).1.1 (rect F c).1.2)
    (hy : height r s ∈ Icc (rect F c).2.1 (rect F c).2.2) :
    ∃ e top, (r, e) ∈ legs c top ∧ s = level e ∧ height r s = base F c top := by
  rcases c with _ | ⟨b, c⟩
  · obtain ⟨y1, y2⟩ := hy
    simp only [rect] at y1 y2 hx
    obtain ⟨k, rfl, ht, -, eu, ew⟩ := exists_low F hs (by linarith)
    obtain ⟨e, top, hmem, ht', hw⟩ := valley_avoids F k 0 ht
      (by rw [← eu, mem_Icc]; simp only [valleyBox]; constructor <;> linarith [hx.1, hx.2])
      (by rw [← ew, mem_Icc]; simp only [valleyBox]; constructor <;> linarith)
    have key : ∀ (k : Fin 4) e top, (k, e) ∈ valleyLegs 0 top →
        e = false ∧ ((track k, e) ∈ legs none top) := by decide
    obtain ⟨rfl, hl⟩ := key k e top hmem
    refine ⟨false, top, hl, ?_, ?_⟩
    · simpa [level, (rate_pos k).ne'] using ht'
    · cases top <;> simp [valleyBox, GridBox.base, level] at hw <;>
        simp only [base, rect, cond] <;> linarith
  · have hy1 : -1 < height r s := lt_of_lt_of_le (rect_bot_gt c).1 hy.1
    obtain ⟨e₁, hl⟩ := of_high F hs (by linarith)
    rw [e₁] at hx
    have hends : (height r s = r.levels.2 → s = 1) ∧
        (height r s = r.levels.1 → (r ≠ (true, .left) → s = 0)) := by
      by_cases hr : r = (true, .left)
      · subst hr
        refine ⟨fun e => ?_, fun _ hne => absurd rfl hne⟩
        have a := (turn_eq_zero F hs.1 (by linarith)).1
        simp only [height, quadHeight, FieldsRibbon.levels] at e
        have : (s - 1) * (25 * s + 10) = 0 := by linarith
        exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (by linarith))
      · rw [height_of_ne hr] at hy1 ⊢
        refine ⟨fun e => ?_, fun e _ => ?_⟩
        · obtain ⟨b', r⟩ := r
          cases b' <;> cases r <;>
            simp only [span, FieldsRibbon.levels, CapRibbon.levels] at e <;> linarith [hs.2]
        · obtain ⟨b', r⟩ := r
          cases b' <;> cases r <;>
            simp only [span, FieldsRibbon.levels, CapRibbon.levels] at e hy1 <;> linarith [hs.1]
    rcases (fieldsSketch A F f g).avoid r (b, c) (height r s) hl hy hd hx with
      ⟨hm, he⟩ | ⟨hm, he⟩
    · obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hm
      exact ⟨true, false, List.mem_map.2 ⟨r', hr', rfl⟩, hends.1 he,
        he.trans ((FieldsRibbon.levels_eq (b, r')).1.trans (c.finish_below r' hr').1)⟩
    · obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hm
      refine ⟨false, true, List.mem_map.2 ⟨r', hr', rfl⟩, hends.2 he ?_, ?_⟩
      · rintro e
        obtain ⟨-, rfl⟩ := Prod.mk.inj e
        cases c <;> simp [CapCoupon.above] at hr'
      · exact he.trans ((fieldsSketch A F f g).start_above (b, c) (b, r') hm).1

end DefectTQFT.FRS.FieldsColumn

end
