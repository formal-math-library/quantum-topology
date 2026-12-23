/-
The column with the ring and the arch, drawn on the sketch of the ring.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Cuts
import Canon.Lemmas.DefectTQFT.FRS.Sketch.LanedExpression
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.Curves
import Canon.DefectTQFT.FRS.Fragments
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Standard.Expressions

/-!
# The ring column

The sketch of the ring is continued by a flat top: the line of `V` enters the coupon of the
handle, the line of `V'` turns down to it from the right, and the middle leg and the exit rise
straight to the two tops.  So one diagram shows the whole picture in the cube.

## Main definitions

* `DefectTQFT.FRS.ringColumnGraph`, `DefectTQFT.FRS.ringColumnColouring`: the graph.
* `DefectTQFT.FRS.ringColumn`: the diagram.

## Main results

* `DefectTQFT.FRS.ringColumn_still`: at every end the ribbons stand vertically.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- The ribbons of the column, as those of the sketch. -/
def ringIndex : Fin 8 → RingRibbon
  | 0 => .line
  | 1 => .core
  | 2 => .left
  | 3 => .middle
  | 4 => .right
  | 5 => .upLeft
  | 6 => .exit
  | 7 => .upRight

theorem ringIndex_injective : Function.Injective ringIndex := by decide

theorem ringFin_cases (r : Fin 8) :
    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by
  revert r
  decide

/-- The legs of the five coupons: the two vertices, the two edges, the coupon of the handle. -/
def ringColumnLegs : Fin 5 → Bool → List (Fin 8 × Bool) :=
  ![fun top => bif top then [(2, false), (3, false), (4, false)] else [],
    fun top => bif top then [(5, false), (6, false), (7, false)] else [],
    fun top => bif top then [] else [(2, true), (5, true)],
    fun top => bif top then [] else [(7, true), (4, true)],
    fun top => bif top then [(1, true)] else [(0, true)]]

/-- The middle leg has reached the left top. -/
theorem RingRibbon.middle_place_of_ge {y : ℝ} (h : 15 ≤ y) : RingRibbon.middle.place y = 0 := by
  simp only [RingRibbon.place, smoothStep_of_ge (show (27 / 5 : ℝ) < 33 / 5 by norm_num)
    (show (33 / 5 : ℝ) ≤ y by linarith), smoothStep_of_ge (show (14 : ℝ) < 15 by norm_num) h]
  norm_num

/-- The graph of the column. -/
def ringColumnGraph : RibbonGraphB where
  ribbons := 8
  coupons := 5
  dir _ := true
  annular _ := false
  legs := ringColumnLegs
  legs_nodup := by decide
  legs_disjoint c top c' top' h b hb hb' := by
    have key : ∀ c top c' top', (c, top) ≠ (c', top') →
        ∀ b ∈ ringColumnLegs c top, b ∉ ringColumnLegs c' top' := by decide
    exact key c top c' top' h b hb hb'
  annular_not_leg _ _ _ _ h := by simp at h

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : C)
  [FrobeniusObj A]

/-- The colours of the column. -/
def ringColumnColouring (V V' : C) (h : V ⟶ (V'ᘁ : C)) : ringColumnGraph.Colouring C where
  ribbon := ![V, V', A, A, A, A, A, A]
  coupon := fun ⟨c, hc⟩ => match c, hc with
    | 0, _ => FrobeniusNetwork.fan A 2
    | 1, _ => FrobeniusNetwork.fan A 2
    | 2, _ => FrobeniusNetwork.pairing A
    | 3, _ => FrobeniusNetwork.pairing A
    | 4, _ => h

/-- The height at which a ribbon of the column starts, in the units of the sketch. -/
def ringStart (r : Fin 8) : ℝ :=
  max (ringIndex r).levels.1 (-1)

/-- The height along a ribbon of the column, in the units of the sketch. -/
def ringColumnHeight (r : Fin 8) (s : ℝ) : ℝ :=
  if r = 1 then 19 - 125 / 4 * (s - 4 / 5) ^ 2
  else ringStart r + ((ringIndex r).levels.2 - ringStart r) * s

/-- The move of the line of `V'` to the left at its top. -/
def ringColumnTurn (r : Fin 8) (s : ℝ) : ℝ :=
  if r = 1 then smoothStep (13 / 20) (19 / 20) s else 0

/-- The height in the cube of a height of the sketch. -/
def ringLevel (y : ℝ) : ℝ :=
  (y + 1) / 22

theorem ringLevel_lt {y y' : ℝ} : ringLevel y < ringLevel y' ↔ y < y' := by
  simp only [ringLevel]
  constructor <;> intro h <;> linarith

theorem ringLevel_inj {y y' : ℝ} : ringLevel y = ringLevel y' ↔ y = y' := by
  simp only [ringLevel]
  constructor <;> intro h <;> linarith

/-- The ribbons of the column in space. -/
def ringColumnStrand (r : Fin 8) (s : ℝ) : ℝ × ℝ × ℝ :=
  ((ringIndex r).depth (ringColumnHeight r s),
    ringPlace ((ringIndex r).place (ringColumnHeight r s) - ringColumnTurn r s),
    ringLevel (ringColumnHeight r s))

/-- The rectangles of the column. -/
def ringColumnRect : Fin 5 → (ℝ × ℝ) × (ℝ × ℝ)
  | 0 => RingCoupon.lowFan.rect
  | 1 => RingCoupon.upFan.rect
  | 2 => RingCoupon.edgeLeft.rect
  | 3 => RingCoupon.edgeRight.rect
  | 4 => ((1, 19 / 10), (69 / 4, 71 / 4))

/-- The squares of the column in space. -/
def ringColumnSquare (c : Fin 5) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2,
    ringPlace ((ringColumnRect c).1.1 + ((ringColumnRect c).1.2 - (ringColumnRect c).1.1) * q.1),
    ringLevel ((ringColumnRect c).2.1 + ((ringColumnRect c).2.2 - (ringColumnRect c).2.1) * q.2))

theorem contDiff_ringColumnHeight (r : Fin 8) : ContDiff ℝ ∞ (ringColumnHeight r) := by
  unfold ringColumnHeight
  split_ifs <;> fun_prop

theorem contDiff_ringColumnTurn (r : Fin 8) : ContDiff ℝ ∞ (ringColumnTurn r) := by
  unfold ringColumnTurn
  split_ifs
  exacts [contDiff_smoothStep _ _, contDiff_const]

theorem contDiff_ringColumnStrand (r : Fin 8) : ContDiff ℝ ∞ (ringColumnStrand r) := by
  have h := contDiff_ringColumnHeight r
  exact ((ringIndex r).contDiff_depth.comp h).prodMk
    ((((((ringIndex r).contDiff_place.comp h).sub (contDiff_ringColumnTurn r)).add
      contDiff_const).div_const _).prodMk ((h.add contDiff_const).div_const _))

/-- Apart from the top of the line of `V'` the height runs through the levels of the sketch. -/
theorem ringColumnHeight_of_ne {r : Fin 8} (h : r ≠ 1) (s : ℝ) :
    ringColumnHeight r s =
      ringStart r + ((ringIndex r).levels.2 - ringStart r) * s :=
  if_neg h

theorem ringColumnTurn_of_ne {r : Fin 8} (h : r ≠ 1) (s : ℝ) : ringColumnTurn r s = 0 :=
  if_neg h

theorem ringColumnTurn_one (s : ℝ) :
    ringColumnTurn 1 s = smoothStep (13 / 20) (19 / 20) s :=
  if_pos rfl

theorem ringColumnHeight_one (s : ℝ) : ringColumnHeight 1 s = 19 - 125 / 4 * (s - 4 / 5) ^ 2 :=
  if_pos rfl

/-- A ribbon of the column starts within the levels of its ribbon in the sketch. -/
theorem ringStart_mem (r : Fin 8) :
    ringStart r ∈ Ico (ringIndex r).levels.1 (ringIndex r).levels.2 := by
  refine ⟨le_max_left _ _, max_lt ?_ ?_⟩ <;>
    rcases ringFin_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [ringIndex, RingRibbon.levels]

/-- The heights lie between the ends of the ribbons. -/
theorem ringColumnHeight_mem (r : Fin 8) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ringColumnHeight r s ∈ Icc (ringIndex r).levels.1 (ringIndex r).levels.2 := by
  by_cases h : r = 1
  · subst h
    simp only [ringColumnHeight_one, ringIndex, RingRibbon.levels, mem_Icc]
    exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [sq_nonneg (s - 4 / 5)]⟩
  · rw [ringColumnHeight_of_ne h]
    obtain ⟨a, b⟩ := hs
    obtain ⟨h1, h2⟩ := ringStart_mem r
    exact ⟨by nlinarith, by nlinarith⟩

/-- Where the line of `V'` moves at its top. -/
theorem ringColumnHeight_top {s : ℝ} (hs : 13 / 20 ≤ s) (hs' : s ≤ 1) :
    71 / 4 ≤ ringColumnHeight 1 s ∧ (ringColumnHeight 1 s = 71 / 4 → s = 1) := by
  simp only [ringColumnHeight_one]
  refine ⟨by nlinarith, fun e => ?_⟩
  nlinarith

/-- The place of the line of `V'` where it moves at its top. -/
theorem place_top {s : ℝ} (hs : 13 / 20 ≤ s) (hs' : s ≤ 1) :
    RingRibbon.core.place (ringColumnHeight 1 s) - ringColumnTurn 1 s =
      5 / 2 - smoothStep (13 / 20) (19 / 20) s := by
  rw [RingRibbon.core_place_of_ge (by linarith [(ringColumnHeight_top hs hs').1])]
  rfl

theorem place_top_mem {s : ℝ} (hs : 13 / 20 ≤ s) (hs' : s ≤ 1) :
    RingRibbon.core.place (ringColumnHeight 1 s) - ringColumnTurn 1 s ∈ Icc (3 / 2) (5 / 2) := by
  rw [place_top hs hs']
  exact ⟨by linarith [smoothStep_le_one (13 / 20) (19 / 20) s],
    by linarith [smoothStep_nonneg (13 / 20) (19 / 20) s]⟩

/-- Two points of the line of `V'` at one height have different places. -/
theorem turn_lt_of_eq_height {s s' : ℝ} (hlt : s < s') (hs' : s' ≤ 1)
    (h : ringColumnHeight 1 s = ringColumnHeight 1 s') :
    RingRibbon.core.place (ringColumnHeight 1 s') - ringColumnTurn 1 s' <
      RingRibbon.core.place (ringColumnHeight 1 s) - ringColumnTurn 1 s := by
  rw [h]
  have hsum : s + s' = 8 / 5 := by
    simp only [ringColumnHeight_one] at h
    have : (s - s') * (s + s' - 8 / 5) = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e <;> linarith
  have hm : MonotoneOn (smoothStep (13 / 20) (19 / 20)) univ := fun a _ b _ hab =>
    monotone_smoothStep (by norm_num) hab
  have hst : StrictMonoOn (smoothStep (13 / 20) (19 / 20)) (Icc (13 / 20) (19 / 20)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_smoothStep _ _).continuous.continuousOn
      fun x hx => deriv_smoothStep_pos (by norm_num) (by rwa [interior_Icc] at hx)
  have key : smoothStep (13 / 20) (19 / 20) s < smoothStep (13 / 20) (19 / 20) s' := by
    have h1 : s < 4 / 5 := by linarith
    calc smoothStep (13 / 20) (19 / 20) s ≤ smoothStep (13 / 20) (19 / 20) (max s (13 / 20)) :=
          hm (mem_univ _) (mem_univ _) (le_max_left _ _)
      _ < smoothStep (13 / 20) (19 / 20) (4 / 5) :=
          hst ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩ ⟨by norm_num, by norm_num⟩
            (max_lt h1 (by norm_num))
      _ ≤ _ := hm (mem_univ _) (mem_univ _) (by linarith)
  simp only [ringColumnTurn_one]
  linarith

/-- The place at which a ribbon ends. -/
def ringEndPlace : Fin 8 → Bool → ℝ
  | 0, e => bif e then 3 / 2 else 0
  | 1, e => bif e then 3 / 2 else 5
  | 2, _ => 3
  | 3, e => bif e then 0 else 7 / 2
  | 4, e => bif e then 6 else 4
  | 5, _ => 4
  | 6, _ => 5
  | 7, _ => 11 / 2

/-- **At every end the ribbon stands vertically in the plane of the centres.** -/
theorem ringColumn_still (r : Fin 8) (e : Bool) :
    ∀ᶠ s in 𝓝 (level e : ℝ), (ringIndex r).depth (ringColumnHeight r s) = 1 / 2 ∧
      (ringIndex r).place (ringColumnHeight r s) - ringColumnTurn r s = ringEndPlace r e := by
  have hc := (contDiff_ringColumnHeight r).continuous.tendsto (level e : ℝ)
  have hg : ∀ a, a = ringColumnHeight r (level e) →
      (a < 1 / 2 ∨ 9 / 10 < a) ∧ (a < 17 / 5 ∨ 23 / 5 < a) ∧ (a < 27 / 5 ∨ 33 / 5 < a) ∧
        (a < 37 / 5 ∨ 43 / 5 < a) ∧ (a < 14 ∨ 15 < a) := by
    rintro a rfl
    rcases ringFin_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      cases e <;>
      norm_num [ringColumnHeight, Fin.ext_iff, ringIndex, RingRibbon.levels, ringStart, level]
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg _ rfl
  have ht : ∀ᶠ s in 𝓝 (level e : ℝ), ringColumnTurn r s = ringColumnTurn r (level e) := by
    by_cases h : r = 1
    · subst h
      cases e
      · filter_upwards [Iio_mem_nhds (show (level false : ℝ) < 13 / 20 by norm_num [level])]
          with s hs
        simp only [ringColumnTurn_one, smoothStep_of_le (show (13 / 20 : ℝ) < 19 / 20 by norm_num)
          (le_of_lt (mem_Iio.1 hs)),
          smoothStep_of_le (show (13 / 20 : ℝ) < 19 / 20 by norm_num)
            (show (level false : ℝ) ≤ 13 / 20 by norm_num [level])]
      · filter_upwards [Ioi_mem_nhds (show (19 / 20 : ℝ) < level true by norm_num [level])]
          with s hs
        simp only [ringColumnTurn_one, smoothStep_of_ge (show (13 / 20 : ℝ) < 19 / 20 by norm_num)
          (le_of_lt (mem_Ioi.1 hs)),
          smoothStep_of_ge (show (13 / 20 : ℝ) < 19 / 20 by norm_num)
            (show (19 / 20 : ℝ) ≤ level true by norm_num [level])]
    · exact Eventually.of_forall fun s => by rw [ringColumnTurn_of_ne h, ringColumnTurn_of_ne h]
  filter_upwards [hc.eventually (RingRibbon.eventually_still_of_gaps g1 g2 g3 g4 g5 (ringIndex r)),
    ht] with s h1 h2
  refine ⟨h1.2, ?_⟩
  rw [h1.1, h2]
  rcases ringFin_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases e <;> simp (discharger := norm_num) [ringColumnHeight, ringColumnTurn, Fin.ext_iff,
    ringIndex, ringEndPlace, RingRibbon.place, RingRibbon.levels, ringStart, level,
    smoothStep_of_le,
    smoothStep_of_ge] <;> norm_num

/-- The velocity at an end is vertical. -/
theorem deriv_ringColumnStrand_end (r : Fin 8) (e : Bool) :
    deriv (ringColumnStrand r) (level e) = (0, 0, deriv (ringColumnHeight r) (level e) / 22) := by
  have hev : ringColumnStrand r =ᶠ[𝓝 (level e : ℝ)] fun s =>
      ((1 / 2 : ℝ), ringPlace (ringEndPlace r e), (ringColumnHeight r s + 1) / 22) :=
    (ringColumn_still r e).mono fun s hs => Prod.ext hs.1 (Prod.ext (congrArg ringPlace hs.2) rfl)
  rw [hev.deriv_eq]
  exact ((hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
    ((((contDiff_ringColumnHeight r).differentiable (by simp) _).hasDerivAt.add_const
      1).div_const 22))).deriv

/-- The rate of the height of the line of `V'`. -/
theorem deriv_height_core (s : ℝ) :
    deriv (ringColumnHeight 1) s = -(125 / 2 * (s - 4 / 5)) := by
  have h : HasDerivAt (fun s : ℝ => 19 - 125 / 4 * (s - 4 / 5) ^ 2)
      (-(125 / 4 * (2 * (s - 4 / 5) ^ 1 * 1))) s :=
    ((((hasDerivAt_id s).sub_const (4 / 5)).pow 2).const_mul (125 / 4)).const_sub 19
  exact h.deriv.trans (by ring)

/-- The rate of the height of the other ribbons. -/
theorem deriv_height_of_ne {r : Fin 8} (hr : r ≠ 1) (s : ℝ) :
    deriv (ringColumnHeight r) s = (ringIndex r).levels.2 - ringStart r := by
  rw [funext (ringColumnHeight_of_ne hr)]
  simp

/-- The velocity is nowhere along the depth. -/
theorem ringColumn_velocity (r : Fin 8) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ¬((deriv (ringColumnStrand r) s).2.1 = 0 ∧ (deriv (ringColumnStrand r) s).2.2 = 0) := by
  rintro ⟨hx, hz⟩
  have hy : HasDerivAt (fun t => (ringColumnHeight r t + 1) / 22)
      (deriv (ringColumnHeight r) s / 22) s :=
    (((contDiff_ringColumnHeight r).differentiable (by simp) s).hasDerivAt.add_const
      1).div_const 22
  have hd := ((contDiff_ringColumnStrand r).differentiable (by simp) s).hasDerivAt
  have e : deriv (ringColumnHeight r) s / 22 = (deriv (ringColumnStrand r) s).2.2 :=
    hy.unique (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hd)
  rw [hz, div_eq_zero_iff] at e
  have e := e.resolve_right (by norm_num)
  by_cases hr : r = 1
  · subst hr
    rw [deriv_height_core] at e
    obtain rfl : s = 4 / 5 := by linarith
    have hev : (fun t => ringPlace ((ringIndex 1).place (ringColumnHeight 1 t) -
        ringColumnTurn 1 t)) =ᶠ[𝓝 (4 / 5 : ℝ)] fun t =>
          (5 / 2 - smoothStep (13 / 20) (19 / 20) t + 5 / 2) / 10 := by
      filter_upwards [Ioo_mem_nhds (show (13 / 20 : ℝ) < 4 / 5 by norm_num)
        (show (4 / 5 : ℝ) < 1 by norm_num)] with t ht
      exact congrArg ringPlace (place_top ht.1.le ht.2.le)
    have hpl : HasDerivAt (fun t => ringPlace ((ringIndex 1).place (ringColumnHeight 1 t) -
        ringColumnTurn 1 t)) (-deriv (smoothStep (13 / 20) (19 / 20)) (4 / 5) / 10) (4 / 5) :=
      HasDerivAt.congr_of_eventuallyEq (((((contDiff_smoothStep _ _).differentiable (by simp)
        _).hasDerivAt.const_sub (5 / 2)).add_const (5 / 2)).div_const 10) hev
    have e2 := hpl.unique (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt (4 / 5 : ℝ) hd)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd'] at e2
    rw [hx] at e2
    linarith [deriv_smoothStep_pos (a := (13 / 20 : ℝ)) (b := 19 / 20) (t := 4 / 5)
      (by norm_num) ⟨by norm_num, by norm_num⟩]
  · rw [deriv_height_of_ne hr] at e
    rcases ringFin_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [ringIndex, RingRibbon.levels, ringStart] at e

theorem ringColumnRect_bounds (c : Fin 5) :
    -1 < (ringColumnRect c).1.1 ∧ (ringColumnRect c).1.1 < (ringColumnRect c).1.2 ∧
      (ringColumnRect c).1.2 < 7 ∧ -1 < (ringColumnRect c).2.1 ∧
        (ringColumnRect c).2.1 < (ringColumnRect c).2.2 ∧ (ringColumnRect c).2.2 < 21 := by
  fin_cases c <;> norm_num [ringColumnRect, RingCoupon.rect]

/-- The points of a rectangle. -/
theorem ringColumnRect_mem (c : Fin 5) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (ringColumnRect c).1.1 + ((ringColumnRect c).1.2 - (ringColumnRect c).1.1) * q.1 ∈
        Icc (ringColumnRect c).1.1 (ringColumnRect c).1.2 ∧
      (ringColumnRect c).2.1 + ((ringColumnRect c).2.2 - (ringColumnRect c).2.1) * q.2 ∈
        Icc (ringColumnRect c).2.1 (ringColumnRect c).2.2 := by
  obtain ⟨-, h1, -, -, h2, -⟩ := ringColumnRect_bounds c
  exact ⟨⟨by nlinarith [hq.1.1], by nlinarith [hq.1.2]⟩,
    by nlinarith [hq.2.1], by nlinarith [hq.2.2]⟩

/-- The rectangles of the sketch among those of the column. -/
theorem ringColumnRect_cases (c : Fin 5) :
    c = 4 ∨ ∃ k : RingCoupon, ringColumnRect c = k.rect ∧
      ∀ r, (ringIndex r ∈ k.below → (r, true) ∈ ringColumnLegs c false) ∧
        (ringIndex r ∈ k.above → (r, false) ∈ ringColumnLegs c true) := by
  fin_cases c
  exacts [Or.inr ⟨.lowFan, rfl, by decide⟩, Or.inr ⟨.upFan, rfl, by decide⟩,
    Or.inr ⟨.edgeLeft, rfl, by decide⟩, Or.inr ⟨.edgeRight, rfl, by decide⟩, Or.inl rfl]

/-- The places of the ribbons stay well inside. -/
theorem ringColumn_place_mem (r : Fin 8) (s : ℝ) :
    (ringIndex r).place (ringColumnHeight r s) - ringColumnTurn r s ∈ Icc (-1 : ℝ) 6 := by
  obtain ⟨h1, h2⟩ := (ringIndex r).place_mem_range (ringColumnHeight r s)
  have h : ringColumnTurn r s ∈ Icc (0 : ℝ) 1 := by
    by_cases hr : r = 1
    · subst hr
      rw [ringColumnTurn_one]
      exact ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
    · rw [ringColumnTurn_of_ne hr]
      exact ⟨le_rfl, zero_le_one⟩
  constructor <;>
  · rcases ringFin_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
   simp [ringIndex, RingRibbon.range] at h1 h2 ⊢ <;>
      linarith [h.1, h.2]

/-- **Where two ribbons of the column meet.** -/
theorem ringColumnStrand_injective {r r' : Fin 8} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : ringColumnStrand r s = ringColumnStrand r' s') :
    r = r' ∧ s = s' := by
  simp only [ringColumnStrand, Prod.mk.injEq, ringPlace_inj, ringLevel_inj] at h
  obtain ⟨hd, hp, hy⟩ := h
  by_cases hrr : r = r'
  · subst hrr
    refine ⟨rfl, ?_⟩
    by_cases h1 : r = 1
    · subst h1
      rcases lt_trichotomy s s' with e | e | e
      · exact absurd hp.symm (turn_lt_of_eq_height e hs'.2 hy).ne
      · exact e
      · exact absurd hp (turn_lt_of_eq_height e hs.2 hy.symm).ne
    · rw [ringColumnHeight_of_ne h1, ringColumnHeight_of_ne h1] at hy
      refine mul_left_cancel₀ (sub_ne_zero.2 ?_) (add_left_cancel hy)
      rcases ringFin_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [ringIndex, RingRibbon.levels, ringStart]
  exfalso
  have key : ∀ {r r' : Fin 8} {s s' : ℝ}, r ≠ r' → s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 →
      r = 1 → 13 / 20 ≤ s → ringColumnHeight r s = ringColumnHeight r' s' →
      (ringIndex r).place (ringColumnHeight r s) - ringColumnTurn r s =
        (ringIndex r').place (ringColumnHeight r' s') - ringColumnTurn r' s' → False := by
    intro r r' s s' hne hs hs' hr h13 hy hp
    subst hr
    obtain ⟨p1, p2⟩ := place_top_mem h13 hs.2
    have h71 := (ringColumnHeight_top h13 hs.2).1
    have hm := ringColumnHeight_mem r' hs'
    rw [hy] at h71
    have hp' : RingRibbon.core.place (ringColumnHeight 1 s) - ringColumnTurn 1 s =
        (ringIndex r').place (ringColumnHeight r' s') - ringColumnTurn r' s' := hp
    rw [hp', ringColumnTurn_of_ne hne.symm, sub_zero] at p1 p2
    rcases ringFin_cases r' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ringIndex, RingRibbon.levels] at hm p1 p2
    all_goals first
      | exact hne rfl
      | linarith [hm.2]
      | (rw [RingRibbon.middle_place_of_ge (by linarith)] at p1; linarith)
      | (simp only [RingRibbon.place] at p1 p2; linarith)
  by_cases h1 : r = 1 ∧ 13 / 20 ≤ s
  · exact key hrr hs hs' h1.1 h1.2 hy hp
  by_cases h2 : r' = 1 ∧ 13 / 20 ≤ s'
  · exact key (Ne.symm hrr) hs' hs h2.1 h2.2 hy.symm hp.symm
  have hz : ∀ {r : Fin 8} {s : ℝ}, ¬(r = 1 ∧ 13 / 20 ≤ s) → ringColumnTurn r s = 0 := by
    intro r s hns
    by_cases hr : r = 1
    · subst hr
      rw [ringColumnTurn_one]
      exact smoothStep_of_le (by norm_num) (le_of_not_ge fun hge => hns ⟨rfl, hge⟩)
    · exact ringColumnTurn_of_ne hr s
  rw [hz h1, hz h2, sub_zero, sub_zero] at hp
  rw [hy] at hd hp
  exact hrr (ringIndex_injective ((ringIndex r).apart (ringIndex r')
    (hy ▸ ringColumnHeight_mem r hs) (ringColumnHeight_mem r' hs') hd hp))

/-- **Where a ribbon meets a rectangle it ends there.** -/
theorem ringColumn_avoid {r : Fin 8} {c : Fin 5} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hy : ringColumnHeight r s ∈ Icc (ringColumnRect c).2.1 (ringColumnRect c).2.2)
    (hx : (ringIndex r).place (ringColumnHeight r s) - ringColumnTurn r s ∈
      Icc (ringColumnRect c).1.1 (ringColumnRect c).1.2) :
    ((r, true) ∈ ringColumnLegs c false ∧ s = 1 ∧
        ringColumnHeight r s = (ringColumnRect c).2.1) ∨
      ((r, false) ∈ ringColumnLegs c true ∧ s = 0 ∧
        ringColumnHeight r s = (ringColumnRect c).2.2) ∨
      ((r, true) ∈ ringColumnLegs c true ∧ s = 1 ∧
        ringColumnHeight r s = (ringColumnRect c).2.2) := by
  have hm := ringColumnHeight_mem r hs
  rcases ringColumnRect_cases c with rfl | ⟨k, hk, hlegs⟩
  · obtain ⟨y1, y2⟩ := hy
    obtain ⟨x1, x2⟩ := hx
    simp [ringColumnRect] at y1 y2 x1 x2
    obtain ⟨-, hm2⟩ := hm
    rcases ringFin_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ringIndex, RingRibbon.levels] at hm2 x1 x2
    all_goals first
      | linarith
      | (rw [ringColumnTurn_of_ne (by decide), RingRibbon.middle_place_of_ge (by linarith)] at x1
         linarith)
      | (simp [ringColumnTurn, RingRibbon.place] at x1 x2; linarith)
      | (refine Or.inl ⟨by decide, ?_, ?_⟩
         · simp [ringColumnHeight, ringIndex, RingRibbon.levels, ringStart] at y1 ⊢
           linarith [hs.2]
         · simp [ringColumnRect]
           linarith)
      | (rw [RingRibbon.core_place_of_ge (by linarith)] at x1 x2
         have h13 : 13 / 20 ≤ s := le_of_not_gt fun h => by
           simp only [ringColumnTurn_one,
             smoothStep_of_le (show (13 / 20 : ℝ) < 19 / 20 by norm_num) h.le] at x1 x2
           linarith
         obtain ⟨t1, t2⟩ := ringColumnHeight_top h13 hs.2
         exact Or.inr (Or.inr ⟨by decide, t2 (le_antisymm y2 t1),
           (le_antisymm y2 t1).trans (by simp [ringColumnRect])⟩))
  · rw [hk] at hy hx
    have hturn : ringColumnTurn r s = 0 := by
      by_cases hr : r = 1
      · subst hr
        rw [ringColumnTurn_one]
        refine smoothStep_of_le (by norm_num) (le_of_not_gt fun h => ?_)
        have h71 := (ringColumnHeight_top h.le hs.2).1
        obtain ⟨-, y2⟩ := hy
        cases k <;> simp only [RingCoupon.rect] at y2 <;> linarith
      · exact ringColumnTurn_of_ne hr s
    rw [hturn, sub_zero] at hx
    have hne : ∀ b, (ringIndex r ∈ RingCoupon.below b ∨ ringIndex r ∈ RingCoupon.above b) →
        r ≠ 1 := by
      rintro b hb rfl
      cases b <;> simp [RingCoupon.below, RingCoupon.above, ringIndex] at hb
    obtain ⟨hlo, hhi⟩ := ringStart_mem r
    rcases RingCoupon.avoid (ringIndex r) k hm hy hx with ⟨hmem, hl⟩ | ⟨hmem, hl⟩
    · have hr := hne k (Or.inl hmem)
      refine Or.inl ⟨(hlegs r).1 hmem, ?_, ?_⟩
      · rw [ringColumnHeight_of_ne hr] at hl
        nlinarith [hs.2]
      · rw [hl, hk]
        exact (k.finish_below _ hmem).1
    · have hr := hne k (Or.inr hmem)
      refine Or.inr (Or.inl ⟨(hlegs r).2 hmem, ?_, ?_⟩)
      · rw [ringColumnHeight_of_ne hr] at hl
        nlinarith [hs.1]
      · rw [hl, hk]
        exact (k.start_above _ hmem).1

/-- The places in the rectangles at which the legs sit. -/
def ringLegPlace (c : Fin 5) (top : Bool) : List ℝ :=
  (ringColumnLegs c top).map fun b => (ringEndPlace b.1 b.2 - (ringColumnRect c).1.1) /
    ((ringColumnRect c).1.2 - (ringColumnRect c).1.1)

theorem ringLegPlace_spec (c : Fin 5) (top : Bool) :
    (ringLegPlace c top).Pairwise (· < ·) ∧ (∀ x ∈ ringLegPlace c top, x ∈ Ioo (0 : ℝ) 1) ∧
      ∀ b ∈ ringColumnLegs c top,
        ringColumnHeight b.1 (level b.2) = (bif top then (ringColumnRect c).2.2
          else (ringColumnRect c).2.1) ∧
        0 < outward top * (-outward b.2 * deriv (ringColumnHeight b.1) (level b.2)) := by
  refine ⟨?_, ?_, fun b hb => ?_⟩
  · fin_cases c <;> cases top <;>
      norm_num [ringLegPlace, ringColumnLegs, ringEndPlace, ringColumnRect, RingCoupon.rect]
  · fin_cases c <;> cases top <;>
      norm_num [ringLegPlace, ringColumnLegs, ringEndPlace, ringColumnRect, RingCoupon.rect]
  · fin_cases c <;> cases top <;> simp [ringColumnLegs] at hb <;>
      (try rcases hb with rfl | rfl | rfl) <;>
      norm_num [deriv_height_core, deriv_height_of_ne, ringColumnHeight, Fin.ext_iff,
        ringIndex, RingRibbon.levels, ringStart, ringColumnRect, RingCoupon.rect,
        level, outward]

theorem fderiv_ringColumnSquare (c : Fin 5) (q v : ℝ × ℝ) :
    fderiv ℝ (ringColumnSquare c) q v =
      (0, ((ringColumnRect c).1.2 - (ringColumnRect c).1.1) / 10 * v.1,
        ((ringColumnRect c).2.2 - (ringColumnRect c).2.1) / 22 * v.2) := by
  set a := (ringColumnRect c).1.2 - (ringColumnRect c).1.1 with ha
  set b := (ringColumnRect c).2.2 - (ringColumnRect c).2.1 with hb
  have e : HasFDerivAt (ringColumnSquare c)
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (((a / 10) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((b / 22) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q := by
    refine (hasFDerivAt_const (1 / 2 : ℝ) q).prodMk (HasFDerivAt.prodMk ?_ ?_)
    · refine (((hasFDerivAt_fst (p := q)).const_mul (a / 10)).const_add
        (((ringColumnRect c).1.1 + 5 / 2) / 10)).congr_of_eventuallyEq
          (Eventually.of_forall fun p => ?_)
      simp only [ringPlace]
      ring
    · refine (((hasFDerivAt_snd (p := q)).const_mul (b / 22)).const_add
        (((ringColumnRect c).2.1 + 1) / 22)).congr_of_eventuallyEq
          (Eventually.of_forall fun p => ?_)
      simp only [ringLevel]
      ring
  rw [e.fderiv]
  simp

/-- The free bases of the column. -/
def ringFreeEnds : List (Fin 8 × Bool) :=
  [(0, false), (1, false), (3, true), (6, true)]

theorem isFree_ringColumn (b : Fin 8 × Bool) : ringColumnGraph.IsFree b ↔ b ∈ ringFreeEnds := by
  have aux : ∀ b : Fin 8 × Bool, (∀ c top, b ∉ ringColumnLegs c top) ↔ b ∈ ringFreeEnds := by
    decide
  exact ⟨fun h => (aux b).1 h.2, fun h => ⟨rfl, (aux b).2 h⟩⟩

/-- Away from the free bases the heights are inside the cube. -/
theorem ringColumnHeight_mem_Ioo (r : Fin 8) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : ∀ e, (r, e) ∈ ringFreeEnds → s ≠ level e) : ringColumnHeight r s ∈ Ioo (-1 : ℝ) 21 := by
  obtain ⟨a, b⟩ := hs
  have h0 : (r, false) ∈ ringFreeEnds → 0 < s := fun hm =>
    lt_of_le_of_ne a fun e => h false hm (by simp [level, ← e])
  have h1 : (r, true) ∈ ringFreeEnds → s < 1 := fun hm =>
    lt_of_le_of_ne b fun e => h true hm (by simp [level, e])
  by_cases hr : r = 1
  · subst hr
    have := h0 (by decide)
    rw [ringColumnHeight_one]
    constructor <;> nlinarith
  rw [ringColumnHeight_of_ne hr]
  rcases ringFin_cases r with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact absurd rfl hr
      | (have := h0 (by decide); norm_num [ringIndex, RingRibbon.levels, ringStart]
         constructor <;> linarith)
      | (have := h1 (by decide); norm_num [ringIndex, RingRibbon.levels, ringStart]
         constructor <;> linarith)
      | (norm_num [ringIndex, RingRibbon.levels, ringStart]; constructor <;> linarith)

/-- A leg is attached vertically at its place. -/
theorem isLegAt_ringColumn {c : Fin 5} {top : Bool}
    (h3 : ∀ b ∈ ringColumnLegs c top,
      ringColumnHeight b.1 (level b.2) = (bif top then (ringColumnRect c).2.2
          else (ringColumnRect c).2.1) ∧
        0 < outward top * (-outward b.2 * deriv (ringColumnHeight b.1) (level b.2)))
    {b : Fin 8 × Bool} (hb : b ∈ ringColumnLegs c top) :
    IsLegAt (ringColumnStrand b.1) (fun _ => (1, 0, 0)) (ringColumnSquare c) b.2 top
      ((ringEndPlace b.1 b.2 - (ringColumnRect c).1.1) /
        ((ringColumnRect c).1.2 - (ringColumnRect c).1.1)) := by
  obtain ⟨hy, hb'⟩ := h3 b hb
  obtain ⟨-, hw, -, -, hh, -⟩ := ringColumnRect_bounds c
  have hd := deriv_ringColumnStrand_end b.1 b.2
  refine ⟨?_, ⟨0, outward top * (-outward b.2 * deriv (ringColumnHeight b.1) (level b.2)) /
    ((ringColumnRect c).2.2 - (ringColumnRect c).2.1), div_pos hb' (sub_pos.2 hh), ?_⟩, ?_⟩
  · refine Prod.ext (ringColumn_still b.1 b.2).self_of_nhds.1 (Prod.ext ?_ ?_)
    · refine congrArg ringPlace ((ringColumn_still b.1 b.2).self_of_nhds.2.trans ?_)
      field_simp [(sub_pos.2 hw).ne']
      ring
    · refine congrArg ringLevel (hy.trans ?_)
      cases top <;> simp [level]
  · rw [hd, fderiv_ringColumnSquare, fderiv_ringColumnSquare]
    have ho : outward top * outward top = 1 := by cases top <;> simp [outward]
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, mul_one, add_zero,
      zero_add, Prod.mk.injEq, true_and]
    field_simp [(sub_pos.2 hh).ne']
    exact ⟨by ring, by
      linear_combination (outward b.2 * deriv (ringColumnHeight b.1) (level b.2)) * ho⟩
  · rw [fderiv_ringColumnSquare, fderiv_ringColumnSquare]
    simp only [det3, mul_one, mul_zero]
    have := mul_pos (div_pos (sub_pos.2 hw) (show (0 : ℝ) < 10 by norm_num))
      (div_pos (sub_pos.2 hh) (show (0 : ℝ) < 22 by norm_num))
    linarith

/-- The squares are apart. -/
theorem ringColumnSquare_injective {c c' : Fin 5} {q q' : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (e : ringColumnSquare c q = ringColumnSquare c' q') :
    c = c' ∧ q = q' := by
  obtain ⟨hx, hy⟩ := ringColumnRect_mem c hq
  obtain ⟨hx', hy'⟩ := ringColumnRect_mem c' hq'
  simp only [ringColumnSquare, Prod.mk.injEq, ringPlace_inj, ringLevel_inj] at e
  obtain ⟨-, e1, e2⟩ := e
  obtain rfl : c = c' := by
    rw [← e1] at hx'
    rw [← e2] at hy'
    by_contra hne
    fin_cases c <;> fin_cases c' <;> first
      | exact hne rfl
      | (simp [ringColumnRect, RingCoupon.rect] at hx hy hx' hy'; linarith [hx.1, hx.2, hy.1,
          hy.2, hx'.1, hx'.2, hy'.1, hy'.2])
  obtain ⟨-, h1, -, -, h2, -⟩ := ringColumnRect_bounds c
  exact ⟨rfl, Prod.ext (mul_left_cancel₀ (sub_ne_zero.2 h1.ne') (add_left_cancel e1))
    (mul_left_cancel₀ (sub_ne_zero.2 h2.ne') (add_left_cancel e2))⟩

/-- A ribbon meets a square in a leg. -/
theorem ringColumnStrand_square {r : Fin 8} {c : Fin 5} {s : ℝ} {q : ℝ × ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare)
    (e : ringColumnStrand r s = ringColumnSquare c q) :
    ∃ e top, (r, e) ∈ ringColumnLegs c top ∧ s = level e ∧ q.2 = level top := by
  obtain ⟨hx, hy⟩ := ringColumnRect_mem c hq
  simp only [ringColumnStrand, ringColumnSquare, Prod.mk.injEq, ringPlace_inj,
    ringLevel_inj] at e
  obtain ⟨-, e1, e2⟩ := e
  obtain ⟨-, -, -, -, h2, -⟩ := ringColumnRect_bounds c
  rw [← e1] at hx
  rw [← e2] at hy
  rcases ringColumn_avoid hs hy hx with ⟨hl, h1, h3⟩ | ⟨hl, h1, h3⟩ | ⟨hl, h1, h3⟩
  · exact ⟨true, false, hl, by simpa [level] using h1, by
      norm_num [level]
      nlinarith [e2.symm.trans h3]⟩
  · exact ⟨false, true, hl, by simpa [level] using h1, by
      norm_num [level]
      nlinarith [e2.symm.trans h3]⟩
  · exact ⟨true, true, hl, by simpa [level] using h1, by
      norm_num [level]
      nlinarith [e2.symm.trans h3]⟩

/-- Inside the cube. -/
theorem ringColumnStrand_mem_openCube {r : Fin 8} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hf : ∀ e, (r, e) ∈ ringFreeEnds → s ≠ level e) : ringColumnStrand r s ∈ openCube := by
  obtain ⟨p1, p2⟩ := ringColumn_place_mem r s
  obtain ⟨y1, y2⟩ := ringColumnHeight_mem_Ioo r hs hf
  refine ⟨⟨(ringIndex r).depth_mem _, ?_⟩, ?_⟩ <;>
    simp only [ringColumnStrand, ringPlace, ringLevel, mem_Ioo] <;> constructor <;> linarith

/-- The squares are inside the cube. -/
theorem ringColumnSquare_mem_openCube (c : Fin 5) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ringColumnSquare c q ∈ openCube := by
  obtain ⟨hx, hy⟩ := ringColumnRect_mem c hq
  obtain ⟨a1, -, a3, a4, -, a6⟩ := ringColumnRect_bounds c
  simp only [ringColumnSquare, ringPlace, ringLevel]
  refine ⟨⟨⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩ <;>
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

open FrobeniusNetwork.Standard (up)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [FrobeniusObj A] in
theorem boundary_ringColumn (top : Bool) (V V' : C) :
    (if top then RibbonDiagramB.boundary (up A ⊗ up A)
      else RibbonDiagramB.boundary (up V ⊗ up V')).pts =
      if top then {((1 / 2, 1 / 4), (1, 0), A, true), ((1 / 2, 3 / 4), (1, 0), A, true)}
      else {((1 / 2, 1 / 4), (1, 0), V, true), ((1 / 2, 3 / 4), (1, 0), V', true)} := by
  cases top
  · exact IsLaned.boundary_pair V V'
  · exact IsLaned.boundary_pair A A

/-- **The ring column.** -/
def ringColumn (V V' : C) (h : V ⟶ (V'ᘁ : C)) :
    Diagram (RibbonDiagramB.boundary (up V ⊗ up V')) (RibbonDiagramB.boundary (up A ⊗ up A)) where
  graph := ringColumnGraph
  colouring := ringColumnColouring A V V' h
  strand := ringColumnStrand
  framing _ _ := (1, 0, 0)
  plaque := ringColumnSquare
  boundary_covered top a ha := by
    rw [boundary_ringColumn A top V V'] at ha
    have hp : ∀ r e, ringColumnStrand r (level e) =
        (1 / 2, ringPlace (ringEndPlace r e), ringLevel (ringColumnHeight r (level e))) :=
      fun r e => Prod.ext (ringColumn_still r e).self_of_nhds.1
        (Prod.ext (congrArg ringPlace (ringColumn_still r e).self_of_nhds.2) rfl)
    cases top <;> simp at ha <;> rcases ha with rfl | rfl
    · refine ⟨((0 : Fin 8), false), ⟨rfl, by decide⟩, ?_⟩
      rw [hp]
      norm_num [ringEndPlace, ringPlace, ringLevel, ringColumnHeight, Fin.ext_iff, ringIndex,
        RingRibbon.levels, ringStart, level]
    · refine ⟨((1 : Fin 8), false), ⟨rfl, by decide⟩, ?_⟩
      rw [hp]
      norm_num [ringEndPlace, ringPlace, ringLevel, ringColumnHeight, Fin.ext_iff, level]
    · refine ⟨((3 : Fin 8), true), ⟨rfl, by decide⟩, ?_⟩
      rw [hp]
      norm_num [ringEndPlace, ringPlace, ringLevel, ringColumnHeight, Fin.ext_iff, ringIndex,
        RingRibbon.levels, ringStart, level]
    · refine ⟨((6 : Fin 8), true), ⟨rfl, by decide⟩, ?_⟩
      rw [hp]
      norm_num [ringEndPlace, ringPlace, ringLevel, ringColumnHeight, Fin.ext_iff, ringIndex,
        RingRibbon.levels, ringStart, level]
  plaque_upward c q _ := by
    obtain ⟨-, -, -, -, h2, -⟩ := ringColumnRect_bounds c
    erw [fderiv_ringColumnSquare]
    simp only [mul_one]
    exact div_pos (by linarith) (by norm_num)
  strand_contDiff := contDiff_ringColumnStrand
  framing_contDiff _ := contDiff_const
  plaque_contDiff c :=
    contDiff_const.prodMk ((((contDiff_const.add (contDiff_const.mul contDiff_fst)).add
      contDiff_const).div_const _).prodMk
      (((contDiff_const.add (contDiff_const.mul contDiff_snd)).add contDiff_const).div_const _))
  framing_independent r s hs := by
    rw [LinearIndependent.pair_iff]
    intro a b e
    have ha : a = 0 := by
      by_contra ha
      have e2 : (deriv (ringColumnStrand r) s).2.1 = 0 ∧
          (deriv (ringColumnStrand r) s).2.2 = 0 := by
        have k1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
        have k2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
        simp [ha] at k1 k2
        exact ⟨k1, k2⟩
      exact ringColumn_velocity r s hs e2
    exact ⟨ha, by simpa [ha] using congrArg Prod.fst e⟩
  plaque_immersion c q _ := by
    obtain ⟨-, h1, -, -, h2, -⟩ := ringColumnRect_bounds c
    intro v w e
    erw [fderiv_ringColumnSquare, fderiv_ringColumnSquare] at e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (mul_left_cancel₀ (div_ne_zero (sub_pos.2 h1).ne' (by norm_num)) e.2.1)
      (mul_left_cancel₀ (div_ne_zero (sub_pos.2 h2).ne' (by norm_num)) e.2.2)
  annular_periodic r hr := by simp [ringColumnGraph] at hr
  strand_injective r r' s s' hs hs' e := by
    obtain ⟨h1, h2⟩ := ringColumnStrand_injective hs hs' e
    exact ⟨h1, Or.inl h2⟩
  plaque_injective c c' q q' hq hq' e := ringColumnSquare_injective hq hq' e
  strand_plaque r c s q hs hq e := ringColumnStrand_square hs hq e
  legs_attached c top := by
    obtain ⟨h1, h2, h3⟩ := ringLegPlace_spec c top
    refine ⟨ringLegPlace c top, List.Pairwise.sortedLT h1, h2,
      List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun b hb => ?_)⟩
    exact isLegAt_ringColumn h3 hb
  strand_mem_openCube r s hs hf := ringColumnStrand_mem_openCube hs fun b hb =>
    hf b ((isFree_ringColumn _).2 hb)
  plaque_mem_openCube c q hq := ringColumnSquare_mem_openCube c hq
  free_end b hb := by
    obtain ⟨r, e⟩ := b
    have hev : ∀ᶠ s in 𝓝[Icc 0 1] (level e : ℝ), (ringColumnStrand r s).1 = 1 / 2 ∧
        (ringColumnStrand r s).2.1 = ringPlace (ringEndPlace r e) :=
      mem_nhdsWithin_of_mem_nhds ((ringColumn_still r e).mono fun s hs =>
        ⟨hs.1, congrArg ringPlace hs.2⟩)
    have hp : ringColumnStrand r (level e) =
        (1 / 2, ringPlace (ringEndPlace r e), ringLevel (ringColumnHeight r (level e))) :=
      Prod.ext (ringColumn_still r e).self_of_nhds.1
        (Prod.ext (congrArg ringPlace (ringColumn_still r e).self_of_nhds.2) rfl)
    have key : ∀ top Y (X : C),
        ((1 / 2, Y), (1, 0), X, true) ∈ (if top then RibbonDiagramB.boundary (up A ⊗ up A)
          else RibbonDiagramB.boundary (up V ⊗ up V')).pts →
        (ringColumnColouring A V V' h).ribbon r = X → ringColumnGraph.upward (r, e) top = true →
        ringPlace (ringEndPlace r e) = Y → ringLevel (ringColumnHeight r (level e)) = level top →
        ∃ top, ∃ a ∈ (if top then RibbonDiagramB.boundary (up A ⊗ up A)
            else RibbonDiagramB.boundary (up V ⊗ up V')).pts,
          (ringColumnColouring A V V' h).ribbon r = a.2.2.1 ∧
            a.2.2.2 = ringColumnGraph.upward (r, e) top ∧
            IsVerticalEnd (ringColumnStrand r) (fun _ => (1, 0, 0)) e top a.1 a.2.1 :=
      fun top Y X ha hX hu hY hl => ⟨top, _, ha, hX, hu.symm, by rw [hp, hY, hl], rfl,
        hev.mono fun s hs => ⟨hs.1, hs.2.trans hY, rfl⟩⟩
    have hcases := (isFree_ringColumn (r, e)).1 hb
    rw [ringFreeEnds] at hcases
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine key false (1 / 4) V (by rw [boundary_ringColumn]; simp) rfl rfl ?_ ?_ <;>
        norm_num [ringEndPlace, ringPlace, ringLevel, ringColumnHeight, Fin.ext_iff, ringIndex,
          RingRibbon.levels, ringStart, level]
    · refine key false (3 / 4) V' (by rw [boundary_ringColumn]; simp) rfl rfl ?_ ?_ <;>
        norm_num [ringEndPlace, ringPlace, ringLevel, ringColumnHeight, Fin.ext_iff, level]
    · refine key true (1 / 4) A (by rw [boundary_ringColumn]; simp) rfl rfl ?_ ?_ <;>
        norm_num [ringEndPlace, ringPlace, ringLevel, ringColumnHeight, Fin.ext_iff, ringIndex,
          RingRibbon.levels, ringStart, level]
    · refine key true (3 / 4) A (by rw [boundary_ringColumn]; simp) rfl rfl ?_ ?_ <;>
        norm_num [ringEndPlace, ringPlace, ringLevel, ringColumnHeight, Fin.ext_iff, ringIndex,
          RingRibbon.levels, ringStart, level]

end DefectTQFT.FRS

end
