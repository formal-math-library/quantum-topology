/-
The picture of the two caps moved onto the squashed picture.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.HandlePicture.Cap
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Mathlib.Topology.Order.Compact

/-!
# The picture of the two caps on curved lines

Squashing turns the vertical line over `x` in a cap, of half length `√(1 - x²)`, into a line
ending on the chord.  So the squashed picture is the picture of the two caps with each side moved
towards the middle by `(1 - √(1 - x²)) / 3` in the column, up to a reparametrisation of the
vertical ends.  Above the middle coupon the move increases along the verticals, so it is an
isotopy.

## Main definitions

* `DefectTQFT.FRS.capDrop x`: `1 - √(1 - x²)`, continued smoothly.
* `DefectTQFT.FRS.sideWeight h w`, `DefectTQFT.FRS.columnShift h`: the move.

## Main results

* `DefectTQFT.FRS.exists_shifted_picture`: the moved picture has the value of the picture.
* `DefectTQFT.FRS.columnShift_capGrid`: a point of a cap goes where the squashed point lies.
* `DefectTQFT.FRS.image_columnShift_upper`, `DefectTQFT.FRS.image_columnShift_lower`: the
  vertical segments to the ends go onto vertical segments to the ends.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open MonotoneInterpolation (switch switch_of_le switch_of_ge switch_nonneg switch_le_one
  contDiff_switch monotone_switch)
open scoped ContDiff Topology Real

universe v u

noncomputable section

namespace DefectTQFT.FRS

/-- The drop `1 - √(1 - x²)` of a line under the circle, continued smoothly beyond
`x² = 2/3`. -/
def capDrop (x : ℝ) : ℝ :=
  1 - √(1 - x ^ 2 * (1 - switch (2 / 3) (3 / 4) (x ^ 2)))

/-- The side of a height in units of a fortieth, `0` near the middle and near the ends. -/
def sideWeight (h w : ℝ) : ℝ :=
  switch (20 + 2 * h) (20 + 3 * h) w * (1 - switch 36 (79 / 2) w) -
    switch (20 + 2 * h) (20 + 3 * h) (40 - w) * (1 - switch 36 (79 / 2) (40 - w))

/-- The move of the picture onto the squashed one: towards the middle by the drop. -/
def columnShift (h : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, p.2.2 - sideWeight h (40 * p.2.2) * (capDrop (8 / 5 * (p.2.1 - 1 / 2)) / 3))

/-- A cut off which is `1` on `[a, 1 - a]` and `0` outside the open unit interval. -/
def columnCut (a d : ℝ) : ℝ :=
  switch 0 a d * (1 - switch (1 - a) 1 d)

/-- The move through time, cut off outside the cube. -/
def columnMove (h a t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1, p.2.2 - t * (columnCut (1 / 4) p.1 * columnCut a p.2.1) *
    (sideWeight h (40 * p.2.2) * (capDrop (8 / 5 * (p.2.1 - 1 / 2)) / 3)))

theorem contDiff_capDrop : ContDiff ℝ ∞ capDrop := by
  refine contDiff_const.sub (ContDiff.sqrt ?_ fun x => ?_)
  · exact contDiff_const.sub ((contDiff_id.pow 2).mul (contDiff_const.sub
      ((contDiff_switch _ _).comp (contDiff_id.pow 2))))
  · have h0 := switch_nonneg (2 / 3) (3 / 4) (x ^ 2)
    have h1 := switch_le_one (2 / 3) (3 / 4) (x ^ 2)
    rcases le_or_gt (3 / 4) (x ^ 2) with hx | hx
    · simp [switch_of_ge (show (2 / 3 : ℝ) < 3 / 4 by norm_num) hx]
    · nlinarith [sq_nonneg x]

theorem capDrop_eq {x : ℝ} (hx : x ^ 2 ≤ 2 / 3) : capDrop x = 1 - √(1 - x ^ 2) := by
  rw [capDrop, switch_of_le (by norm_num) hx, sub_zero, mul_one]

theorem capDrop_zero : capDrop 0 = 0 := by
  simp [capDrop]

theorem capDrop_nonneg (x : ℝ) : 0 ≤ capDrop x := by
  rw [capDrop, sub_nonneg, Real.sqrt_le_one]
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 (switch_le_one (2 / 3) (3 / 4) (x ^ 2)))]

theorem contDiff_sideWeight (h : ℝ) : ContDiff ℝ ∞ (sideWeight h) := by
  have e : ContDiff ℝ ∞ fun w : ℝ => 40 - w := contDiff_const.sub contDiff_id
  exact ((contDiff_switch _ _).mul (contDiff_const.sub (contDiff_switch _ _))).sub
    (((contDiff_switch _ _).comp e).mul (contDiff_const.sub ((contDiff_switch _ _).comp e)))

variable {h w : ℝ}

theorem sideWeight_reflect : sideWeight h (40 - w) = -sideWeight h w := by
  simp only [sideWeight, sub_sub_cancel]
  ring

theorem sideWeight_middle (hh : 0 < h) (hw : |w - 20| ≤ 2 * h) : sideWeight h w = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hw
  rw [sideWeight, switch_of_le (by linarith) (by linarith),
    switch_of_le (t := 40 - w) (by linarith) (by linarith)]
  ring

theorem sideWeight_upper (hh : 0 < h) (hw : 20 + 3 * h ≤ w) :
    sideWeight h w = 1 - switch 36 (79 / 2) w := by
  rw [sideWeight, switch_of_ge (by linarith) hw,
    switch_of_le (t := 40 - w) (by linarith) (by linarith)]
  ring

theorem sideWeight_ends (hh : 0 < h) (hw : w ≤ 1 / 2 ∨ 79 / 2 ≤ w) : sideWeight h w = 0 := by
  have key : ∀ v : ℝ, 79 / 2 ≤ v → sideWeight h v = 0 := fun v hv => by
    rw [sideWeight, switch_of_ge (a := 36) (by norm_num) hv,
      switch_of_le (t := 40 - v) (by linarith) (by linarith)]
    ring
  rcases hw with hw | hw
  · rw [← neg_eq_zero, ← sideWeight_reflect]
    exact key _ (by linarith)
  · exact key _ hw

/-- On one side the moved heights increase and stay on it. -/
theorem shifted_upper (hh : 0 < h) {c w w' : ℝ} (hc : 0 ≤ c) (hw : 20 + 3 * h ≤ w)
    (hlt : w < w') : w - c * sideWeight h w < w' - c * sideWeight h w' := by
  rw [sideWeight_upper hh hw, sideWeight_upper hh (hw.trans hlt.le)]
  nlinarith [mul_le_mul_of_nonneg_left
    (monotone_switch (show (36 : ℝ) < 79 / 2 by norm_num) hlt.le) hc]

/-- Where the points of a picture may lie, by the sideways coordinate and the height. -/
def IsShiftable (h : ℝ) (p : ℝ × ℝ × ℝ) : Prop :=
  p.2.1 = 1 / 2 ∨ |40 * p.2.2 - 20| ≤ h ∨
    3 * h + 40 / 3 * capDrop (8 / 5 * (p.2.1 - 1 / 2)) < |40 * p.2.2 - 20|

/-- The move in the height at a point. -/
theorem shifted_injective (hh : 0 < h) {p p' : ℝ × ℝ × ℝ} (hp : IsShiftable h p)
    (hp' : IsShiftable h p') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hy : p.2.1 = p'.2.1)
    (he : p.2.2 - t * (sideWeight h (40 * p.2.2) * (capDrop (8 / 5 * (p.2.1 - 1 / 2)) / 3)) =
      p'.2.2 - t * (sideWeight h (40 * p'.2.2) * (capDrop (8 / 5 * (p'.2.1 - 1 / 2)) / 3))) :
    p.2.2 = p'.2.2 := by
  rw [← hy] at he
  by_cases hm : p.2.1 = 1 / 2
  · simpa [hm, capDrop_zero] using he
  obtain ⟨c, hc, hcD, hw⟩ : ∃ c, 0 ≤ c ∧ c ≤ 40 / 3 * capDrop (8 / 5 * (p.2.1 - 1 / 2)) ∧
      40 * p.2.2 - c * sideWeight h (40 * p.2.2) =
        40 * p'.2.2 - c * sideWeight h (40 * p'.2.2) :=
    ⟨t * (40 / 3 * capDrop (8 / 5 * (p.2.1 - 1 / 2))),
      mul_nonneg ht.1 (mul_nonneg (by norm_num) (capDrop_nonneg _)),
      mul_le_of_le_one_left (mul_nonneg (by norm_num) (capDrop_nonneg _)) ht.2,
      by linear_combination 40 * he⟩
  have hd0 : 0 ≤ 40 / 3 * capDrop (8 / 5 * (p.2.1 - 1 / 2)) :=
    mul_nonneg (by norm_num) (capDrop_nonneg _)
  have cases' : ∀ x, IsShiftable h (1 / 2, p.2.1, x) →
      (|40 * x - 20| ≤ h ∧ 40 * x - c * sideWeight h (40 * x) = 40 * x) ∨
      (20 + 3 * h ≤ 40 * x ∧ 20 + h < 40 * x - c * sideWeight h (40 * x)) ∨
      (20 + 3 * h ≤ 40 - 40 * x ∧ 20 + h < 40 - 40 * x - c * sideWeight h (40 - 40 * x)) := by
    rintro x (hx | hx | hx)
    · exact absurd hx hm
    · exact Or.inl ⟨hx, by rw [sideWeight_middle hh (hx.trans (by linarith)), mul_zero, sub_zero]⟩
    · simp only at hx
      rcases le_total 0 (40 * x - 20) with hs | hs
      · rw [abs_of_nonneg hs] at hx
        refine Or.inr (Or.inl ⟨by linarith, ?_⟩)
        rw [sideWeight_upper hh (by linarith)]
        nlinarith [switch_nonneg 36 (79 / 2) (40 * x)]
      · rw [abs_of_nonpos hs] at hx
        refine Or.inr (Or.inr ⟨by linarith, ?_⟩)
        rw [sideWeight_upper hh (by linarith)]
        nlinarith [switch_nonneg 36 (79 / 2) (40 - 40 * x)]
  have h1 := cases' p.2.2 hp
  have h2 := cases' p'.2.2 (hy ▸ hp' : IsShiftable h (1 / 2, p.2.1, p'.2.2))
  by_contra hne
  rw [sideWeight_reflect] at h1 h2
  rcases h1 with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩ <;> rcases h2 with ⟨b, b'⟩ | ⟨b, b'⟩ | ⟨b, b'⟩
  · exact hne (by linarith)
  all_goals try (linarith [abs_le.1 a])
  all_goals try (linarith [abs_le.1 b])
  all_goals try linarith
  all_goals rcases lt_or_gt_of_ne hne with hlt | hlt
  · linarith [shifted_upper hh hc a (show 40 * p.2.2 < 40 * p'.2.2 by linarith)]
  · linarith [shifted_upper hh hc b (show 40 * p'.2.2 < 40 * p.2.2 by linarith)]
  all_goals
    have k1 := fun (e : 40 - 40 * p'.2.2 < 40 - 40 * p.2.2) => shifted_upper hh hc b e
    have k2 := fun (e : 40 - 40 * p.2.2 < 40 - 40 * p'.2.2) => shifted_upper hh hc a e
    simp only [sideWeight_reflect] at k1 k2
  · linarith [k1 (by linarith)]
  · linarith [k2 (by linarith)]

theorem contDiff_columnShift (h : ℝ) : ContDiff ℝ ∞ (columnShift h) := by
  refine contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_snd.snd.sub ?_))
  exact ((contDiff_sideWeight h).comp (contDiff_const.mul contDiff_snd.snd)).mul
    ((contDiff_capDrop.comp (contDiff_const.mul (contDiff_snd.fst.sub contDiff_const))).div_const _)

theorem contDiff_columnMove (h a : ℝ) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => columnMove h a z.1 z.2 := by
  have hc : ∀ b : ℝ, ContDiff ℝ ∞ (columnCut b) := fun b =>
    (contDiff_switch _ _).mul (contDiff_const.sub (contDiff_switch _ _))
  refine contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk (contDiff_snd.snd.snd.sub ?_))
  exact (contDiff_fst.mul (((hc _).comp contDiff_snd.fst).mul
    ((hc a).comp contDiff_snd.snd.fst))).mul
      (((contDiff_sideWeight h).comp (contDiff_const.mul contDiff_snd.snd.snd)).mul
        ((contDiff_capDrop.comp
          (contDiff_const.mul (contDiff_snd.snd.fst.sub contDiff_const))).div_const _))

theorem columnCut_of_mem {a d : ℝ} (ha : 0 < a) (hd : d ∈ Icc a (1 - a)) : columnCut a d = 1 := by
  rw [columnCut, switch_of_ge ha hd.1, switch_of_le (by linarith) hd.2]
  ring

theorem columnCut_of_notMem {a d : ℝ} (ha : 0 < a) (hd : d ∉ Ioo (0 : ℝ) 1) :
    columnCut a d = 0 := by
  rcases not_and_or.1 hd with h | h <;> rw [not_lt] at h
  · rw [columnCut, switch_of_le ha h, zero_mul]
  · rw [columnCut, switch_of_ge (a := 1 - a) (by linarith) h, sub_self, mul_zero]

/-- The move through time fixes what is outside the cube. -/
theorem columnMove_eq_self {a : ℝ} (hh : 0 < h) (ha : 0 < a) (t : ℝ) {p : ℝ × ℝ × ℝ}
    (hp : p ∉ openCube) : columnMove h a t p = p := by
  refine Prod.ext rfl (Prod.ext rfl (sub_eq_self.2 ?_))
  by_cases h1 : p.1 ∈ Ioo (0 : ℝ) 1
  · by_cases h2 : p.2.1 ∈ Ioo (0 : ℝ) 1
    · have h3 : p.2.2 ∉ Ioo (0 : ℝ) 1 := fun h3 => hp ⟨⟨h1, h2⟩, h3⟩
      rw [sideWeight_ends hh]
      · ring
      · rcases not_and_or.1 h3 with h | h <;> rw [not_lt] at h <;> [left; right] <;> linarith
    · rw [columnCut_of_notMem ha h2]
      ring
  · rw [columnCut_of_notMem (by norm_num) h1]
    ring

/-- At a shiftable point the height after a partial move grows with the height. -/
theorem shifted_deriv_pos (hh : 0 < h) {p : ℝ × ℝ × ℝ} (hp : IsShiftable h p) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃ k > (0 : ℝ), HasDerivAt
      (fun z => z - t * (sideWeight h (40 * z) * (capDrop (8 / 5 * (p.2.1 - 1 / 2)) / 3))) k
      p.2.2 := by
  set c := t * (capDrop (8 / 5 * (p.2.1 - 1 / 2)) / 3) with hc
  have hc0 : 0 ≤ c := mul_nonneg ht.1 (div_nonneg (capDrop_nonneg _) (by norm_num))
  have hw : HasDerivAt (sideWeight h) (deriv (sideWeight h) (40 * p.2.2)) (40 * p.2.2) :=
    ((contDiff_sideWeight h).differentiable (by simp) _).hasDerivAt
  refine ⟨1 - c * (deriv (sideWeight h) (40 * p.2.2) * 40), ?_, ?_⟩
  · by_cases hm : p.2.1 = 1 / 2
    · simp [hc, hm, capDrop_zero]
    rcases hp.resolve_left hm with hp | hp
    · have e : sideWeight h =ᶠ[𝓝 (40 * p.2.2)] fun _ => 0 := by
        filter_upwards [(isOpen_lt (by fun_prop : Continuous fun w : ℝ => |w - 20|)
          continuous_const).mem_nhds (show |40 * p.2.2 - 20| < 2 * h by linarith)] with w hw'
        exact sideWeight_middle hh hw'.le
      rw [e.deriv_eq, deriv_const]
      norm_num
    · have hd := mul_nonneg (show (0 : ℝ) ≤ 40 / 3 by norm_num)
        (capDrop_nonneg (8 / 5 * (p.2.1 - 1 / 2)))
      have hs : ∀ v, 20 + 3 * h < v → deriv (sideWeight h) v ≤ 0 := fun v hv => by
        have e : sideWeight h =ᶠ[𝓝 v] fun w => 1 - switch 36 (79 / 2) w := by
          filter_upwards [lt_mem_nhds hv] with w hw' using sideWeight_upper hh hw'.le
        rw [e.deriv_eq, deriv_const_sub]
        linarith [MonotoneInterpolation.deriv_switch_nonneg
          (show (36 : ℝ) < 79 / 2 by norm_num) v]
      have key : deriv (sideWeight h) (40 * p.2.2) ≤ 0 := by
        rcases le_total 0 (40 * p.2.2 - 20) with hsg | hsg
        · rw [abs_of_nonneg hsg] at hp
          exact hs _ (by linarith)
        · rw [abs_of_nonpos hsg] at hp
          rw [show sideWeight h = fun w => -sideWeight h (40 - w) from
            funext fun w => by rw [sideWeight_reflect, neg_neg], deriv.fun_neg,
            deriv_comp_const_sub, neg_neg]
          exact hs _ (by linarith)
      nlinarith [mul_nonneg hc0 (neg_nonneg.2 key)]
  · have h1 : HasDerivAt (fun z => sideWeight h (40 * z))
        (deriv (sideWeight h) (40 * p.2.2) * 40) p.2.2 :=
      hw.comp p.2.2 (by simpa using (hasDerivAt_id p.2.2).const_mul (40 : ℝ))
    have h2 := (hasDerivAt_id p.2.2).sub (h1.const_mul c)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, id_eq, hc]
    ring


/-- **Where a point of a cap goes**: the distance `1 - ζ` to the middle becomes
`√(1 - x²) - ζ`, as under squashing by a profile that is affine above the chord. -/
theorem columnShift_capGrid (hh : 0 < h) (b : Bool) (t : ℝ) {p : ℝ × ℝ} (hx : p.1 ^ 2 ≤ 2 / 3)
    (hζ : p.2 ∈ Icc (0 : ℝ) 1) (hout : p.1 = 0 ∨ 3 * h ≤ 40 / 3 * (1 - p.2)) :
    columnShift h (t, (capGrid b p).1 / 40, (capGrid b p).2 / 40) =
      (t, (capGrid b p).1 / 40, 1 / 2 + side b * (√(1 - p.1 ^ 2) - p.2) / 3) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [columnShift, capGrid]
  rw [show 8 / 5 * ((20 + 25 * p.1) / 40 - 1 / 2) = p.1 by ring, capDrop_eq hx,
    mul_div_cancel₀ _ (by norm_num : (40 : ℝ) ≠ 0)]
  rcases hout with h0 | h0
  · simp only [h0]
    norm_num
    ring
  · have e : sideWeight h (20 + 40 / 3 * (1 - p.2)) = 1 := by
      rw [sideWeight_upper hh (by linarith), switch_of_le (by norm_num) (by linarith [hζ.1]),
        sub_zero]
    cases b
    · rw [show 20 + side false * (40 / 3 * (1 - p.2)) = 40 - (20 + 40 / 3 * (1 - p.2)) by
        simp [side]; ring, sideWeight_reflect, e]
      simp [side]
      ring
    · rw [show 20 + side true * (40 / 3 * (1 - p.2)) = 20 + 40 / 3 * (1 - p.2) by simp [side], e]
      simp [side]
      ring

/-- A vertical segment to the top goes onto a vertical segment to the top. -/
theorem image_columnShift_upper (hh : 0 < h) {y z : ℝ} (t : ℝ) (hz : 20 + 3 * h ≤ 40 * z)
    (hz1 : z ≤ 1) : (fun x => columnShift h (t, y, x)) '' Icc z 1 =
      (fun x => (t, y, x)) '' Icc (columnShift h (t, y, z)).2.2 1 := by
  have hc := contDiff_columnShift h
  have h1 : (columnShift h (t, y, 1)).2.2 = 1 := by
    simp [columnShift, sideWeight_ends hh (Or.inr (show (79 / 2 : ℝ) ≤ 40 by norm_num))]
  have hm : MonotoneOn (fun x => (columnShift h (t, y, x)).2.2) (Icc z 1) := by
    intro x hx x' hx' hxx'
    rcases eq_or_lt_of_le hxx' with rfl | hlt
    · exact le_rfl
    · have := shifted_upper hh (mul_nonneg (show (0 : ℝ) ≤ 40 / 3 by norm_num)
        (capDrop_nonneg (8 / 5 * (y - 1 / 2)))) (show 20 + 3 * h ≤ 40 * x by linarith [hx.1])
        (show 40 * x < 40 * x' by linarith)
      simp only [columnShift]
      linarith
  have := ContinuousOn.image_Icc_of_monotoneOn hz1 (hc.continuous.comp
    (continuous_const.prodMk (continuous_const.prodMk continuous_id))).snd.snd.continuousOn hm
  simp only [Function.comp_apply, id_eq, h1] at this
  rw [← this, image_image]
  rfl

/-- A vertical segment to the bottom goes onto a vertical segment to the bottom. -/
theorem image_columnShift_lower (hh : 0 < h) {y z : ℝ} (t : ℝ) (hz : 40 * z ≤ 20 - 3 * h)
    (hz0 : 0 ≤ z) : (fun x => columnShift h (t, y, x)) '' Icc 0 z =
      (fun x => (t, y, x)) '' Icc 0 (columnShift h (t, y, z)).2.2 := by
  have hr : ∀ x, (columnShift h (t, y, 1 - x)).2.2 = 1 - (columnShift h (t, y, x)).2.2 := by
    intro x
    simp only [columnShift, mul_sub, mul_one, sideWeight_reflect]
    ring
  have key := image_columnShift_upper (y := y) hh t (z := 1 - z) (by linarith) (by linarith)
  rw [hr] at key
  have e1 : Icc 0 z = (fun x => 1 - x) '' Icc (1 - z) 1 := by
    rw [image_const_sub_Icc, sub_self, sub_sub_cancel]
  have e2 : Icc 0 (columnShift h (t, y, z)).2.2 =
      (fun x => 1 - x) '' Icc (1 - (columnShift h (t, y, z)).2.2) 1 := by
    rw [image_const_sub_Icc, sub_self, sub_sub_cancel]
  rw [e1, e2, image_image, image_image]
  have e3 : ∀ x, columnShift h (t, y, 1 - x) =
      (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, 1 - p.2.2)) (columnShift h (t, y, x)) := fun x =>
    Prod.ext rfl (Prod.ext rfl (hr x))
  simp only [e3]
  rw [← image_image (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, 1 - p.2.2)), key, image_image]

section Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The points of a diagram lie over the open unit interval sideways. -/
theorem support_across_mem {A B : Boundary C} (D : Diagram A B) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ D.support) : p.2.1 ∈ Ioo (0 : ℝ) 1 := by
  rcases hp with hp | hp <;> simp only [mem_iUnion, mem_image] at hp
  · obtain ⟨i, s, hs, rfl⟩ := hp
    by_cases hf : ∃ e, D.graph.IsFree (i, e) ∧ s = level e
    · obtain ⟨e, he, rfl⟩ := hf
      obtain ⟨top, a, ha, -, -, h, -⟩ := D.free_end (i, e) he
      have hm : a.1 ∈ openSquare := by
        cases top
        exacts [A.mem_openSquare a ha, B.mem_openSquare a ha]
      show (D.strand i (level e)).2.1 ∈ _
      rw [show D.strand i (level e) = _ from h]
      exact hm.2
    · push Not at hf
      exact (D.strand_mem_openCube i s hs hf).1.2
  · obtain ⟨c, q, hq, rfl⟩ := hp
    exact (D.plaque_mem_openCube c q hq).1.2

variable {M N U U' : C} {f' : N ⊗ U' ⟶ M} {g : (U'ᘁ : C) ⟶ U} {f : M ⊗ U ⟶ N} {r : ℝ → ℝ}
  {q : Bool → ℝ → ℝ} {a : ℝ}

/-- A point of a cap with room below the circle is shiftable. -/
theorem isShiftable_capGrid {Q : ℝ} (hQ : Q ≤ 1) {b : Bool} {p : ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2 ^ 2 ≤ Q) (hh : 3 * h < 20 / 3 * (1 - Q))
    (hy : (capGrid b p).1 / 40 ∈ Ioo (0 : ℝ) 1) :
    IsShiftable h (1 / 2, (capGrid b p).1 / 40, (capGrid b p).2 / 40) := by
  refine Or.inr (Or.inr ?_)
  simp only [capGrid, mem_Ioo] at hy ⊢
  have hx : p.1 ^ 2 ≤ 2 / 3 := by nlinarith
  have hR : √(1 - p.1 ^ 2) ^ 2 = 1 - p.1 ^ 2 := Real.sq_sqrt (by linarith)
  have hR0 := Real.sqrt_nonneg (1 - p.1 ^ 2)
  have hR1 : √(1 - p.1 ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [sq_nonneg p.1])
  have hp1 : p.2 ≤ 1 := by nlinarith [sq_nonneg p.1]
  have key : 3 * h < 40 / 3 * (√(1 - p.1 ^ 2) - p.2) := by
    rcases le_total p.2 0 with h0 | h0
    · nlinarith
    · have hRp : p.2 ≤ √(1 - p.1 ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
      nlinarith [mul_nonneg (sub_nonneg.2 hRp)
        (show 0 ≤ 2 - √(1 - p.1 ^ 2) - p.2 by linarith)]
  rw [mul_div_cancel₀ _ (by norm_num : (40 : ℝ) ≠ 0),
    show 8 / 5 * ((20 + 25 * p.1) / 40 - 1 / 2) = p.1 by ring, capDrop_eq hx, add_sub_cancel_left,
    abs_mul, show |side b| = 1 by cases b <;> simp [side], one_mul,
    abs_of_nonneg (by nlinarith : (0 : ℝ) ≤ 40 / 3 * (1 - p.2))]
  linarith

/-- **The picture is shiftable when the coupon of the handle is thin.** -/
theorem exists_shiftable (hr : IsLineRadius r) (hq : ∀ b, IsLegCot b (q b)) :
    ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Ioc 0 τ₀, ∀ (a : ℝ) (T : Diagram (stripEnds M N) (stripEnds M N)),
      T.shape = (pictureCurves r q a τ).shape (handleColouring f' g f) →
        ∀ p ∈ T.support, p.1 = 1 / 2 ∧ IsShiftable (handleHalf r τ) p := by
  have hper : Function.Periodic r π := fun φ => by
    rw [← hr.neg φ, ← hr.mirror (-φ), sub_neg_eq_add, add_comm]
  obtain ⟨φ₀, -, hφ₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := π)).exists_isMaxOn
    (nonempty_Icc.2 Real.pi_pos.le) hr.smooth.continuous.continuousOn
  have hmax : ∀ φ, r φ ≤ r φ₀ := fun φ => by
    obtain ⟨ψ, hψ, he⟩ := hper.exists_mem_Ico₀ Real.pi_pos φ
    exact he ▸ hφ₀ (Ico_subset_Icc_self hψ)
  obtain ⟨m, hm0, hm1, hmr, hm⟩ : ∃ m, 4 / 5 ≤ m ∧ m < 1 ∧ (∀ φ, r φ ≤ m) ∧
      ∀ φ, 1 - (1 - r φ) / 4 ≤ m :=
    ⟨max (4 / 5) (1 - (1 - r φ₀) / 4), le_max_left _ _,
      max_lt (by norm_num) (by linarith [(hr.mem φ₀).2]),
      fun φ => le_trans (by linarith [hmax φ, (hr.mem φ₀).2]) (le_max_right _ _),
      fun φ => le_trans (by linarith [hmax φ]) (le_max_right _ _)⟩
  have hm2 : m ^ 2 < 1 := by nlinarith
  refine ⟨(1 - m ^ 2) / 7, by linarith, fun τ hτ a T hT => ?_⟩
  rw [← T.ofShape_eq _ hT]
  set T₀ := T.ofShape _ hT
  set h₀ := handleHalf r τ with hh₀
  have hroom : 3 * h₀ < 20 / 3 * (1 - m ^ 2) := by
    have h1 : h₀ ≤ 40 / 3 * τ := by
      simp only [hh₀, handleHalf]
      nlinarith [(hr.mem (π / 2)).1, hτ.1]
    linarith [hτ.2]
  have hy := fun {p} => support_across_mem T₀ (p := p)
  have hside : ∀ (b : Bool) (x : ℝ × ℝ), x.1 ^ 2 + x.2 ^ 2 ≤ m ^ 2 →
      (1 / 2, (capGrid b x).1 / 40, (capGrid b x).2 / 40) ∈ T₀.support →
      IsShiftable h₀ (1 / 2, (capGrid b x).1 / 40, (capGrid b x).2 / 40) := fun b x hx hmem =>
    isShiftable_capGrid hm2.le hx hroom (hy hmem)
  have hleg : ∀ (b : Bool) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      ((1 / 2 : ℝ), (capGrid b (legPoint r (q b (legDepth b τ s)) (legDepth b τ s))).1 / 40,
        (capGrid b (legPoint r (q b (legDepth b τ s)) (legDepth b τ s))).2 / 40) ∈ T₀.support →
      IsShiftable h₀
        (1 / 2, (capGrid b (legPoint r (q b (legDepth b τ s)) (legDepth b τ s))).1 / 40,
        (capGrid b (legPoint r (q b (legDepth b τ s)) (legDepth b τ s))).2 / 40) := by
    intro b s hs hmem
    set t := legDepth b τ s
    rcases le_or_gt t (1 / 4) with ht | ht
    · refine Or.inl ?_
      simp only [(hq b).vertical t ht, legPoint_zero, capGrid]
      norm_num
    · have ht1 : t ≤ 1 := by
        have hb : legEnd b ≤ 4 / 5 := by cases b <;> norm_num [legEnd]
        simp only [t, legDepth]
        nlinarith [hs.1, hs.2, hτ.1, hτ.2]
      refine hside b _ ?_ hmem
      obtain ⟨h1, -, h3⟩ := hr.radius_pos (t := t) ⟨by linarith, ht1⟩ (cotAngle (q b t))
      have h4 : 1 - t * (1 - r (cotAngle (q b t))) ≤ m := le_trans
        (by nlinarith [(hr.mem (cotAngle (q b t))).2]) (hm (cotAngle (q b t)))
      simp only [legPoint, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      nlinarith
  have harch : ∀ (b : Bool) (φ : ℝ),
      ((1 / 2 : ℝ), (capGrid b (capArchPoint r φ)).1 / 40, (capGrid b (capArchPoint r φ)).2 / 40) ∈
        T₀.support →
      IsShiftable h₀ (1 / 2, (capGrid b (capArchPoint r φ)).1 / 40,
        (capGrid b (capArchPoint r φ)).2 / 40) := by
    intro b φ hmem
    refine hside b _ ?_ hmem
    simp only [capArchPoint, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    nlinarith [hmr φ, (hr.mem φ).1]
  intro p hp
  have hp' := hp
  rcases hp' with hp' | hp' <;> simp only [mem_iUnion, mem_image] at hp'
  · obtain ⟨i, s, hs, rfl⟩ := hp'
    refine ⟨rfl, ?_⟩
    revert i
    show ∀ i : Fin 6, ((1 / 2 : ℝ), (picturePoint r q τ i s).1 / 40,
      (picturePoint r q τ i s).2 / 40) ∈ T₀.support → IsShiftable h₀ _
    intro i
    fin_cases i
    · intro hmem
      have e : picturePoint r q τ 0 s = capGrid false (2 / 5,
          1 - 3 / 40 * (20 - s * (20 - 40 / 3 * (1 - 41 / 195)))) :=
        Prod.ext (by simp [picturePoint, capGrid]; norm_num)
          (by simp [picturePoint, capGrid, side]; ring)
      change ((1 / 2 : ℝ), (picturePoint r q τ 0 s).1 / 40, (picturePoint r q τ 0 s).2 / 40) ∈ _
        at hmem
      show IsShiftable h₀ (1 / 2, (picturePoint r q τ 0 s).1 / 40, (picturePoint r q τ 0 s).2 / 40)
      rw [e] at hmem ⊢
      exact hside false _ (by norm_num; nlinarith [hs.1, hs.2]) hmem
    · exact hleg false s hs
    · exact harch false _
    · exact hleg true s hs
    · exact harch true _
    · intro hmem
      have e : picturePoint r q τ 5 s = capGrid true (2 / 5, 1 - 3 / 40 *
          ((20 + 40 / 3 * (1 - 3 / 20)) * (1 - s) + 40 * s - 20)) :=
        Prod.ext (by simp [picturePoint, capGrid]; norm_num)
          (by simp [picturePoint, capGrid, side]; ring)
      change ((1 / 2 : ℝ), (picturePoint r q τ 5 s).1 / 40, (picturePoint r q τ 5 s).2 / 40) ∈ _
        at hmem
      show IsShiftable h₀ (1 / 2, (picturePoint r q τ 5 s).1 / 40, (picturePoint r q τ 5 s).2 / 40)
      rw [e] at hmem ⊢
      exact hside true _ (by norm_num; nlinarith [hs.1, hs.2]) hmem
  · obtain ⟨c, z, hz, rfl⟩ := hp'
    refine ⟨rfl, ?_⟩
    obtain ⟨⟨z0, z1⟩, w0, w1⟩ := hz
    revert c
    show ∀ c : Fin 3, ((1 / 2 : ℝ), (pictureCurves r q a τ).square c z) ∈ T₀.support →
      IsShiftable h₀ _
    intro c
    fin_cases c
    · intro hmem
      change ((1 / 2 : ℝ), (pictureCurves r q a τ).square (0 : Fin 3) z) ∈ _ at hmem
      show IsShiftable h₀ (1 / 2, (pictureCurves r q a τ).square (0 : Fin 3) z)
      have e : (pictureCurves r q a τ).square (0 : Fin 3) z =
          ((capGrid false (3 / 10 + 6 / 25 * z.1, 41 / 195 + (3 / 8 - 41 / 195) * z.2)).1 / 40,
            (capGrid false (3 / 10 + 6 / 25 * z.1, 41 / 195 + (3 / 8 - 41 / 195) * z.2)).2 /
              40) := by
        refine (square_gridCurves (G := handleGraph) (0 : Fin 3) z).trans ?_
        simp only [pictureBox, capGrid, side, Bool.false_eq_true, if_false]
        exact Prod.ext (by ring) (by ring)
      rw [e] at hmem ⊢
      exact hside false _ (by norm_num; nlinarith) hmem
    · intro hmem
      change ((1 / 2 : ℝ), (pictureCurves r q a τ).square (1 : Fin 3) z) ∈ _ at hmem
      refine Or.inr (Or.inl ?_)
      show |40 * ((pictureCurves r q a τ).square (1 : Fin 3) z).2 - 20| ≤ h₀
      rw [show ((pictureCurves r q a τ).square (1 : Fin 3) z).2 = _ from
        congrArg Prod.snd (square_gridCurves (G := handleGraph) (1 : Fin 3) z)]
      simp only [pictureBox, ← hh₀]
      have hpos : 0 ≤ h₀ := by
        simp only [hh₀, handleHalf]
        exact mul_nonneg (by norm_num) (mul_nonneg hτ.1.le (by linarith [(hr.mem (π / 2)).2]))
      rw [abs_le]
      constructor <;> nlinarith
    · intro hmem
      change ((1 / 2 : ℝ), (pictureCurves r q a τ).square (2 : Fin 3) z) ∈ _ at hmem
      show IsShiftable h₀ (1 / 2, (pictureCurves r q a τ).square (2 : Fin 3) z)
      have e : (pictureCurves r q a τ).square (2 : Fin 3) z =
          ((capGrid true (3 / 10 + 11 / 50 * z.1, 3 / 8 - (3 / 8 - 3 / 20) * z.2)).1 / 40,
            (capGrid true (3 / 10 + 11 / 50 * z.1, 3 / 8 - (3 / 8 - 3 / 20) * z.2)).2 / 40) := by
        refine (square_gridCurves (G := handleGraph) (2 : Fin 3) z).trans ?_
        simp only [pictureBox, capGrid, side, if_true]
        exact Prod.ext (by ring) (by ring)
      rw [e] at hmem ⊢
      exact hside true _ (by norm_num; nlinarith) hmem

/-- Away from the sides of the cube the move through time is not cut off. -/
theorem columnMove_eventuallyEq {b : ℝ} (hb : 0 < b) (t : ℝ) {p : ℝ × ℝ × ℝ} (h1 : p.1 = 1 / 2)
    (h2 : p.2.1 ∈ Ioo b (1 - b)) : columnMove h b t =ᶠ[𝓝 p] fun q => (q.1, q.2.1,
      q.2.2 - t * (sideWeight h (40 * q.2.2) * (capDrop (8 / 5 * (q.2.1 - 1 / 2)) / 3))) := by
  have e1 : ∀ᶠ q in 𝓝 p, q.1 ∈ Ioo (1 / 4 : ℝ) (1 - 1 / 4) :=
    continuous_fst.continuousAt (isOpen_Ioo.mem_nhds (by rw [h1]; norm_num))
  have e2 : ∀ᶠ q in 𝓝 p, q.2.1 ∈ Ioo b (1 - b) :=
    continuous_snd.fst.continuousAt (isOpen_Ioo.mem_nhds h2)
  filter_upwards [e1, e2] with q q1 q2
  rw [columnMove, columnCut_of_mem (by norm_num) (Ioo_subset_Icc_self q1),
    columnCut_of_mem hb (Ioo_subset_Icc_self q2)]
  simp

/-- The derivative of the move at a shiftable point keeps the orientation and the upward
direction. -/
theorem fderiv_columnMove {b : ℝ} (hh : 0 < h) (hb : 0 < b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {p : ℝ × ℝ × ℝ} (h1 : p.1 = 1 / 2) (h2 : p.2.1 ∈ Ioo b (1 - b)) (hp : IsShiftable h p) :
    ∃ k > (0 : ℝ), fderiv ℝ (columnMove h b t) p (0, 0, 1) = (0, 0, k) ∧
      det3 (fderiv ℝ (columnMove h b t) p (1, 0, 0)) (fderiv ℝ (columnMove h b t) p (0, 1, 0))
        (fderiv ℝ (columnMove h b t) p (0, 0, 1)) = k := by
  obtain ⟨k, hk, hd⟩ := shifted_deriv_pos hh hp ht
  rw [(columnMove_eventuallyEq hb t h1 h2).fderiv_eq]
  set F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => (q.1, q.2.1,
    q.2.2 - t * (sideWeight h (40 * q.2.2) * (capDrop (8 / 5 * (q.2.1 - 1 / 2)) / 3))) with hF
  have hFd : DifferentiableAt ℝ F p := by
    refine (ContDiff.differentiable ?_ (by simp : (∞ : WithTop ℕ∞) ≠ 0)).differentiableAt
    exact contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_snd.snd.sub
      (contDiff_const.mul (((contDiff_sideWeight h).comp
        (contDiff_const.mul contDiff_snd.snd)).mul ((contDiff_capDrop.comp
          (contDiff_const.mul (contDiff_snd.fst.sub contDiff_const))).div_const _)))))
  have e3 : fderiv ℝ F p (0, 0, 1) = (0, 0, k) :=
    (hFd.hasFDerivAt.comp_hasDerivAt_of_eq p.2.2 ((hasDerivAt_const p.2.2 p.1).prodMk
      ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))) rfl).unique
        ((hasDerivAt_const p.2.2 p.1).prodMk ((hasDerivAt_const p.2.2 p.2.1).prodMk hd))
  have e1 : fderiv ℝ F p (1, 0, 0) = (1, 0, 0) :=
    (hFd.hasFDerivAt.comp_hasDerivAt_of_eq p.1 ((hasDerivAt_id p.1).prodMk
      ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1 p.2.2))) rfl).unique
        ((hasDerivAt_id p.1).prodMk ((hasDerivAt_const p.1 p.2.1).prodMk (hasDerivAt_const p.1
          (p.2.2 - t * (sideWeight h (40 * p.2.2) * (capDrop (8 / 5 * (p.2.1 - 1 / 2)) / 3))))))
  obtain ⟨m, hm⟩ : ∃ m, HasDerivAt (fun y => p.2.2 - t * (sideWeight h (40 * p.2.2) *
      (capDrop (8 / 5 * (y - 1 / 2)) / 3))) m p.2.1 := by
    refine ⟨_, DifferentiableAt.hasDerivAt ?_⟩
    have : ContDiff ℝ ∞ fun y : ℝ => p.2.2 - t * (sideWeight h (40 * p.2.2) *
        (capDrop (8 / 5 * (y - 1 / 2)) / 3)) :=
      contDiff_const.sub (contDiff_const.mul (contDiff_const.mul ((contDiff_capDrop.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _)))
    exact (this.differentiable (by simp)).differentiableAt
  have e2 : fderiv ℝ F p (0, 1, 0) = (0, 1, m) :=
    (hFd.hasFDerivAt.comp_hasDerivAt_of_eq p.2.1 ((hasDerivAt_const p.2.1 p.1).prodMk
      ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2))) rfl).unique
        ((hasDerivAt_const p.2.1 p.1).prodMk ((hasDerivAt_id p.2.1).prodMk hm))
  refine ⟨k, hk, e3, ?_⟩
  rw [e1, e2, e3]
  simp [det3]

/-- A shiftable point of the open cube stays in it. -/
theorem shifted_mem_Ioo (hh : 0 < h) {p : ℝ × ℝ × ℝ} (hp : IsShiftable h p) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hz : p.2.2 ∈ Ioo (0 : ℝ) 1) :
    p.2.2 - t * (sideWeight h (40 * p.2.2) * (capDrop (8 / 5 * (p.2.1 - 1 / 2)) / 3)) ∈
      Ioo (0 : ℝ) 1 := by
  rcases hp with hp | hp | hp
  · simpa [hp, capDrop_zero] using hz
  · simpa [sideWeight_middle hh (hp.trans (by linarith))] using hz
  · have hD := capDrop_nonneg (8 / 5 * (p.2.1 - 1 / 2))
    have hD' := mul_le_of_le_one_left hD ht.2
    have hD0 := mul_nonneg ht.1 hD
    rcases le_total 0 (40 * p.2.2 - 20) with hs | hs
    · rw [abs_of_nonneg hs] at hp
      rw [sideWeight_upper hh (by linarith), mem_Ioo]
      have := switch_nonneg 36 (79 / 2) (40 * p.2.2)
      have := switch_le_one 36 (79 / 2) (40 * p.2.2)
      constructor <;> nlinarith [hz.1, hz.2]
    · rw [abs_of_nonpos hs] at hp
      rw [← neg_neg (sideWeight h (40 * p.2.2)), ← sideWeight_reflect,
        sideWeight_upper hh (by linarith), mem_Ioo]
      have := switch_nonneg 36 (79 / 2) (40 - 40 * p.2.2)
      have := switch_le_one 36 (79 / 2) (40 - 40 * p.2.2)
      constructor <;> nlinarith [hz.1, hz.2]

/-- The tangent and framing vectors of the points of a figure stay independent under an injective
linear map. -/
theorem linearIndependent_figure_map {A B : Boundary C} (D : Diagram A B)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ D.figure.1)
    {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} (hL : Function.Injective L) :
    LinearIndependent ℝ ![L z.2.1, L z.2.2.1] := by
  obtain ⟨i, s, hs, x, hx, y, hy, w, rfl⟩ := hz
  have hi := LinearIndependent.pair_iff.1 (D.framing_independent i s hs)
  have hσ : outward (D.graph.dir i) ≠ 0 := by cases D.graph.dir i <;> simp [outward]
  refine LinearIndependent.pair_iff.2 fun α β hab => ?_
  rw [← map_smul, ← map_smul, ← map_add, ← map_zero L] at hab
  have h0 := hi (α * (x * outward (D.graph.dir i)) + β * w) (β * y) (by
    refine Eq.trans ?_ (hL hab)
    module)
  have hβ : β = 0 := (mul_eq_zero.1 h0.2).resolve_right hy.ne'
  have hα := h0.1
  rw [hβ, zero_mul, add_zero] at hα
  exact ⟨(mul_eq_zero.1 hα).resolve_right (mul_ne_zero hx.ne' hσ), hβ⟩

section Value

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A shiftable upright picture keeps its value when it is moved. -/
theorem exists_shifted (hθ : TensorCat.IsRibbon θ) {A B : Boundary C} (hA : A.IsCentred)
    (hB : B.IsCentred) (D : Diagram A B) (hh : 0 < h)
    (hD : ∀ p ∈ D.support, p.1 = 1 / 2 ∧ IsShiftable h p)
    (hup : ∀ c, ∀ z ∈ unitSquare, ∃ l > (0 : ℝ), fderiv ℝ (D.plaque c) z (0, 1) = (0, 0, l)) :
    ∃ D' : Diagram A B, D'.figure = D.figure.map (columnShift h) ∧
      (∀ c, ∀ z ∈ unitSquare, (D'.plaque c z).1 = 1 / 2 ∧
        ∃ l > (0 : ℝ), fderiv ℝ (D'.plaque c) z (0, 1) = (0, 0, l)) ∧
      D'.presentedVal hθ hA hB = D.presentedVal hθ hA hB := by
  obtain ⟨m, hm, hmD⟩ := D.isCompact_support.exists_forall_le'
    ((continuous_snd.fst : Continuous fun p : ℝ × ℝ × ℝ => p.2.1).min
      (continuous_const.sub continuous_snd.fst :
        Continuous fun p : ℝ × ℝ × ℝ => 1 - p.2.1)).continuousOn
    (a := (0 : ℝ)) fun p hp => lt_min (support_across_mem D hp).1
      (sub_pos.2 (support_across_mem D hp).2)
  obtain ⟨b, hb, hbD⟩ : ∃ b > (0 : ℝ), ∀ p ∈ D.support, p.2.1 ∈ Ioo b (1 - b) :=
    ⟨m / 2, half_pos hm, fun p hp => by
      have hp' : m ≤ min p.2.1 (1 - p.2.1) := hmD p hp
      exact ⟨by linarith [(le_min_iff.1 hp').1], by linarith [(le_min_iff.1 hp').2]⟩⟩
  have heq := fun (t : ℝ) (p : ℝ × ℝ × ℝ) (hp : p ∈ D.support) =>
    columnMove_eventuallyEq (h := h) hb t (hD p hp).1 (hbD p hp)
  have hder := fun (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ × ℝ) (hp : p ∈ D.support) =>
    fderiv_columnMove hh hb ht (hD p hp).1 (hbD p hp) (hD p hp).2
  have hH : ∀ t, ContDiff ℝ ∞ (columnMove h b t) := fun t =>
    (contDiff_columnMove h b).comp (contDiff_const.prodMk contDiff_id)
  have hface : ∀ t, ∀ p : ℝ × ℝ × ℝ, (p.2.2 ≤ 1 / 80 ∨ 1 - 1 / 80 ≤ p.2.2) →
      columnMove h b t p = p := fun t p hp => by
    refine Prod.ext rfl (Prod.ext rfl (sub_eq_self.2 ?_))
    rw [sideWeight_ends hh]
    · ring
    · rcases hp with hp | hp <;> [left; right] <;> linarith
  have hinj : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (columnMove h b t) D.support := by
    intro t ht p hp p' hp' he
    rw [(heq t p hp).eq_of_nhds, (heq t p' hp').eq_of_nhds] at he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext he.1 (Prod.ext he.2.1
      (shifted_injective hh (hD p hp).2 (hD p' hp').2 ht he.2.1 he.2.2))
  have hcube : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ D.support, p ∈ openCube →
      columnMove h b t p ∈ openCube := by
    intro t ht p hp hc
    rw [(heq t p hp).eq_of_nhds]
    exact ⟨⟨hc.1.1, hc.1.2⟩, shifted_mem_Ioo hh (hD p hp).2 ht hc.2⟩
  have hind : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ D.figure.1, LinearIndependent ℝ
      ![fderiv ℝ (columnMove h b t) z.1 z.2.1, fderiv ℝ (columnMove h b t) z.1 z.2.2.1] := by
    intro t ht z hz
    obtain ⟨k, hk, -, he⟩ := hder t ht z.1 (D.fst_mem_support_of_mem_figure hz)
    exact linearIndependent_figure_map D hz (injective_of_det3_pos _ (he ▸ hk))
  have hdet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ z ∈ unitSquare,
      0 < det3 (fderiv ℝ (columnMove h b t) (D.plaque c z) (1, 0, 0))
        (fderiv ℝ (columnMove h b t) (D.plaque c z) (0, 1, 0))
        (fderiv ℝ (columnMove h b t) (D.plaque c z) (0, 0, 1)) := by
    intro t ht c z hz
    obtain ⟨k, hk, -, he⟩ := hder t ht _ (D.plaque_mem_support c hz)
    exact he ▸ hk
  have hupw : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ z ∈ unitSquare, ∃ l > (0 : ℝ),
      fderiv ℝ (columnMove h b t) (D.plaque c z) (fderiv ℝ (D.plaque c) z (0, 1)) =
        (0, 0, l) := by
    intro t ht c z hz
    obtain ⟨k, hk, he, -⟩ := hder t ht _ (D.plaque_mem_support c hz)
    obtain ⟨l, hl, hl'⟩ := hup c z hz
    refine ⟨l * k, mul_pos hl hk, ?_⟩
    rw [hl', show ((0 : ℝ), (0 : ℝ), l) = l • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_smul, he]
    simp
  have hupw' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ z ∈ unitSquare,
      0 < (fderiv ℝ (columnMove h b t) (D.plaque c z)
        (fderiv ℝ (D.plaque c) z (0, 1))).2.2 := by
    intro t ht c z hz
    obtain ⟨l, hl, hl'⟩ := hupw t ht c z hz
    rw [hl']
    exact hl
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hface' : ∀ top, ∀ a ∈ (if top then B else A).pts, ∀ᶠ p in
      𝓝 ((a.1.1, a.1.2, level top) : ℝ × ℝ × ℝ), columnMove h b 1 p = p := by
    intro top a _
    have hz : level top < 1 / 80 ∨ 1 - 1 / 80 < level top := by cases top <;> norm_num [level]
    rcases hz with hz | hz
    · filter_upwards [continuous_snd.snd.continuousAt.eventually_lt continuousAt_const hz]
        with p hp using hface 1 p (Or.inl hp.le)
    · filter_upwards [continuousAt_const.eventually_lt continuous_snd.snd.continuousAt hz]
        with p hp using hface 1 p (Or.inr hp.le)
  have hstr := fun i s (hs : s ∈ Icc (0 : ℝ) 1) => D.linearIndependent_of_figure
    (L := fderiv ℝ (columnMove h b 1)) (hind 1 h1) i hs
  set D' := D.mapSpace (hH 1) (hinj 1 h1) (hcube 1 h1) hface' hstr (hdet 1 h1) (hupw' 1 h1)
  have hfig : D'.figure = D.figure.map (columnMove h b 1) := D.figure_mapSpace _ _ _ _ _ _ _
  have hiso : D.IsotopicB D' := Diagram.isotopic_of_maps (contDiff_columnMove h b)
    (fun p => Prod.ext rfl (Prod.ext rfl (by simp [columnMove])))
    (fun t p hp => columnMove_eq_self hh hb t hp)
    (fun t ht => ⟨hinj t ht, ⟨1 / 80, by norm_num, hface t⟩, hcube t ht, hind t ht, hdet t ht,
      hupw' t ht⟩) hfig
  refine ⟨D', ?_, fun c z hz => ⟨?_, ?_⟩, (hiso.presentedVal_eq hθ hA hB).symm⟩
  · rw [hfig]
    have key : ∀ p ∈ D.support, columnMove h b 1 =ᶠ[𝓝 p] columnShift h := fun p hp =>
      (heq 1 p hp).trans (Eventually.of_forall fun q => by simp [columnShift])
    exact Figure.map_congr (fun w hw => key _ (D.fst_mem_support_of_mem_figure hw))
      fun w hw q => (key _ (D.apply_mem_support_of_mem_figure hw q)).eq_of_nhds
  · exact (hD _ (D.plaque_mem_support c hz)).1
  · obtain ⟨l, hl, hl'⟩ := hupw 1 h1 c z hz
    refine ⟨l, hl, ?_⟩
    show fderiv ℝ (fun z => columnMove h b 1 (D.plaque c z)) z (0, 1) = _
    rw [fderiv_comp_space ((hH 1).differentiable (by simp)).differentiableAt
      (((D.plaque_contDiff c).differentiable (by simp)).differentiableAt)]
    exact hl'

/-- **The picture of the two caps keeps its value on the curved lines.** -/
theorem exists_shifted_picture (hθ : TensorCat.IsRibbon θ) (hr : IsLineRadius r)
    (hq : ∀ b, IsLegCot b (q b)) :
    ∃ τ₀ > (0 : ℝ), ∀ τ ∈ Ioc 0 τ₀, ∀ (a : ℝ) (T : Diagram (stripEnds M N) (stripEnds M N)),
      T.shape = (pictureCurves r q a τ).shape (handleColouring f' g f) →
        ∃ T' : Diagram (stripEnds M N) (stripEnds M N),
          T'.figure = T.figure.map (columnShift (handleHalf r τ)) ∧
          (∀ c, ∀ z ∈ unitSquare, (T'.plaque c z).1 = 1 / 2 ∧
            ∃ l > (0 : ℝ), fderiv ℝ (T'.plaque c) z (0, 1) = (0, 0, l)) ∧
          T'.presentedVal hθ (isCentred_stripEnds M N) (isCentred_stripEnds M N) =
            T.presentedVal hθ (isCentred_stripEnds M N) (isCentred_stripEnds M N) := by
  obtain ⟨τ₀, hτ₀, hS⟩ := exists_shiftable (f' := f') (g := g) (f := f) (M := M) (N := N) hr hq
  refine ⟨τ₀, hτ₀, fun τ hτ a T hT => ?_⟩
  have hh : 0 < handleHalf r τ := by
    simp only [handleHalf]
    exact mul_pos (by norm_num) (mul_pos hτ.1 (by linarith [(hr.mem (π / 2)).2]))
  refine exists_shifted hθ _ _ T hh (hS τ hτ a T hT) ?_
  have hT' := T.ofShape_eq _ hT
  set T₀ := T.ofShape _ hT
  rw [← hT']
  intro c z hz
  have hd : ∀ x y : ℝ, T₀.plaque c (x, y) =
      ((1 / 2 : ℝ), (pictureCurves r q a τ).square c (x, y)) := fun _ _ => rfl
  have hpos := T₀.plaque_upward c z hz
  refine ⟨_, hpos, ?_⟩
  have key : HasDerivAt (fun y => T₀.plaque c (z.1, y)) (fderiv ℝ (T₀.plaque c) z (0, 1)) z.2 :=
    (((T₀.plaque_contDiff c).differentiable (by simp) z).hasFDerivAt).comp_hasDerivAt_of_eq z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)) rfl
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · refine (hasFDerivAt_fst.comp_hasDerivAt z.2 key).unique
      ((hasDerivAt_const z.2 (1 / 2 : ℝ)).congr_of_eventuallyEq ?_)
    exact Eventually.of_forall fun y => by simp only [Function.comp_def, hd]
  · refine ((hasFDerivAt_fst.comp _ hasFDerivAt_snd).comp_hasDerivAt z.2 key).unique
      ((hasDerivAt_const z.2 ((pictureCurves r q a τ).square c (z.1, 0)).1
        ).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
    have hx : ∀ y, ((pictureCurves r q a τ).square c (z.1, y)).1 = _ := fun y =>
      congrArg Prod.fst (square_gridCurves (G := handleGraph) c (z.1, y))
    rw [Function.comp_apply, Function.comp_apply, hd, hx, hx]

end Value

end Diagram

end DefectTQFT.FRS

end
