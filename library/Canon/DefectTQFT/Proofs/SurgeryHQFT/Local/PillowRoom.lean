/-
The room of the legs of the pillow in the cube.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowLegs

/-!
# Where the legs of the pillow lie in the cube

The reading of a point over the plane is inside the cube when two bounds hold.  They are checked
for the two pieces of each leg, the linear one and the bend, together with the sides on which
these pieces lie.

## Main results

* `DefectTQFT.Pillow.upper_room`, `DefectTQFT.Pillow.lower_room`, `DefectTQFT.Pillow.bend_room`.
-/

open Set Function Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.Pillow

open Flatten
open DualModel hiding height

/-- The coordinate in the plane after the shear that belongs to the height. -/
def shear (q : ℝ × ℝ × ℝ) : ℝ :=
  q.2.1 - skew (4 * |q.2.2| - 1) * q.1

/-- The horizontal coordinate of the reading before it is scaled to the cube. -/
def across (q : ℝ × ℝ × ℝ) : ℝ :=
  shear q + offset (4 * |q.2.2| - 1)

/-- The point is read to the inside of the cube's section at its height. -/
def HasRoom (q : ℝ × ℝ × ℝ) : Prop :=
  |q.1 + slant (4 * |q.2.2| - 1) * besideLoop (shear q) * across q| <
      halfDepth (4 * |q.2.2| - 1) ∧
    across q ∈ Ioo (leftEdge (4 * |q.2.2| - 1)) (rightEdge (4 * |q.2.2| - 1))

theorem readBack_eq (q : ℝ × ℝ × ℝ) :
    readBack q = (1 / 2 + (q.1 + slant (4 * |q.2.2| - 1) * besideLoop (shear q) * across q) /
        (2 * halfDepth (4 * |q.2.2| - 1)),
      (across q - leftEdge (4 * |q.2.2| - 1)) /
        (rightEdge (4 * |q.2.2| - 1) - leftEdge (4 * |q.2.2| - 1)),
      1 / 2 + q.2.2 / (2 * cubeLevel)) :=
  rfl

theorem HasRoom.readBack_mem {q : ℝ × ℝ × ℝ} (h : HasRoom q) :
    ((readBack q).1, (readBack q).2.1) ∈ openSquare := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  rw [readBack_eq]
  have hW := sub_pos.2 (leftEdge_lt_rightEdge (4 * |q.2.2| - 1))
  have hH : 0 < 2 * halfDepth (4 * |q.2.2| - 1) := by
    linarith [(halfDepth_mem (4 * |q.2.2| - 1)).1]
  obtain ⟨h₄, h₅⟩ := abs_lt.1 h₁
  refine ⟨⟨?_, ?_⟩, ⟨div_pos (by linarith) hW, (div_lt_one hW).2 (by linarith)⟩⟩
  · dsimp only
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ hH]
    linarith
  · dsimp only
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ hH]
    linarith

/-- Points with the same projection of their readings. -/
theorem eq_of_readBack_snd_eq {q q' : ℝ × ℝ × ℝ} (h : (readBack q).2 = (readBack q').2) :
    q.2.2 = q'.2.2 ∧ shear q = shear q' := by
  rw [readBack_eq, readBack_eq] at h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have hG : q.2.2 = q'.2.2 :=
    (div_left_inj' (by norm_num [cubeLevel])).1 (add_left_cancel h₂)
  rw [hG] at h₁
  have hW := (sub_pos.2 (leftEdge_lt_rightEdge (4 * |q'.2.2| - 1))).ne'
  have := sub_left_injective ((div_left_inj' hW).1 h₁)
  refine ⟨hG, ?_⟩
  simp only [across, hG] at this
  linarith

theorem slant_mem (z : ℝ) : slant z ∈ Icc (0 : ℝ) (1 / 2) := by
  have a₀ := smoothStep_nonneg (-9 / 100) (-3 / 50) z
  have a₁ := smoothStep_le_one (-9 / 100) (-3 / 50) z
  rcases le_or_gt z (3 / 50) with h | h
  · rw [slant, smoothStep_of_le (a := 3 / 50) (by norm_num) h]
    constructor <;> linarith
  · rw [slant, smoothStep_of_ge (a := -9 / 100) (by norm_num) (by linarith)]
    constructor <;> linarith [smoothStep_nonneg (3 / 50) (3 / 40) z,
      smoothStep_le_one (3 / 50) (3 / 40) z]

theorem edges_bound (z : ℝ) :
    leftEdge z ≤ -31 / 50 ∧ 2003 / 10000 ≤ rightEdge z ∧
      (z ≤ 3 / 50 → leftEdge z ≤ -77 / 100 ∧ 21 / 50 ≤ rightEdge z) := by
  have a₀ := smoothStep_nonneg (-9 / 100) (-3 / 50) z
  have a₁ := smoothStep_le_one (-9 / 100) (-3 / 50) z
  have b₀ := smoothStep_nonneg (3 / 50) (3 / 40) z
  have b₁ := smoothStep_le_one (3 / 50) (3 / 40) z
  refine ⟨?_, ?_, fun h => ?_⟩ <;> simp only [leftEdge, rightEdge]
  · linarith
  · rcases le_or_gt z (3 / 50) with h | h
    · rw [smoothStep_of_le (a := 3 / 50) (by norm_num) h]
      linarith
    · rw [smoothStep_of_ge (a := -9 / 100) (by norm_num) (by linarith)]
      linarith
  · rw [smoothStep_of_le (a := 3 / 50) (by norm_num) h]
    constructor <;> linarith

/-! ### The linear parts -/

theorem abs_two_mul_flatAffine_height {j : Fin 4} {z : ℝ} (hz : -1 ≤ z) :
    4 * |(flatAffine (legAt j z)).2.2| - 1 = z := by
  simp [flatAffine, legAt, turn]
  rw [abs_of_nonneg (by linarith)]
  ring

/-- The linear part of an upper leg keeps to its side, inside the cube. -/
theorem upper_room {j : Fin 4} (hj : isUpper j = true) {z : ℝ} (hz : 1 / 20 ≤ z)
    (hz' : z ≤ 1 / 3) :
    HasRoom (flatAffine (legAt j z)) ∧ 0 < side j * across (flatAffine (legAt j z)) ∧
      -2 * max (8 / 25) z ≤ shear (flatAffine (legAt j z)) := by
  have hs : side j = 1 ∨ side j = -1 := by fin_cases j <;> simp [side]
  obtain ⟨hc₀, hc₁, -, hc₃⟩ := offset_bounds z
  rw [max_eq_left (by linarith : -1 / 4 ≤ z)] at hc₁
  obtain ⟨hl, hr, hm⟩ := edges_bound z
  obtain ⟨hγ, hγ'⟩ := slant_mem z
  have hH := (halfDepth_mem z).1
  have hr₀ := tenth_le_radius z
  have hmax : 8 / 25 ≤ max (8 / 25) z := le_max_left _ _
  have hmax' : z ≤ max (8 / 25) z := le_max_right _ _
  have hv : shear (flatAffine (legAt j z)) =
      side j * radius z * (skew z * Real.cos (angle z) - Real.sin (angle z)) - z := by
    rw [shear, abs_two_mul_flatAffine_height (by linarith)]
    simp [flatAffine, legAt, turn]
    ring
  have hu : across (flatAffine (legAt j z)) =
      side j * radius z * (skew z * Real.cos (angle z) - Real.sin (angle z)) - z + offset z := by
    rw [across, hv, abs_two_mul_flatAffine_height (by linarith)]
  have hx : (flatAffine (legAt j z)).1 = -(side j * radius z * Real.cos (angle z)) := by
    simp [flatAffine, legAt, turn]
  simp only [HasRoom, hu, hv, hx, abs_two_mul_flatAffine_height (j := j) (by linarith : -1 ≤ z)]
  rw [abs_lt]
  rcases le_or_gt z (1 / 5) with h | h
  · have ha := angle_mem_upper (z := z) (by linarith)
    have hb := (angle_mem z).1
    have hS : Real.sin (angle z) ≤ -(Real.sqrt 2 / 2) := by
      have := Real.sin_le_sin_of_le_of_le_pi_div_two hb (by linarith [Real.pi_pos]) ha
      rwa [Real.sin_neg, Real.sin_pi_div_four] at this
    have hS' := Real.neg_one_le_sin (angle z)
    have hC₀ : 0 ≤ Real.cos (angle z) :=
      Real.cos_nonneg_of_mem_Icc ⟨hb, by linarith [Real.pi_pos]⟩
    have hsq : (7 : ℝ) / 5 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have hC : Real.cos (angle z) ≤ 71 / 100 := by
      have h₁ := Real.cos_le_cos_of_nonneg_of_le_pi (x := Real.pi / 4) (y := -angle z)
        (by positivity) (by linarith [Real.pi_pos]) (by linarith)
      rw [Real.cos_neg, Real.cos_pi_div_four] at h₁
      have : Real.sqrt 2 ≤ 71 / 50 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      linarith
    have hCS : Real.cos (angle z) - Real.sin (angle z) ≤ 3 / 2 := by
      nlinarith [Real.sin_sq_add_cos_sq (angle z),
        sq_nonneg (Real.sin (angle z) + Real.cos (angle z))]
    have hR := radius_eq_tenth (z := z) (abs_le.2 ⟨by linarith, h⟩)
    have ho := offset_eq (z := z) (by linarith) h
    have hk₀ : 0 ≤ skew z := sub_nonneg.2 (smoothStep_le_one _ _ _)
    have hk₁ : skew z ≤ 1 := sub_le_self _ (smoothStep_nonneg _ _ _)
    have hK : 0 ≤ skew z * Real.cos (angle z) := mul_nonneg hk₀ hC₀
    have hK' : skew z * Real.cos (angle z) ≤ Real.cos (angle z) :=
      mul_le_of_le_one_left hC₀ hk₁
    rw [hR, ho]
    rcases le_or_gt z (3 / 40) with h' | h'
    · have hk := skew_of_le h'
      have hmid := angle_eq_middle (z := z) (abs_le.2 ⟨by linarith, by linarith⟩)
      have hsq' : Real.sqrt 2 ≤ 71 / 50 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      rw [hk, hmid, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
      have ha₁ : Real.sqrt 2 / 2 ≤ 71 / 100 := by linarith
      have ha₀ : 7 / 10 ≤ Real.sqrt 2 / 2 := by linarith
      set a := Real.sqrt 2 / 2 with ha'
      have hτ : besideLoop (side j * (1 / 10) * (1 * a - -a) - z) = 1 :=
        smoothStep_of_ge (by norm_num) (by rcases hs with e | e <;> rw [e] <;> linarith)
      rw [hτ]
      have hga := mul_le_mul_of_nonneg_right hγ' (show 0 ≤ a by positivity)
      have hga₀ := mul_nonneg hγ (show 0 ≤ a by positivity)
      rcases hs with e | e <;> rw [e] <;>
        refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
    · rw [slant_of_ge h'.le]
      simp only [zero_mul, add_zero]
      rcases hs with e | e <;> rw [e] <;>
        refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith
  · rw [skew_of_ge (by linarith), slant_of_ge (by linarith), angle_eq_quarter h.le,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [mul_zero, zero_mul, add_zero, neg_zero, zero_sub, neg_neg, mul_one]
    rw [min_eq_right h.le] at hc₀
    norm_num [corner] at hc₃
    have hrz : radius z ≤ z := by
      refine hr₀.2.trans (max_le (by linarith) ?_)
      rw [abs_of_pos (by linarith)]
    have hrz' : z - 1 / 5 < radius z := by
      rcases le_or_gt z (1 / 4) with h' | h'
      · linarith [hr₀.1]
      · rw [radius_eq_abs (by rw [abs_of_pos (by linarith)]; linarith),
          abs_of_pos (by linarith)]
        linarith
    rcases hs with e | e <;> rw [e] <;>
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith [hr₀.1]

/-- The linear part of a lower leg keeps to its side, inside the cube and off the loop. -/
theorem lower_room {j : Fin 4} (hj : isUpper j = false) {z : ℝ} (hz : z ≤ -1 / 20)
    (hz' : -8 / 25 ≤ z) :
    HasRoom (flatAffine (legAt j z)) ∧ 0 < side j * across (flatAffine (legAt j z)) ∧
      -1 / 2 < shear (flatAffine (legAt j z)) := by
  have hs : side j = 1 ∨ side j = -1 := by fin_cases j <;> simp [side]
  obtain ⟨hc₀, hc₁, hc₂, -⟩ := offset_bounds z
  rw [min_eq_left (by linarith : z ≤ 1 / 5)] at hc₀
  norm_num [corner] at hc₂
  obtain ⟨-, -, hm⟩ := edges_bound z
  obtain ⟨hl, hr⟩ := hm (by linarith)
  obtain ⟨hγ, hγ'⟩ := slant_mem z
  have hH := (halfDepth_mem z).1
  have hk := skew_of_le (z := z) (by linarith)
  have hv : shear (flatAffine (legAt j z)) =
      side j * radius z * (Real.cos (angle z) - Real.sin (angle z)) - z := by
    rw [shear, abs_two_mul_flatAffine_height (by linarith), hk]
    simp [flatAffine, legAt, turn]
    ring
  have hu : across (flatAffine (legAt j z)) =
      side j * radius z * (Real.cos (angle z) - Real.sin (angle z)) - z + offset z := by
    rw [across, hv, abs_two_mul_flatAffine_height (by linarith)]
  have hx : (flatAffine (legAt j z)).1 = -(side j * radius z * Real.cos (angle z)) := by
    simp [flatAffine, legAt, turn]
  simp only [HasRoom, hu, hv, hx, abs_two_mul_flatAffine_height (j := j) (by linarith : -1 ≤ z)]
  have hsq : Real.sqrt 2 ≤ 71 / 50 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsq₀ : (7 : ℝ) / 5 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  suffices H : |-(side j * radius z * Real.cos (angle z)) +
        slant z * (side j * radius z * (Real.cos (angle z) - Real.sin (angle z)) - z + offset z)| <
        halfDepth z ∧
      (-3 / 4 < side j * radius z * (Real.cos (angle z) - Real.sin (angle z)) - z + offset z ∧
        side j * radius z * (Real.cos (angle z) - Real.sin (angle z)) - z + offset z < 21 / 50) ∧
      0 < side j * (side j * radius z * (Real.cos (angle z) - Real.sin (angle z)) - z + offset z) ∧
      -1 / 2 < side j * radius z * (Real.cos (angle z) - Real.sin (angle z)) - z by
    rw [show besideLoop (side j * radius z * (Real.cos (angle z) - Real.sin (angle z)) - z) = 1
      from smoothStep_of_ge (by norm_num) H.2.2.2.le, mul_one]
    exact ⟨⟨H.1, by linarith [H.2.1.1], by linarith [H.2.1.2]⟩, H.2.2⟩
  rw [abs_lt]
  rcases le_or_gt (-9 / 100) z with h | h
  · rw [offset_eq (by linarith) (by linarith),
      radius_eq_tenth (abs_le.2 ⟨by linarith, by linarith⟩),
      angle_eq_middle (abs_le.2 ⟨by linarith, by linarith⟩), Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    have ha₁ : Real.sqrt 2 / 2 ≤ 71 / 100 := by linarith
    have ha₀ : 7 / 10 ≤ Real.sqrt 2 / 2 := by linarith
    set a := Real.sqrt 2 / 2
    have hga := mul_le_mul_of_nonneg_right hγ' (show 0 ≤ a by positivity)
    have hga₀ := mul_nonneg hγ (show 0 ≤ a by positivity)
    rcases hs with e | e <;> rw [e] <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hg := slant_of_le h.le
  rw [hg]
  rcases le_or_gt (-1 / 5) z with h₁ | h₁
  · rw [offset_eq (by linarith) (by linarith),
      radius_eq_tenth (abs_le.2 ⟨by linarith, by linarith⟩)]
    have hb := angle_mem_lower (z := z) (by linarith)
    have hS : Real.sin (angle z) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le (angle_mem z).2 (by linarith [Real.pi_pos])
    have hC : Real.sqrt 2 / 2 ≤ Real.cos (angle z) := by
      have := Real.cos_le_cos_of_nonneg_of_le_pi (x := -angle z) (y := Real.pi / 4)
        (by linarith [(angle_mem z).2]) (by linarith [Real.pi_pos]) (by linarith)
      rwa [Real.cos_neg, Real.cos_pi_div_four] at this
    have hC' := Real.cos_le_one (angle z)
    have hS' : -(71 / 100) ≤ Real.sin (angle z) := by
      have h₂ := Real.sin_le_sin_of_le_of_le_pi_div_two (x := -(Real.pi / 4)) (y := angle z)
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos, (angle_mem z).2]) hb
      rw [Real.sin_neg, Real.sin_pi_div_four] at h₂
      linarith
    have hd : 2 / 25 ≤ halfDepth z := hH
    rcases hs with e | e <;> rw [e] <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  rw [halfDepth_of_le h₁.le, angle_eq_zero h₁.le, Real.cos_zero, Real.sin_zero]
  rcases le_or_gt (-1 / 4) z with h₂ | h₂
  · rw [offset_eq h₂ (by linarith)]
    have h₀ := tenth_le_radius z
    have h₀' : radius z ≤ 1 / 4 :=
      h₀.2.trans (max_le (by norm_num) (abs_le.2 ⟨by linarith, by linarith⟩))
    have hrz : radius z ≤ -z := h₀.2.trans
      (max_le (by linarith) (by rw [abs_of_neg (by linarith)]))
    rcases hs with e | e <;> rw [e] <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h₀.1]
  · rw [radius_eq_abs (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith)]
    rw [max_eq_right h₂.le] at hc₁
    rcases hs with e | e <;> rw [e] <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-! ### The bends -/

theorem bend_radius {m : ℝ} (hm : m ∈ Icc (0 : ℝ) (1 / 100)) :
    8 / 25 ≤ (1 - m) / 3 - m + footShift m ∧ (1 - m) / 3 - m + footShift m ≤ 1 / 3 := by
  obtain ⟨h₀, h₁⟩ := hm
  obtain ⟨hw₀, hw₁⟩ := footWeight_mem m
  simp only [footShift]
  constructor <;> nlinarith [mul_nonneg h₀ hw₀, mul_le_mul_of_nonneg_left hw₁ h₀]

/-- The heights of the bends. -/
theorem bend_height {m : ℝ} (hm : m ∈ Icc (0 : ℝ) (1 / 100)) (i : Fin 3) :
    m ≤ (bendPoint i m).2.2 ∧ (bendPoint i m).2.2 < cubeLevel ∧
      (i ≠ 1 → m < 1 / 100 → (bendPoint i m).2.2 < 17 / 100) ∧
      (i ≠ 1 → (bendPoint i m).2.2 ≤ 17 / 100) := by
  obtain ⟨h₀, h₁⟩ := hm
  obtain ⟨hw₀, hw₁⟩ := footWeight_mem m
  have hp : 0 ≤ 1 - 4 * m := by linarith
  have h : footWeight m * (1 - 4 * m) ≤ 1 - 4 * m := mul_le_of_le_one_left hp hw₁
  have h' := mul_nonneg hw₀ hp
  rw [cubeLevel]
  rcases le_or_gt m (1 / 200) with hm' | hm'
  · rw [show (bendPoint i m).2.2 = m by simp [bendPoint, footWeight_eq_zero hm']]
    exact ⟨le_rfl, by linarith, fun _ _ => by linarith, fun _ => by linarith⟩
  fin_cases i <;> simp [bendPoint] <;> (repeat' apply And.intro) <;> intros <;> linarith

/-- The bends keep to their sides, inside the cube. -/
theorem bend_room {m : ℝ} (hm : m ∈ Icc (0 : ℝ) (1 / 100)) (i : Fin 3) :
    HasRoom (bendPoint i m) ∧ 0 < side i.castSucc * across (bendPoint i m) ∧
      (i = 1 → shear (bendPoint i m) ≤ -16 / 25 ∧
        (m < 1 / 100 → shear (bendPoint i m) < -16 / 25)) ∧
      (i ≠ 1 → -1 / 2 < shear (bendPoint i m)) := by
  obtain ⟨hr, hr'⟩ := bend_radius hm
  obtain ⟨hg₀, hg₁, -, hg₃⟩ := bend_height hm i
  have hG : |(bendPoint i m).2.2| = (bendPoint i m).2.2 := abs_of_nonneg (hm.1.trans hg₀)
  set z := 4 * (bendPoint i m).2.2 - 1 with hz
  obtain ⟨hc₀, hc₁, hc₂, hc₃⟩ := offset_bounds z
  norm_num [corner] at hc₂ hc₃
  simp only [HasRoom, across, shear, hG, ← hz, abs_lt]
  by_cases hi : i = 1
  · subst hi
    have hτ : besideLoop (-2 * ((1 - m) / 3 - m + footShift m)) = 0 :=
      smoothStep_of_le (by norm_num) (by linarith)
    obtain ⟨hl, hrE, hml⟩ := edges_bound z
    have hH := (halfDepth_mem z).1
    have hlt : m < 1 / 100 → 8 / 25 < (1 - m) / 3 - m + footShift m := fun h => by
      obtain ⟨hw₀, hw₁⟩ := footWeight_mem m
      simp only [footShift]
      nlinarith [mul_nonneg hm.1 hw₀, mul_le_mul_of_nonneg_left hw₁ hm.1]
    have hleft : leftEdge z < -2 * ((1 - m) / 3 - m + footShift m) + offset z := by
      rcases le_or_gt z (-9 / 100) with h | h
      · rw [leftEdge_of_le h]
        linarith
      · rw [min_def] at hc₀
        split_ifs at hc₀
        · rcases le_or_gt z (3 / 50) with h' | h'
          · linarith [(hml h').1]
          · linarith
        · linarith
    have he : -2 * ((1 - m) / 3 - m + footShift m) + offset z < rightEdge z ∧
        -2 * ((1 - m) / 3 - m + footShift m) + offset z < 0 := by
      constructor <;> linarith
    rw [show (bendPoint 1 m).1 = 0 by simp [bendPoint],
      show (bendPoint 1 m).2.1 = -2 * ((1 - m) / 3 - m + footShift m) by simp [bendPoint],
      show side (1 : Fin 3).castSucc = -1 by simp [side]]
    simp only [mul_zero, sub_zero, hτ, zero_mul, add_zero]
    exact ⟨⟨⟨by linarith, by linarith⟩, hleft, he.1⟩, by linarith [he.2],
      fun _ => ⟨by linarith, fun h => by linarith [hlt h]⟩, fun h => absurd rfl h⟩
  · have hz' : z ≤ -8 / 25 := by linarith [hg₃ hi]
    rw [offset_of_le (by norm_num [corner]; linarith)] at hc₁ hc₂ ⊢
    rw [max_eq_right (by linarith)] at hc₁
    rw [skew_of_le (by linarith), slant_of_le (by linarith), halfDepth_of_le (by linarith),
      leftEdge_of_le (by linarith), rightEdge_of_le (by linarith)]
    fin_cases i <;> simp at hi <;>
      simp [bendPoint, side] <;>
      (rw [show besideLoop _ = 1 from smoothStep_of_ge (by norm_num) (by linarith)]) <;>
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The coupon lies in its band. -/
theorem square_room {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    HasRoom (flatAffine (square q)) ∧ -1 / 2 < shear (flatAffine (square q)) ∧
      4 * (flatAffine (square q)).2.2 - 1 = (q.2 - 1 / 2) / 10 ∧
      readBack (flatAffine (square q)) = (1 / 2,
        (3 / 5 * (q.1 - 1 / 2) * Real.sqrt 2 + 77 / 100) / (6 / 5),
        1 / 2 + (1 + (q.2 - 1 / 2) / 10) / 4 / (2 * cubeLevel)) := by
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := hq
  have hsq : Real.sqrt 2 ≤ 71 / 50 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsq' := Real.sqrt_nonneg 2
  set z := (q.2 - 1 / 2) / 10 with hzdef
  set h := 3 / 5 * (q.1 - 1 / 2) * (Real.sqrt 2 / 2) with hhdef
  have hh : -(213 / 1000) ≤ h ∧ h ≤ 213 / 1000 := by
    constructor <;> rw [hhdef] <;> nlinarith
  have hz : z ∈ Icc (-1 / 20 : ℝ) (1 / 20) := ⟨by linarith, by linarith⟩
  have he : flatAffine (square q) = (-h, h - z, (1 + z) / 4) := rfl
  have hG : 4 * |(1 + z) / 4| - 1 = z := by
    rw [abs_of_nonneg (by linarith [hz.1])]
    ring
  have hz' : z ∈ Icc (-3 / 50 : ℝ) (3 / 50) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hk := skew_of_le (z := z) (by linarith [hz.2])
  have ho := offset_eq (z := z) (by linarith [hz.1]) (by linarith [hz.2])
  have hd := halfDepth_of_ge (z := z) (by linarith [hz.1])
  have hτ : besideLoop (h - z - -h) = 1 := smoothStep_of_ge (by norm_num) (by linarith [hz.2])
  simp only [HasRoom, readBack_eq, across, shear, he, hG, hk, ho, hd, one_mul, hτ,
    slant_of_mem hz', leftEdge_of_mem hz', rightEdge_of_mem hz']
  refine ⟨⟨by rw [abs_lt]; constructor <;> linarith, by linarith, by linarith⟩, by linarith [hz.2],
    by ring, ?_⟩
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · dsimp only
    ring
  · dsimp only
    rw [hhdef]
    ring

end DefectTQFT.Pillow

end
