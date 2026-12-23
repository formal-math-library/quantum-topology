/-
Chords of the unit circle over the segments between the holes of a standard planar domain.
-/
import Canon.Lemmas.Surface.StandardModel
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Chords over the segments between the holes

The real axis meets the disc with `g` holes of the standard surface in `g + 1` segments.  Over
every segment `[left g j, right g j]` we take the chord of the unit circle through the two upper
points over its ends, as an affine function `chord g j`; it lies below the circle exactly over the
segment.  The least of these functions, `height g`, is therefore below the circle exactly over
the segments and near each of them is the chord.  The ends are also described by their images
`stereo x` under the stereographic projection from `(0, 1)`, in which the chord has a formula
without roots.

## Main results

* `FloerAnalysis.BDC.UnlinkChord.chord_sq`: the factorisation over the ends.
* `FloerAnalysis.BDC.UnlinkChord.height_lt_iff`, `FloerAnalysis.BDC.UnlinkChord.lt_height_iff`:
  where the height is below and above the circle.
* `FloerAnalysis.BDC.UnlinkChord.eventually_height_eq`: near a segment the height is its chord.
-/

open Set Filter Topology
open Surface.StandardModel (hole)

noncomputable section

namespace FloerAnalysis.BDC.UnlinkChord

/-- The left end of the segment `j`. -/
def left (g j : ℕ) : ℝ :=
  max (-1) (-1 + (6 * (j : ℝ) - 2) / (3 * g))

/-- The right end of the segment `j`. -/
def right (g j : ℕ) : ℝ :=
  min 1 (-1 + (6 * (j : ℝ) + 2) / (3 * g))

/-- The projection from `(0, 1)` to the axis of the point over `x` on the lower unit semicircle. -/
def stereo (x : ℝ) : ℝ :=
  x / (1 + √(1 - x ^ 2))

/-- The sum of the projected ends. -/
def endSum (g j : ℕ) : ℝ :=
  stereo (left g j) + stereo (right g j)

/-- The product of the projected ends. -/
def endProd (g j : ℕ) : ℝ :=
  stereo (left g j) * stereo (right g j)

/-- The chord over the segment `j`. -/
def chord (g j : ℕ) (x : ℝ) : ℝ :=
  (1 + endProd g j - endSum g j * x) / (1 - endProd g j)

/-- The least chord. -/
def height (g : ℕ) (x : ℝ) : ℝ :=
  (Finset.range (g + 1)).inf' Finset.nonempty_range_add_one fun j => chord g j x

/-- Doubling the projection gives back the point. -/
theorem two_mul_stereo_div {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    2 * stereo x / (1 + stereo x ^ 2) = x := by
  have h1 : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith [hx.1, hx.2])
  have h2 : 0 < 1 + √(1 - x ^ 2) := by positivity
  have h3 : 1 + stereo x ^ 2 = 2 / (1 + √(1 - x ^ 2)) := by
    rw [stereo, div_pow]
    field_simp
    linear_combination h1
  rw [h3, stereo]
  field_simp

/-- The projection stays in the segment. -/
theorem stereo_mem {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : stereo x ∈ Icc (-1 : ℝ) 1 := by
  refine abs_le.1 ?_
  have h2 : 0 ≤ √(1 - x ^ 2) := Real.sqrt_nonneg _
  rw [stereo, abs_div, abs_of_pos (show 0 < 1 + √(1 - x ^ 2) by linarith),
    div_le_one (by linarith)]
  linarith [abs_le.2 hx]

/-- The projection is increasing. -/
theorem stereo_lt {x y : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) (h : x < y) :
    stereo x < stereo y := by
  by_contra hle
  push Not at hle
  obtain ⟨hp, hq⟩ := stereo_mem hx, stereo_mem hy
  have key : y - x = 2 * (stereo y - stereo x) * (1 - stereo x * stereo y) /
      ((1 + stereo x ^ 2) * (1 + stereo y ^ 2)) := by
    conv_lhs => rw [← two_mul_stereo_div hx, ← two_mul_stereo_div hy]
    field_simp
    ring
  have hle1 : 0 ≤ 1 - stereo x * stereo y := by
    nlinarith [hp.1, hp.2, hq.1, hq.2, sq_nonneg (stereo x - stereo y), sq_abs (stereo x)]
  have : y - x ≤ 0 := key ▸ div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) hle1) (by positivity)
  linarith

section

variable {g j : ℕ} (hg : 0 < g) (hj : j ≤ g)
include hg hj

/-- The left end is in the unit segment. -/
theorem left_mem : left g j ∈ Icc (-1 : ℝ) 1 := by
  have hg' : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have hj' : (j : ℝ) ≤ g := Nat.cast_le.2 hj
  refine ⟨le_max_left _ _, max_le (by norm_num) ?_⟩
  have : (6 * (j : ℝ) - 2) / (3 * g) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  linarith

omit hj in
/-- The right end is in the unit segment. -/
theorem right_mem : right g j ∈ Icc (-1 : ℝ) 1 := by
  have hg' : (0 : ℝ) < g := Nat.cast_pos.2 hg
  refine ⟨le_min (by norm_num) ?_, min_le_left _ _⟩
  have : (0 : ℝ) ≤ (6 * (j : ℝ) + 2) / (3 * g) := by positivity
  linarith

/-- The segment is not degenerate. -/
theorem left_lt_right : left g j < right g j := by
  have hg' : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have hj' : (j : ℝ) ≤ g := Nat.cast_le.2 hj
  refine max_lt (lt_min (by norm_num) ?_) (lt_min ?_ ?_)
  · have : (0 : ℝ) < (6 * (j : ℝ) + 2) / (3 * g) := by positivity
    linarith
  · have : (6 * (j : ℝ) - 2) / (3 * g) < 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    linarith
  · gcongr
    linarith

/-- The projected ends increase. -/
theorem stereo_left_lt : stereo (left g j) < stereo (right g j) :=
  stereo_lt (left_mem hg hj) (right_mem hg) (left_lt_right hg hj)

/-- The product of the projected ends is less than one. -/
theorem endProd_lt_one : endProd g j < 1 := by
  obtain ⟨hp, hq⟩ := stereo_mem (left_mem hg hj), stereo_mem (right_mem hg)
  have := stereo_left_lt hg hj
  rw [endProd]
  nlinarith [hp.1, hp.2, hq.1, hq.2]

/-- Over the ends the chord is on the circle: the factorisation. -/
theorem chord_sq (x : ℝ) : ∃ c : ℝ, 0 < c ∧
    chord g j x ^ 2 - (1 - x ^ 2) = c * ((x - left g j) * (x - right g j)) := by
  set p := stereo (left g j)
  set q := stereo (right g j)
  have hd : 0 < 1 - p * q := sub_pos.2 (endProd_lt_one hg hj)
  refine ⟨(1 + p ^ 2) * (1 + q ^ 2) / (1 - p * q) ^ 2, by positivity, ?_⟩
  have hl : left g j = 2 * p / (1 + p ^ 2) := (two_mul_stereo_div (left_mem hg hj)).symm
  have hr : right g j = 2 * q / (1 + q ^ 2) := (two_mul_stereo_div (right_mem hg)).symm
  rw [show chord g j x = (1 + p * q - (p + q) * x) / (1 - p * q) from rfl, hl, hr]
  field_simp
  ring

/-- The chord is non-negative on the unit segment. -/
theorem chord_nonneg {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ chord g j x := by
  obtain ⟨hp, hq⟩ := stereo_mem (left_mem hg hj), stereo_mem (right_mem hg)
  refine div_nonneg ?_ (sub_pos.2 (endProd_lt_one hg hj)).le
  have h1 : 0 ≤ (1 - x) * ((1 + stereo (left g j)) * (1 + stereo (right g j))) :=
    mul_nonneg (by linarith [hx.2]) (mul_nonneg (by linarith [hp.1]) (by linarith [hq.1]))
  have h2 : 0 ≤ (1 + x) * ((1 - stereo (left g j)) * (1 - stereo (right g j))) :=
    mul_nonneg (by linarith [hx.1]) (mul_nonneg (by linarith [hp.2]) (by linarith [hq.2]))
  rw [endSum, endProd]
  nlinarith

/-- The chord is below the circle exactly over the open segment. -/
theorem chord_lt_iff {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    chord g j x < √(1 - x ^ 2) ↔ x ∈ Ioo (left g j) (right g j) := by
  obtain ⟨c, hc, he⟩ := chord_sq hg hj x
  have hlr := left_lt_right hg hj
  rw [Real.lt_sqrt (chord_nonneg hg hj hx), ← sub_neg, he, mem_Ioo]
  refine ⟨fun h => ?_, fun h => mul_neg_of_pos_of_neg hc
    (mul_neg_of_pos_of_neg (by linarith [h.1]) (by linarith [h.2]))⟩
  rcases mul_neg_iff.1 (neg_of_mul_neg_right h hc.le) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    constructor <;> linarith

/-- The chord is above the circle exactly off the closed segment. -/
theorem lt_chord_iff {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    √(1 - x ^ 2) < chord g j x ↔ x ∉ Icc (left g j) (right g j) := by
  obtain ⟨c, hc, he⟩ := chord_sq hg hj x
  have hlr := left_lt_right hg hj
  rw [Real.sqrt_lt (by nlinarith [hx.1, hx.2]) (chord_nonneg hg hj hx), ← sub_pos, he,
    mul_pos_iff_of_pos_left hc, mul_pos_iff, mem_Icc, not_and_or, not_le, not_le]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    exacts [.inr (by linarith), .inl (by linarith)]
  · rintro (h | h)
    exacts [.inr ⟨by linarith, by linarith⟩, .inl ⟨by linarith, by linarith⟩]

end

/-- The position of a point in sixths of the distance of the centres. -/
private theorem mem_segment_iff {g j : ℕ} (hg : 0 < g) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    x ∈ Icc (left g j) (right g j) ↔ |(x + 1) * (3 * g) - 6 * j| ≤ 2 := by
  have hg' : (0 : ℝ) < 3 * g := by positivity
  rw [mem_Icc, left, right, max_le_iff, le_min_iff, abs_le, and_iff_right hx.1,
    and_iff_right hx.2, ← le_sub_iff_add_le', ← sub_le_iff_le_add', div_le_iff₀ hg',
    le_div_iff₀ hg']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Off the left and right rim, being in an open segment is being strictly within a third. -/
private theorem mem_segment_iff' {g j : ℕ} (hg : 0 < g) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    x ∈ Ioo (left g j) (right g j) ↔ |(x + 1) * (3 * g) - 6 * j| < 2 := by
  have hg' : (0 : ℝ) < 3 * g := by positivity
  rw [mem_Ioo, left, right, max_lt_iff, lt_min_iff, abs_lt, and_iff_right hx.1,
    and_iff_right hx.2, ← lt_sub_iff_add_lt', ← sub_lt_iff_lt_add', div_lt_iff₀ hg',
    lt_div_iff₀ hg']
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The hole in sixths of the distance of the centres. -/
private theorem hole_eq {g : ℕ} (i : Fin g) (x : ℝ) :
    hole g i x 0 * (3 * g) ^ 2 = ((x + 1) * (3 * g) - (6 * (i : ℕ) + 3)) ^ 2 - 1 := by
  have hg : (0 : ℝ) < g := Nat.cast_pos.2 (Fin.pos i)
  rw [hole]
  field_simp
  ring

/-- Outside all closed segments one is in an open hole, and conversely. -/
theorem forall_notMem_segment_iff {g : ℕ} (hg : 0 < g) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (∀ j ≤ g, x ∉ Icc (left g j) (right g j)) ↔ ∃ i : Fin g, hole g i x 0 < 0 := by
  set t := (x + 1) * (3 * g) with ht
  have hg' : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have ht0 : 0 ≤ t := mul_nonneg (by linarith [hx.1]) (by positivity)
  have ht1 : t ≤ 6 * g := by nlinarith [hx.2]
  have hhole : ∀ i : Fin g, hole g i x 0 < 0 ↔ |t - (6 * (i : ℕ) + 3)| < 1 := fun i => by
    rw [← mul_lt_mul_iff_left₀ (show (0 : ℝ) < (3 * g) ^ 2 by positivity), zero_mul, hole_eq, ← ht,
      sub_neg, sq_lt_one_iff_abs_lt_one]
  simp only [mem_segment_iff hg hx, not_le, hhole]
  constructor
  · intro h
    set k := ⌊t / 6⌋₊
    have hk1 : (6 : ℝ) * k ≤ t := by linarith [Nat.floor_le (by positivity : 0 ≤ t / 6)]
    have hk2 : t < 6 * k + 6 := by linarith [Nat.lt_floor_add_one (t / 6)]
    have hkg : k ≤ g := by
      have : (k : ℝ) ≤ g := by linarith
      exact_mod_cast this
    have hk := lt_abs.1 (h k hkg)
    have hlt : k < g := by
      by_contra hge
      have : (g : ℝ) ≤ k := Nat.cast_le.2 (not_lt.1 hge)
      rcases hk with hk | hk <;> linarith
    have hk' := lt_abs.1 (h (k + 1) hlt)
    push_cast at hk'
    refine ⟨⟨k, hlt⟩, abs_lt.2 ?_⟩
    rcases hk with hk | hk <;> rcases hk' with hk' | hk' <;>
      constructor <;> simp only [] <;> linarith
  · rintro ⟨i, hi⟩ j -
    obtain ⟨h1, h2⟩ := abs_lt.1 hi
    rw [lt_abs]
    rcases le_or_gt j i with h | h
    · have : (j : ℝ) ≤ (i : ℕ) := Nat.cast_le.2 h
      left; linarith
    · have : ((i : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast h
      right; linarith

/-- Away from the rim, outside all open segments one is in a closed hole, and conversely. -/
theorem forall_notMem_openSegment_iff {g : ℕ} (hg : 0 < g) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (∀ j ≤ g, x ∉ Ioo (left g j) (right g j)) ↔ ∃ i : Fin g, hole g i x 0 ≤ 0 := by
  set t := (x + 1) * (3 * g) with ht
  have hg' : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have ht0 : 0 < t := mul_pos (by linarith [hx.1]) (by positivity)
  have ht1 : t < 6 * g := by nlinarith [hx.2]
  have hhole : ∀ i : Fin g, hole g i x 0 ≤ 0 ↔ |t - (6 * (i : ℕ) + 3)| ≤ 1 := fun i => by
    rw [← mul_le_mul_iff_left₀ (show (0 : ℝ) < (3 * g) ^ 2 by positivity), zero_mul, hole_eq, ← ht,
      sub_nonpos, sq_le_one_iff_abs_le_one]
  simp only [mem_segment_iff' hg hx, not_lt, hhole]
  constructor
  · intro h
    set k := ⌊t / 6⌋₊
    have hk1 : (6 : ℝ) * k ≤ t := by linarith [Nat.floor_le (by positivity : 0 ≤ t / 6)]
    have hk2 : t < 6 * k + 6 := by linarith [Nat.lt_floor_add_one (t / 6)]
    have hlt : k < g := by
      have : (k : ℝ) < g := by linarith
      exact_mod_cast this
    have hk := le_abs.1 (h k hlt.le)
    have hk' := le_abs.1 (h (k + 1) hlt)
    push_cast at hk'
    refine ⟨⟨k, hlt⟩, abs_le.2 ?_⟩
    rcases hk with hk | hk <;> rcases hk' with hk' | hk' <;>
      constructor <;> simp only [] <;> linarith
  · rintro ⟨i, hi⟩ j -
    obtain ⟨h1, h2⟩ := abs_le.1 hi
    rw [le_abs]
    rcases le_or_gt j i with h | h
    · have : (j : ℝ) ≤ (i : ℕ) := Nat.cast_le.2 h
      left; linarith
    · have : ((i : ℕ) : ℝ) + 1 ≤ j := by exact_mod_cast h
      right; linarith

/-- The height is continuous. -/
theorem continuous_height (g : ℕ) : Continuous (height g) :=
  Continuous.finset_inf'_apply _ fun j _ => by unfold chord; fun_prop

variable {g : ℕ} (hg : 0 < g) {x : ℝ}
include hg

/-- The height is non-negative on the unit segment. -/
theorem height_nonneg (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ height g x :=
  Finset.le_inf' _ _ fun _ hj => chord_nonneg hg (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) hx

/-- The height is above the circle exactly in the open holes. -/
theorem lt_height_iff (hx : x ∈ Icc (-1 : ℝ) 1) :
    √(1 - x ^ 2) < height g x ↔ ∃ i : Fin g, hole g i x 0 < 0 := by
  rw [height, Finset.lt_inf'_iff, ← forall_notMem_segment_iff hg hx]
  simp only [Finset.mem_range, Nat.lt_succ_iff]
  exact forall₂_congr fun j hj => lt_chord_iff hg hj hx

/-- Away from the rim the height is below the circle exactly off the closed holes. -/
theorem height_lt_iff (hx : x ∈ Ioo (-1 : ℝ) 1) :
    height g x < √(1 - x ^ 2) ↔ ∀ i : Fin g, 0 < hole g i x 0 := by
  rw [← not_iff_not, not_lt]
  push Not
  rw [← forall_notMem_openSegment_iff hg hx, height, Finset.le_inf'_iff]
  simp only [Finset.mem_range, Nat.lt_succ_iff]
  exact forall₂_congr fun j hj => not_lt.symm.trans
    (not_congr (chord_lt_iff hg hj (Ioo_subset_Icc_self hx)))

/-- Near a point of a segment the height is its chord. -/
theorem eventually_height_eq {j : ℕ} (hj : j ≤ g) (hx : x ∈ Icc (left g j) (right g j)) :
    ∀ᶠ y in 𝓝 x, height g y = chord g j y := by
  have hxI : x ∈ Icc (-1 : ℝ) 1 :=
    ⟨(left_mem hg hj).1.trans hx.1, hx.2.trans (right_mem hg).2⟩
  have hle : chord g j x ≤ √(1 - x ^ 2) := not_lt.1 fun h => (lt_chord_iff hg hj hxI).1 h hx
  have hev : ∀ᶠ y in 𝓝 x, ∀ k ∈ Finset.range (g + 1), chord g j y ≤ chord g k y := by
    refine (Filter.eventually_all_finset _).2 fun k hk => ?_
    rcases eq_or_ne k j with rfl | hkj
    · exact Eventually.of_forall fun _ => le_rfl
    have hk' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hlt : chord g j x < chord g k x := by
      refine hle.trans_lt ((lt_chord_iff hg hk' hxI).2 fun hxk => ?_)
      rw [mem_segment_iff hg hxI] at hxk
      have h1 := (mem_segment_iff hg hxI).1 hx
      obtain ⟨hk1, hk2⟩ := abs_le.1 hxk
      obtain ⟨hj1, hj2⟩ := abs_le.1 h1
      rcases lt_or_gt_of_ne hkj with h | h
      · have : (k : ℝ) + 1 ≤ j := by exact_mod_cast h
        linarith
      · have : (j : ℝ) + 1 ≤ k := by exact_mod_cast h
        linarith
    have hc : ∀ k, Continuous (chord g k) := fun k => by unfold chord; fun_prop
    exact ((hc j).continuousAt.eventually_lt (hc k).continuousAt hlt).mono fun _ => le_of_lt
  filter_upwards [hev] with y hy
  exact le_antisymm (Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
    (Finset.le_inf' _ _ hy)

end FloerAnalysis.BDC.UnlinkChord

end
