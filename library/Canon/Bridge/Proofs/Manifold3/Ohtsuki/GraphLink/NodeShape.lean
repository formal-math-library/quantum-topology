/-
The polar shapes between which the three turns at a vertex of a graph link move.
-/
import Canon.Bridge.Proofs.Clasper.Polar.Signs
import Canon.Bridge.Proofs.Clasper.Model.Node

/-!
# The polar shapes of a turn at a vertex

A turn with its strands is a polar graph over `0 < φ < 2π`, a U whose legs lie on the lines
`Im ζ = ±8/5`.  The first shape follows the standard core up to `cos φ = 81/100`.  The last one
has its height linear in the coordinates along the axes of the node, so it lies in a coordinate
plane; its bottom is nearer to the centre than its back, and its top crosses the axis
nearer than the back does.  So the three turned copies meet only
where the heights of the plane and of `Clasper.Polar.auxHeight` are ordered alike.

## Main definitions and results

* `Clasper.GraphLink.turnRadius`, `Clasper.GraphLink.ovalRadius`,
  `Clasper.GraphLink.planeHeight`: the shapes.
* `Clasper.GraphLink.radius_lt_of_top`, `Clasper.GraphLink.ovalRadius_lt_of_bottom`: where
  the two orders of the heights differ, the copies are apart.
-/

open Set Function Real
open scoped ContDiff Topology

noncomputable section

namespace Clasper.GraphLink

open Polar (coreRadius)
open ModelBridge (breadth)

/-- The weight of the straight legs in the first shape. -/
def legWeight (φ : ℝ) : ℝ := smoothTransition ((cos φ - 81 / 100) * (100 / 3))

/-- The first shape: the core, continued by the two legs. -/
def turnRadius (φ : ℝ) : ℝ :=
  (1 - legWeight φ) * coreRadius φ + legWeight φ * (8 / 5 / |sin φ|)

/-- The weight of the two horizontal sides in the last shape. -/
def frontWeight (φ : ℝ) : ℝ := smoothTransition (1 + 10 * cos φ)

/-- The weight with which the lower side comes down to its leg. -/
def dropWeight (φ : ℝ) : ℝ := smoothTransition (5 * (cos φ - 3 / 5))

/-- The upper side at `Im ζ = 8/5` and the lower side, going from `-1` down to `-8/5`. -/
def sideRadius (φ : ℝ) : ℝ :=
  (13 / 10 + 3 / 10 * dropWeight φ) / |sin φ| + 3 / 10 * (1 - dropWeight φ) / sin φ

/-- The radius at the back of the last shape: largest in the middle of the back, larger at the
upper half than at the lower one. -/
def backRadius (φ : ℝ) : ℝ := 73 / 50 + 4 / 25 * sin φ - 3 / 10 * sin φ ^ 2

/-- The last shape: an egg at the back, continued by the two sides. -/
def ovalRadius (φ : ℝ) : ℝ :=
  (1 - frontWeight φ) * backRadius φ + frontWeight φ * sideRadius φ

/-- The height of the point with polar coordinates `φ`, `ρ` of the first coordinate plane. -/
def planeHeight (φ ρ : ℝ) : ℝ := ρ / breadth * (√3 / 2 * cos φ + 3 / 2 * sin φ) / 100

/-- The breadth of the model is positive. -/
theorem breadth_pos : 0 < breadth := by norm_num [breadth]

/-- The weight of the legs lies between `0` and `1`. -/
theorem legWeight_mem (φ : ℝ) : legWeight φ ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The weight of the sides lies between `0` and `1`. -/
theorem frontWeight_mem (φ : ℝ) : frontWeight φ ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The weight of the drop lies between `0` and `1`. -/
theorem dropWeight_mem (φ : ℝ) : dropWeight φ ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- The legs have no weight for `cos φ ≤ 81 / 100`. -/
theorem legWeight_eq_zero {φ : ℝ} (h : cos φ ≤ 81 / 100) : legWeight φ = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The legs have full weight for `21 / 25 ≤ cos φ`. -/
theorem legWeight_eq_one {φ : ℝ} (h : 21 / 25 ≤ cos φ) : legWeight φ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The sides have no weight for `cos φ ≤ -1 / 10`. -/
theorem frontWeight_eq_zero {φ : ℝ} (h : cos φ ≤ -1 / 10) : frontWeight φ = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The sides have full weight for `0 ≤ cos φ`. -/
theorem frontWeight_eq_one {φ : ℝ} (h : 0 ≤ cos φ) : frontWeight φ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The lower side has not come down for `cos φ ≤ 3 / 5`. -/
theorem dropWeight_eq_zero {φ : ℝ} (h : cos φ ≤ 3 / 5) : dropWeight φ = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

/-- The lower side has come down fully for `4 / 5 ≤ cos φ`. -/
theorem dropWeight_eq_one {φ : ℝ} (h : 4 / 5 ≤ cos φ) : dropWeight φ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

/-- The first shape has period `2 π`. -/
theorem periodic_turnRadius : Periodic turnRadius (2 * π) := fun φ => by
  simp only [turnRadius, legWeight, cos_add_two_pi, sin_add_two_pi, Polar.periodic_coreRadius φ]

/-- The last shape has period `2 π`. -/
theorem periodic_ovalRadius : Periodic ovalRadius (2 * π) := fun φ => by
  simp only [ovalRadius, backRadius, sideRadius, frontWeight, dropWeight, cos_add_two_pi,
    sin_add_two_pi]

/-- The sine is non-zero where the cosine is strictly between `-1` and `1`. -/
theorem sin_ne_zero_of_cos {φ : ℝ} (h : cos φ < 1) (h' : -1 < cos φ) : sin φ ≠ 0 := fun e => by
  nlinarith [Real.sin_sq_add_cos_sq φ]

/-- The upper side is the line at height `8 / 5`. -/
theorem sideRadius_of_pos {φ : ℝ} (h : 0 < sin φ) : sideRadius φ = 8 / 5 / sin φ := by
  rw [sideRadius, abs_of_pos h]; ring

/-- The lower side has depth between `1` and `8 / 5`, by the weight of the drop. -/
theorem sideRadius_of_neg {φ : ℝ} (h : sin φ < 0) :
    sideRadius φ = (1 + 3 / 5 * dropWeight φ) / -sin φ := by
  rw [sideRadius, abs_of_neg h, div_neg, div_neg]; ring

/-- A side lies between the heights `1` and `8 / 5`. -/
theorem sideRadius_mem {φ : ℝ} (h : sin φ ≠ 0) :
    sideRadius φ ∈ Icc (1 / |sin φ|) (8 / 5 / |sin φ|) := by
  obtain ⟨h0, h1⟩ := dropWeight_mem φ
  rcases lt_or_gt_of_ne h with hs | hs
  · rw [sideRadius_of_neg hs, abs_of_neg hs, mem_Icc, div_le_div_iff_of_pos_right (neg_pos.2 hs),
      div_le_div_iff_of_pos_right (neg_pos.2 hs)]
    constructor <;> linarith
  · rw [sideRadius_of_pos hs, abs_of_pos hs, mem_Icc, div_le_div_iff_of_pos_right hs]
    constructor <;> linarith

/-- The back radius lies between `1` and `3 / 2`. -/
theorem backRadius_mem (φ : ℝ) : backRadius φ ∈ Icc (1 : ℝ) (3 / 2) := by
  have h1 := neg_one_le_sin φ
  have h2 := sin_le_one φ
  rw [backRadius]
  constructor
  · nlinarith [mul_nonneg (show 0 ≤ sin φ + 1 by linarith) (show 0 ≤ 1 - sin φ by linarith)]
  · nlinarith [sq_nonneg (sin φ - 4 / 15)]

/-- The first shape stays outside the unit circle. -/
theorem one_le_turnRadius {φ : ℝ} (h : cos φ < 1) : 1 ≤ turnRadius φ := by
  have hc := Polar.one_le_coreRadius φ
  rcases le_or_gt (cos φ) (81 / 100) with hl | hl
  · rw [turnRadius, legWeight_eq_zero hl]; linarith
  have hs := abs_pos.2 (sin_ne_zero_of_cos h (by linarith))
  have : 1 ≤ 8 / 5 / |sin φ| := by
    rw [le_div_iff₀ hs]; linarith [abs_sin_le_one φ]
  obtain ⟨h0, h1⟩ := legWeight_mem φ
  rw [turnRadius]
  nlinarith [mul_le_mul_of_nonneg_left this h0, mul_le_mul_of_nonneg_left hc (sub_nonneg.2 h1)]

/-- The last shape stays outside the unit circle. -/
theorem one_le_ovalRadius {φ : ℝ} (h : cos φ < 1) : 1 ≤ ovalRadius φ := by
  have hs := neg_one_le_sin φ
  obtain ⟨h0, h1⟩ := frontWeight_mem φ
  have hb := (backRadius_mem φ).1
  rcases le_or_gt (cos φ) (-1 / 10) with hl | hl
  · rw [ovalRadius, frontWeight_eq_zero hl]; linarith
  have hne := sin_ne_zero_of_cos h (by linarith)
  have : 1 ≤ sideRadius φ :=
    le_trans (by rw [le_div_iff₀ (abs_pos.2 hne)]; linarith [abs_sin_le_one φ])
      (sideRadius_mem hne).1
  rw [ovalRadius]
  nlinarith [mul_le_mul_of_nonneg_left this h0,
    mul_le_mul_of_nonneg_left hb (sub_nonneg.2 h1)]

/-- Far along a leg both shapes are beyond `5/2`. -/
theorem five_halves_le_radius {φ : ℝ} (h : 4 / 5 ≤ cos φ) (h1 : cos φ < 1) :
    5 / 2 ≤ turnRadius φ ∧ 5 / 2 ≤ ovalRadius φ := by
  have hne := sin_ne_zero_of_cos h1 (by linarith)
  have hs := abs_pos.2 hne
  have hs6 : |sin φ| ≤ 3 / 5 :=
    abs_le_of_sq_le_sq (by nlinarith [Real.sin_sq_add_cos_sq φ]) (by norm_num)
  have hline : 5 / 2 ≤ 8 / 5 / |sin φ| := by rw [le_div_iff₀ hs]; linarith
  refine ⟨?_, ?_⟩
  · have hc : 5 / 2 ≤ coreRadius φ := by
      rw [coreRadius]
      have : (19 : ℝ) / 10 ≤ √(cos φ ^ 2 + 3) := Real.le_sqrt_of_sq_le (by nlinarith)
      linarith
    obtain ⟨g0, g1⟩ := legWeight_mem φ
    rw [turnRadius]
    nlinarith [mul_le_mul_of_nonneg_left hline g0,
      mul_le_mul_of_nonneg_left hc (sub_nonneg.2 g1)]
  · rw [ovalRadius, frontWeight_eq_one (by linarith), sideRadius, dropWeight_eq_one h]
    linarith [show (13 / 10 + 3 / 10 * 1) / |sin φ| + 3 / 10 * (1 - 1) / sin φ =
      8 / 5 / |sin φ| by ring]

/-- Away from the legs both shapes are within `2`. -/
theorem radius_le_two {φ : ℝ} (h : cos φ ≤ 1 / 5) : turnRadius φ ≤ 2 ∧ ovalRadius φ ≤ 2 := by
  refine ⟨?_, ?_⟩
  · rw [turnRadius, legWeight_eq_zero (by linarith), coreRadius]
    nlinarith [Polar.sqrt_sq_eq φ, Real.sqrt_nonneg (cos φ ^ 2 + 3), neg_one_le_cos φ]
  · obtain ⟨g0, g1⟩ := frontWeight_mem φ
    rcases le_or_gt (cos φ) (-1 / 10) with hl | hl
    · rw [ovalRadius, frontWeight_eq_zero hl]; linarith [(backRadius_mem φ).2]
    have hs : 4 / 5 ≤ |sin φ| := by
      nlinarith [Real.sin_sq_add_cos_sq φ, sq_abs (sin φ), abs_nonneg (sin φ)]
    have : sideRadius φ ≤ 2 := by
      refine (sideRadius_mem (abs_pos.1 (lt_of_lt_of_le (by norm_num) hs))).2.trans ?_
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hs)]; linarith
    rw [ovalRadius]
    nlinarith [mul_le_mul_of_nonneg_left this g0, mul_le_mul_of_nonneg_left
      (show backRadius φ ≤ 2 by linarith [(backRadius_mem φ).2]) (sub_nonneg.2 g1)]

/-- Where both orders of heights say that the second point is higher, around the top, both shapes
are farther out at the second angle. -/
theorem radius_lt_of_top {φ : ℝ} (ha : 0 ≤ √3 * cos φ + sin φ) (hk : 1 / 3 ≤ Polar.auxCos φ)
    (h1 : cos (φ - 2 * π / 3) < 1) :
    turnRadius φ < turnRadius (φ - 2 * π / 3) ∧ ovalRadius φ < ovalRadius (φ - 2 * π / 3) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsc := Real.sin_sq_add_cos_sq φ
  rw [Polar.auxCos] at hk
  have hc : cos φ ≤ 0 := by
    nlinarith [Real.sqrt_pos.2 (two_pos (α := ℝ)), sin_le_one φ]
  have hs0 : 0 ≤ sin φ := by nlinarith [Real.sqrt_nonneg 3]
  have hle : -(√3 * cos φ) ≤ sin φ := by linarith
  have hsq : (-(√3 * cos φ)) ^ 2 ≤ sin φ ^ 2 :=
    pow_le_pow_left₀ (by nlinarith [Real.sqrt_nonneg 3]) hle 2
  rw [neg_sq, mul_pow, hs3] at hsq
  have hc' : -1 / 2 ≤ cos φ := by nlinarith only [hc, hsq, hsc]
  have hs : 43 / 50 ≤ sin φ := by nlinarith only [hs0, hsq, hsc]
  have hψ : 4 / 5 ≤ cos (φ - 2 * π / 3) := by
    rw [Polar.cos_sub_third]
    have : (173 : ℝ) / 100 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    rcases le_or_gt (cos φ) (-1 / 6) with hd | hd
    · nlinarith [mul_le_mul this hs (by norm_num) (Real.sqrt_nonneg 3)]
    · have : 98 / 100 ≤ sin φ := by nlinarith
      nlinarith [mul_le_mul ‹(173 : ℝ) / 100 ≤ √3› this (by norm_num) (Real.sqrt_nonneg 3)]
  obtain ⟨a1, a2⟩ := five_halves_le_radius hψ h1
  obtain ⟨b1, b2⟩ := radius_le_two (by linarith : cos φ ≤ 1 / 5)
  exact ⟨by linarith, by linarith⟩

/-- Where the orders of heights say so around the bottom, the last shape is farther out at the
second angle. -/
theorem ovalRadius_lt_of_bottom {φ : ℝ} (ha : √3 * cos φ + sin φ ≤ 0)
    (hk : Polar.auxCos φ ≤ 1 / 3) : ovalRadius φ < ovalRadius (φ - 2 * π / 3) := by
  have hs2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb2 : (141 : ℝ) / 100 ≤ √2 ∧ √2 ≤ 142 / 100 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), by rw [Real.sqrt_le_iff]; norm_num⟩
  have hb3 : (173 : ℝ) / 100 ≤ √3 ∧ √3 ≤ 174 / 100 :=
    ⟨Real.le_sqrt_of_sq_le (by norm_num), by rw [Real.sqrt_le_iff]; norm_num⟩
  have hsc := Real.sin_sq_add_cos_sq φ
  rw [Polar.auxCos] at hk
  have hk' : sin φ ≤ 1 + 2 * √2 * cos φ := by linarith
  have hs0 : sin φ < 0 := by
    by_contra hn
    rw [not_lt] at hn
    have hc : cos φ ≤ 0 := by nlinarith only [ha, hn, hb3.1]
    have h36 : -36 / 100 ≤ cos φ := by nlinarith only [hk', hn, hb2.1, hc]
    have hs63 : sin φ ≤ 63 / 100 := by nlinarith only [ha, h36, hb3.2, hc, hk', hb2.1]
    nlinarith only [hn, hs63, h36, hc, hsc]
  have hc1 : cos φ ≤ 1 / 2 := by
    rcases le_or_gt (cos φ) 0 with hc | hc
    · linarith
    have hsq : (√3 * cos φ) ^ 2 ≤ (-sin φ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [neg_sq, mul_pow, hs3] at hsq
    nlinarith only [hsq, hsc, hc]
  have hc2 : -64 / 100 ≤ cos φ := by
    by_contra hc
    rw [not_le] at hc
    have hneg : sin φ ≤ 1 + 282 / 100 * cos φ := by nlinarith only [hk', hc, hb2.1]
    nlinarith only [hneg, hc, hsc]
  have hs : sin φ ≤ -76 / 100 := by nlinarith only [hs0, hc1, hc2, hsc]
  set ψ := φ - 2 * π / 3 with hψdef
  have hψc : cos ψ ≤ -1 / 10 := by
    rw [hψdef, Polar.cos_sub_third]
    nlinarith only [mul_le_mul_of_nonpos_right hb3.1 hs0.le, hs, hc2]
  have hψs : 0 ≤ sin ψ := by
    rw [hψdef, Polar.sin_sub_third]; linarith
  rw [ovalRadius, ovalRadius, frontWeight_eq_zero hψc]
  -- the back is beyond `6/5` at the second angle and within it at the first
  have hψb : 6 / 5 ≤ backRadius ψ := by
    rw [backRadius]
    nlinarith only [hψs, sin_le_one ψ, mul_nonneg hψs (sub_nonneg.2 (sin_le_one ψ))]
  have hφb : backRadius φ < 6 / 5 := by
    rw [backRadius]
    nlinarith only [hs, neg_one_le_sin φ]
  obtain ⟨g0, g1⟩ := frontWeight_mem φ
  rcases le_or_gt (cos φ) (-1 / 10) with hl | hl
  · rw [frontWeight_eq_zero hl]; linarith
  have hs' : sin φ ≤ -85 / 100 := by nlinarith only [hs0, hc1, hl, hsc]
  have : sideRadius φ < 6 / 5 := by
    rw [sideRadius_of_neg hs0, dropWeight_eq_zero (by linarith), div_lt_iff₀ (by linarith)]
    linarith
  have := (convex_Iio (6 / 5 : ℝ)) hφb this (sub_nonneg.2 g1) g0 (sub_add_cancel 1 _)
  simp only [smul_eq_mul, mem_Iio] at this
  linarith

/-- In the band the two shapes are the two legs. -/
theorem radius_eq_leg {φ : ℝ} (h : 21 / 25 ≤ cos φ) :
    turnRadius φ = 8 / 5 / |sin φ| ∧ ovalRadius φ = 8 / 5 / |sin φ| := by
  refine ⟨by rw [turnRadius, legWeight_eq_one h]; ring, ?_⟩
  rw [ovalRadius, frontWeight_eq_one (by linarith), sideRadius, dropWeight_eq_one (by linarith)]
  ring

end Clasper.GraphLink
