/-
Topological tubes about the Borromean rings, cut out by the neighbourhoods of the skew edges.
-/
import Canon.Bridge.Proofs.TuraevViro.BorromeanGluing
import Canon.Lemmas.Knot.BorromeanRings
import Mathlib.Analysis.Complex.Circle

/-!
# Tubes about the Borromean rings in octant coordinates

The point `(z, w)` of the `i`-th tube lies in the octant of the signs of `re z`, `im z` and `im w`,
over the point of the cube at height `(im z) ^ 2` along the skew edge `i` whose distances from the
two faces at the edge are proportional to `‖w‖ ± re w`, the gauge being `3 ‖w‖ / (1 + 2 ‖w‖)`.
So `borromeanCore` is the complement of the three open unit tubes.

## Main results

* `Knot.BorromeanIdeal.isOpenEmbedding_coreTube`, `Knot.BorromeanIdeal.disjoint_range_coreTube`
* `Knot.BorromeanIdeal.range_coreTube_core`: the cores are the three components.
* `Knot.BorromeanIdeal.borromeanCore_eq`: the core is the exterior of the unit tubes.
-/

noncomputable section

open Set Metric Filter Topology Hyperbolic.Borromean Knot.BorromeanCells
open scoped Manifold
open Canon (SphereThree)

namespace Knot.BorromeanIdeal

/-- Every index is one of three consecutive ones. -/
theorem fin_three_cases : ∀ i k : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 2 := by decide

theorem continuous_edgeGauge : Continuous fun x : ℝ × ℝ × ℝ =>
    edgeGauge (max 0 x.1) x.2.1 x.2.2 := by
  unfold edgeGauge
  fun_prop (disch := intro x; positivity)

theorem edgeGauge_mul {t : ℝ} (ht : 0 ≤ t) (u p q : ℝ) :
    edgeGauge u (t * p) (t * q) = t * edgeGauge u p q := by
  simp only [edgeGauge, mul_max_of_nonneg _ _ ht]
  congr 1
  · congr 1 <;> ring
  · ring

theorem three_halves_mul_le_edgeGauge {u p q : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hp : 0 ≤ p)
    (hq : 0 ≤ q) : 3 / 2 * (p + q) ≤ edgeGauge u p q := by
  refine le_max_of_le_right ?_
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- The height along the edge. -/
def edgeHeight (x : Circle × ℂ) : ℝ := (x.1 : ℂ).im ^ 2

theorem edgeHeight_mem (x : Circle × ℂ) : 0 ≤ edgeHeight x ∧ edgeHeight x ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  have := Circle.normSq_coe x.1
  rw [Complex.normSq_apply] at this
  rw [edgeHeight]
  nlinarith [mul_self_nonneg (x.1 : ℂ).re]

/-- The two halves `(‖w‖ ± re w) / 2`. -/
def halves (w : ℂ) : ℝ × ℝ := ((‖w‖ + w.re) / 2, (‖w‖ - w.re) / 2)

theorem halves_nonneg (w : ℂ) : 0 ≤ (halves w).1 ∧ 0 ≤ (halves w).2 := by
  have := abs_le.1 (Complex.abs_re_le_norm w)
  constructor <;> simp only [halves] <;> linarith

theorem halves_add (w : ℂ) : (halves w).1 + (halves w).2 = ‖w‖ := by
  simp only [halves]; ring

theorem four_mul_halves (w : ℂ) : 4 * ((halves w).1 * (halves w).2) = w.im ^ 2 := by
  have h : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [halves]
  linear_combination h

/-- The factor taking the halves to the two distances. -/
def edgeScale (x : Circle × ℂ) : ℝ :=
  3 * ‖x.2‖ / ((1 + 2 * ‖x.2‖) * edgeGauge (edgeHeight x) (halves x.2).1 (halves x.2).2)

theorem edgeGauge_halves_pos {x : Circle × ℂ} (hx : x.2 ≠ 0) :
    0 < edgeGauge (edgeHeight x) (halves x.2).1 (halves x.2).2 :=
  lt_of_lt_of_le (by rw [halves_add]; positivity) (three_halves_mul_le_edgeGauge
    (edgeHeight_mem x).1
    (edgeHeight_mem x).2 (halves_nonneg _).1 (halves_nonneg _).2)

theorem edgeScale_nonneg (x : Circle × ℂ) : 0 ≤ edgeScale x :=
  div_nonneg (by positivity) (mul_nonneg (by positivity) ((mul_nonneg (by norm_num)
    (add_nonneg (halves_nonneg x.2).1 (halves_nonneg x.2).2)).trans (three_halves_mul_le_edgeGauge
    (edgeHeight_mem x).1 (edgeHeight_mem x).2 (halves_nonneg _).1 (halves_nonneg _).2)))

theorem edgeScale_le (x : Circle × ℂ) : edgeScale x ≤ 2 := by
  rcases eq_or_ne x.2 0 with h | h
  · simp [edgeScale, h]
  · rw [edgeScale, div_le_iff₀ (mul_pos (by positivity) (edgeGauge_halves_pos h))]
    have := three_halves_mul_le_edgeGauge (edgeHeight_mem x).1 (edgeHeight_mem x).2
      (halves_nonneg x.2).1 (halves_nonneg x.2).2
    rw [halves_add] at this
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg zero_le_two (norm_nonneg x.2)),
      sq_nonneg ‖x.2‖]

/-- The distances from the two faces at the edge. -/
def edgeDist (x : Circle × ℂ) : ℝ × ℝ :=
  (edgeScale x * (halves x.2).1, edgeScale x * (halves x.2).2)

theorem edgeDist_nonneg (x : Circle × ℂ) : 0 ≤ (edgeDist x).1 ∧ 0 ≤ (edgeDist x).2 :=
  ⟨mul_nonneg (edgeScale_nonneg x) (halves_nonneg _).1,
    mul_nonneg (edgeScale_nonneg x) (halves_nonneg _).2⟩

theorem edgeGauge_edgeDist (x : Circle × ℂ) :
    edgeGauge (edgeHeight x) (edgeDist x).1 (edgeDist x).2 = 3 * ‖x.2‖ / (1 + 2 * ‖x.2‖) := by
  rw [edgeDist, edgeGauge_mul (edgeScale_nonneg x), edgeScale]
  rcases eq_or_ne x.2 0 with h | h
  · simp [h]
  · have := (edgeGauge_halves_pos h).ne'
    field_simp

theorem edgeDist_lt_half (x : Circle × ℂ) : (edgeDist x).1 < 1 / 2 ∧ (edgeDist x).2 < 1 / 2 := by
  have h : edgeGauge (edgeHeight x) (edgeDist x).1 (edgeDist x).2 < 3 / 2 := by
    rw [edgeGauge_edgeDist, div_lt_iff₀ (by positivity)]; linarith [norm_nonneg x.2]
  rw [edgeGauge_lt_iff (edgeHeight_mem x).1] at h
  constructor <;> linarith [edgeDist_nonneg x]

theorem continuous_edgeDist : Continuous edgeDist := by
  have hhalves : Continuous halves := by unfold halves; fun_prop
  have hheight : Continuous edgeHeight := by unfold edgeHeight; fun_prop
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x.2 0 with h | h
  · have h0 : edgeDist x = 0 := by simp [edgeDist, edgeScale, h]
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun y => ?_)
      (show Tendsto (fun y : Circle × ℂ => 2 * ‖y.2‖) (𝓝 x) (𝓝 0) by
        simpa [h] using ((continuous_snd.norm).const_mul (2 : ℝ)).tendsto x)
    obtain ⟨ha, hb⟩ := halves_nonneg y.2
    have := halves_add y.2
    simp only [edgeDist, Prod.norm_mk, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (edgeScale_nonneg y) ha),
      abs_of_nonneg (mul_nonneg (edgeScale_nonneg y) hb)]
    exact max_le (mul_le_mul (edgeScale_le y) (by linarith) ha zero_le_two)
      (mul_le_mul (edgeScale_le y) (by linarith) hb zero_le_two)
  · have hg : ContinuousAt (fun y : Circle × ℂ =>
        edgeGauge (edgeHeight y) (halves y.2).1 (halves y.2).2) x := by
      refine ((continuous_edgeGauge.comp (hheight.prodMk (hhalves.comp continuous_snd))).congr
        fun y => ?_).continuousAt
      simp [max_eq_right (edgeHeight_mem y).1]
    have hs : ContinuousAt edgeScale x :=
      ((by fun_prop : Continuous fun y : Circle × ℂ => 3 * ‖y.2‖).continuousAt).div
        (((by fun_prop : Continuous fun y : Circle × ℂ => 1 + 2 * ‖y.2‖).continuousAt).mul hg)
        (mul_pos (by positivity) (edgeGauge_halves_pos h)).ne'
    exact (hs.mul (hhalves.comp continuous_snd).fst.continuousAt).prodMk
      (hs.mul (hhalves.comp continuous_snd).snd.continuousAt)

/-- The point of the cube under a point of the tube about the edge `i`. -/
def edgeCoord (i : Fin 3) (x : Circle × ℂ) (k : Fin 3) : ℝ :=
  if k = i then 1 - (edgeDist x).1 else if k = i + 1 then edgeHeight x else (edgeDist x).2

theorem edgeCoord_apply (i : Fin 3) (x : Circle × ℂ) :
    edgeCoord i x i = 1 - (edgeDist x).1 ∧ edgeCoord i x (i + 1) = edgeHeight x ∧
      edgeCoord i x (i + 2) = (edgeDist x).2 := by
  fin_cases i <;> simp [edgeCoord]

theorem edgeCoord_mem_cube (i : Fin 3) (x : Circle × ℂ) : edgeCoord i x ∈ cube := by
  refine BorromeanOctant.mem_cube_iff.2 fun k => ?_
  unfold edgeCoord
  split_ifs <;> constructor <;>
    linarith [edgeDist_nonneg x, edgeDist_lt_half x, edgeHeight_mem x]

theorem continuous_edgeCoord (i : Fin 3) : Continuous (edgeCoord i) := by
  have hheight : Continuous edgeHeight := by unfold edgeHeight; fun_prop
  have := continuous_edgeDist
  refine continuous_pi fun k => ?_
  unfold edgeCoord
  split_ifs
  · exact continuous_const.sub this.fst
  · exact hheight
  · exact this.snd

/-- The point lies in the closed octant of the signs `σ`. -/
def InOctant (i : Fin 3) (σ : Fin 3 → ℤˣ) (x : Circle × ℂ) : Prop :=
  0 ≤ (σ i : ℤ) * x.2.im ∧ 0 ≤ (σ (i + 1) : ℤ) * (x.1 : ℂ).re ∧
    0 ≤ (σ (i + 2) : ℤ) * (x.1 : ℂ).im

/-- A sign of a real number. -/
def signOf (t : ℝ) : ℤˣ := if 0 ≤ t then 1 else -1

theorem signOf_mul_nonneg (t : ℝ) : 0 ≤ (signOf t : ℤ) * t := by
  unfold signOf
  split_ifs with h
  · simpa using h
  · simpa using (not_le.1 h).le

/-- The signs of a point of the tube about the edge `i`. -/
def edgeSigns (i : Fin 3) (x : Circle × ℂ) (k : Fin 3) : ℤˣ :=
  if k = i then signOf x.2.im else if k = i + 1 then signOf (x.1 : ℂ).re else signOf (x.1 : ℂ).im

theorem inOctant_edgeSigns (i : Fin 3) (x : Circle × ℂ) : InOctant i (edgeSigns i x) x := by
  fin_cases i <;> simp [InOctant, edgeSigns, signOf_mul_nonneg]

theorem eq_zero_of_signs {a b : ℤˣ} {t : ℝ} (hab : a ≠ b) (ha : 0 ≤ (a : ℤ) * t)
    (hb : 0 ≤ (b : ℤ) * t) : t = 0 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp at hab ha hb <;> linarith

theorem eq_of_signs {a : ℤˣ} {s t : ℝ} (hs : 0 ≤ (a : ℤ) * s) (ht : 0 ≤ (a : ℤ) * t)
    (h : s ^ 2 = t ^ 2) : s = t := by
  rcases Int.units_eq_one_or a with rfl | rfl <;> simp at hs ht <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with e | e <;> linarith

/-- The tube about the `i`-th component. -/
def coreTube (i : Fin 3) (x : Circle × ℂ) : SphereThree :=
  ⟨octantPoint (edgeSigns i x) (edgeCoord i x),
    mem_sphere_zero_iff_norm.2 (norm_octantPoint _ (edgeCoord_mem_cube i x))⟩

theorem coreTube_eq {i : Fin 3} {σ : Fin 3 → ℤˣ} {x : Circle × ℂ} (h : InOctant i σ x) :
    (coreTube i x : EuclideanSpace ℝ (Fin 4)) = octantPoint σ (edgeCoord i x) := by
  refine (octantPoint_eq_iff (edgeCoord_mem_cube i x) (edgeCoord_mem_cube i x)).2
    ⟨rfl, fun k hk => ?_⟩
  obtain ⟨ei, ei1, ei2⟩ := edgeCoord_apply i x
  have h' := inOctant_edgeSigns i x
  have h01 : (x.1 : ℂ).re ^ 2 + (x.1 : ℂ).im ^ 2 = 1 := by
    have := Circle.normSq_coe x.1
    rw [Complex.normSq_apply] at this
    linear_combination this
  obtain rfl | rfl | rfl : k = i ∨ k = i + 1 ∨ k = i + 2 := fin_three_cases i k
  · have h4 := four_mul_halves x.2
    rw [eq_zero_of_signs hk h'.1 h.1] at h4
    rcases mul_eq_zero.1 (by linarith : (halves x.2).1 * (halves x.2).2 = 0) with e | e
    · exact Or.inr (by simp [ei, edgeDist, e])
    · exact Or.inl (by simp [ei2, edgeDist, e])
  · rw [eq_zero_of_signs hk h'.2.1 h.2.1] at h01
    exact Or.inr (by rw [ei1, edgeHeight]; linarith)
  · refine Or.inl ?_
    rw [add_two_add_two, ei1, edgeHeight, eq_zero_of_signs hk h'.2.2 h.2.2]
    ring

theorem continuous_coreTube (i : Fin 3) : Continuous (coreTube i) := by
  refine Continuous.subtype_mk ((locallyFinite_of_finite fun σ => {x | InOctant i σ x}).continuous
    ?_ (fun σ => ?_) fun σ => ?_) _
  · exact eq_univ_of_forall fun x => mem_iUnion.2 ⟨_, inOctant_edgeSigns i x⟩
  · simp only [InOctant, ofPred_and]
    exact ((isClosed_le continuous_const (by fun_prop)).inter
      ((isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_le continuous_const (by fun_prop))))
  · refine ContinuousOn.congr ?_ fun x hx => coreTube_eq hx
    exact ((continuous_signFlipVec σ).comp (BorromeanOctant.continuousOn_point.comp_continuous
      (continuous_edgeCoord i) (edgeCoord_mem_cube i))).continuousOn

theorem injective_coreTube (i : Fin 3) : Function.Injective (coreTube i) := by
  intro x y h
  obtain ⟨hc, hw⟩ := (octantPoint_eq_iff (edgeCoord_mem_cube i x) (edgeCoord_mem_cube i y)).1
    (congrArg Subtype.val h)
  have hsx := inOctant_edgeSigns i x
  have hsy := inOctant_edgeSigns i y
  obtain ⟨ei, ei1, ei2⟩ := edgeCoord_apply i x
  obtain ⟨fi, fi1, fi2⟩ := edgeCoord_apply i y
  have hp : (edgeDist x).1 = (edgeDist y).1 := by
    have := congrFun hc i; rw [ei, fi] at this; linarith
  have hq : (edgeDist x).2 = (edgeDist y).2 := by rw [← ei2, ← fi2, hc]
  have hu : edgeHeight x = edgeHeight y := by rw [← ei1, ← fi1, hc]
  obtain ⟨hx0, hx0'⟩ := edgeDist_lt_half x
  have hr : ‖x.2‖ = ‖y.2‖ := by
    have := edgeGauge_edgeDist x
    rw [hp, hq, hu, edgeGauge_edgeDist y, div_eq_div_iff (by positivity) (by positivity)] at this
    linarith
  have hhalf : (halves x.2).1 = (halves y.2).1 ∧ (halves x.2).2 = (halves y.2).2 := by
    rcases eq_or_ne x.2 0 with hx | hx
    · have hy : y.2 = 0 := norm_eq_zero.1 (by rw [← hr, hx, norm_zero])
      simp [hx, hy]
    · have hsum : edgeScale x * ‖x.2‖ = edgeScale y * ‖x.2‖ := by
        nth_rewrite 2 [hr]
        rw [← halves_add, ← halves_add, mul_add, mul_add]
        exact congrArg₂ (· + ·) hp hq
      have hs := mul_right_cancel₀ (norm_ne_zero_iff.2 hx) hsum
      have hs0 : edgeScale y ≠ 0 := by
        rw [← hs, edgeScale]
        have := edgeGauge_halves_pos hx
        positivity
      simp only [edgeDist, hs] at hp hq
      exact ⟨mul_left_cancel₀ hs0 hp, mul_left_cancel₀ hs0 hq⟩
  have hre : x.2.re = y.2.re := by
    have h1 := hhalf.1
    simp only [halves] at h1
    linarith
  have him : x.2.im = y.2.im := by
    have hsq : x.2.im ^ 2 = y.2.im ^ 2 := by
      rw [← four_mul_halves, ← four_mul_halves, hhalf.1, hhalf.2]
    by_cases hσ : edgeSigns i x i = edgeSigns i y i
    · exact eq_of_signs hsx.1 (hσ.symm ▸ hsy.1) hsq
    · have h0 : (edgeDist x).1 * (edgeDist x).2 = 0 := by
        rcases hw i hσ with h | h
        · rw [ei2] at h; simp [h]
        · rw [ei] at h; simp [show (edgeDist x).1 = 0 by linarith]
      rcases eq_or_ne x.2 0 with hx | hx
      · rw [hx, norm_eq_zero.1 (by rw [← hr, hx, norm_zero] : ‖y.2‖ = 0)]
      · have hs0 : edgeScale x ≠ 0 := by
          rw [edgeScale]
          have := edgeGauge_halves_pos hx
          positivity
        have h4 := four_mul_halves x.2
        simp only [edgeDist, mul_eq_zero, hs0, false_or] at h0
        have hx0 : x.2.im ^ 2 = 0 := by
          rcases h0 with e | e <;> simp [e] at h4 <;> simp [h4.symm]
        rw [sq_eq_zero_iff.1 hx0, sq_eq_zero_iff.1 (hsq.symm.trans hx0)]
  have hre' : (x.1 : ℂ).re ^ 2 = (y.1 : ℂ).re ^ 2 := by
    have := Circle.normSq_coe x.1
    have := Circle.normSq_coe y.1
    simp only [Complex.normSq_apply, edgeHeight] at *
    nlinarith
  refine Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) (Complex.ext hre him)
  · by_cases hσ : edgeSigns i x (i + 1) = edgeSigns i y (i + 1)
    · exact eq_of_signs hsx.2.1 (hσ.symm ▸ hsy.2.1) hre'
    · have h1 : edgeHeight x = 1 := by
        rcases hw _ hσ with h | h
        · rw [add_one_add_two, ei] at h; linarith
        · rw [← ei1, h]
      have := Circle.normSq_coe x.1
      simp only [Complex.normSq_apply, edgeHeight] at *
      have hx : (x.1 : ℂ).re ^ 2 = 0 := by nlinarith
      rw [sq_eq_zero_iff.1 hx, sq_eq_zero_iff.1 (hre'.symm.trans hx)]
  · by_cases hσ : edgeSigns i x (i + 2) = edgeSigns i y (i + 2)
    · exact eq_of_signs hsx.2.2 (hσ.symm ▸ hsy.2.2) hu
    · have h1 : edgeHeight x = 0 := by
        rcases hw _ hσ with h | h
        · rw [add_two_add_two, ei1] at h; exact h
        · rw [ei2] at h; linarith
      rw [sq_eq_zero_iff.1 h1, sq_eq_zero_iff.1 (hu.symm.trans h1)]

/-- The points of the cube near the edge `i`, in every octant, are the points of the tube. -/
theorem image_coreTube_ball {R : ℝ} (hR : 0 < R) (i : Fin 3) :
    coreTube i '' (univ ×ˢ ball 0 R) = {y : SphereThree | ∃ σ, ∃ c ∈ cube,
      edgeGauge (c (i + 1)) (1 - c i) (c (i + 2)) < 3 * R / (1 + 2 * R) ∧
        octantPoint σ c =
      (y : EuclideanSpace ℝ (Fin 4))} := by
  ext y
  constructor
  · rintro ⟨x, ⟨-, hx⟩, rfl⟩
    refine ⟨_, _, edgeCoord_mem_cube i x, ?_, rfl⟩
    obtain ⟨ei, ei1, ei2⟩ := edgeCoord_apply i x
    rw [ei, ei1, ei2, sub_sub_cancel, edgeGauge_edgeDist,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [mem_ball_zero_iff.1 hx]
  · rintro ⟨σ, c, hc, hlt, hy⟩
    have hb := BorromeanOctant.mem_cube_iff.1 hc
    set u := c (i + 1) with hu
    set p := 1 - c i with hp
    set q := c (i + 2) with hq
    have hp0 : 0 ≤ p := by linarith [(hb i).2]
    have hq0 : 0 ≤ q := (hb _).1
    have hu0 := hb (i + 1)
    set t := edgeGauge u p q with ht
    have ht32 : t < 3 / 2 := hlt.trans (by rw [div_lt_iff₀ (by positivity)]; linarith)
    have htpq := three_halves_mul_le_edgeGauge hu0.1 hu0.2 hp0 hq0
    rw [← hu, ← ht] at htpq
    set r := t / (3 - 2 * t) with hr
    set a := r * (p / (p + q)) with ha
    set b := r * (q / (p + q)) with hb'
    have hr0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
    have hz : ((σ (i + 1) : ℤ) * Real.sqrt (1 - u) : ℝ) ^ 2 +
        ((σ (i + 2) : ℤ) * Real.sqrt u : ℝ) ^ 2 = 1 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hu0.1]
      rcases Int.units_eq_one_or (σ (i + 1)) with e | e <;>
        rcases Int.units_eq_one_or (σ (i + 2)) with e' | e' <;> rw [e, e'] <;> norm_num [hu]
    let z : Circle := ⟨⟨(σ (i + 1) : ℤ) * Real.sqrt (1 - u), (σ (i + 2) : ℤ) * Real.sqrt u⟩, by
      refine mem_sphere_zero_iff_norm.2 ?_
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp [hz]⟩
    let w : ℂ := ⟨a - b, (σ i : ℤ) * (2 * Real.sqrt (a * b))⟩
    have ha0 : 0 ≤ a := mul_nonneg hr0 (div_nonneg hp0 (by linarith))
    have hb0 : 0 ≤ b := mul_nonneg hr0 (div_nonneg hq0 (by linarith))
    have hnorm : ‖w‖ = a + b := by
      rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      show (a - b) ^ 2 + ((σ i : ℤ) * (2 * Real.sqrt (a * b)) : ℝ) ^ 2 = _
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg ha0 hb0)]
      rcases Int.units_eq_one_or (σ i) with e | e <;> rw [e] <;> push_cast <;> ring
    have hhalves : halves w = (a, b) := by
      simp only [halves, hnorm]
      exact Prod.ext (by simp [w]) (by simp [w])
    have hh : edgeHeight (z, w) = u := by
      show ((σ (i + 2) : ℤ) * Real.sqrt u : ℝ) ^ 2 = u
      rw [mul_pow, Real.sq_sqrt hu0.1]
      rcases Int.units_eq_one_or (σ (i + 2)) with e | e <;> rw [e] <;> norm_num [hu]
    have hdist : edgeDist (z, w) = (p, q) ∧ ‖w‖ < R := by
      by_cases h0 : p + q = 0
      · have hp00 : p = 0 := by linarith
        have hq00 : q = 0 := by linarith
        have : a + b = 0 := by simp [ha, hb', hp00, hq00]
        simp only [edgeDist, edgeScale, hhalves, hnorm, this]
        simp [hR, hp00, hq00]
      · have hpq : 0 < p + q := lt_of_le_of_ne (by linarith) (Ne.symm h0)
        have htpos : 0 < t := by linarith
        have hrpos : 0 < r := div_pos htpos (by linarith)
        have hab : a + b = r := by rw [ha, hb']; field_simp
        have hg : edgeGauge u a b = r / (p + q) * t := by
          rw [ht, ← edgeGauge_mul (by positivity), ha, hb']
          congr 1 <;> ring
        have h3 : (1 + 2 * r) * t = 3 * r := by
          rw [hr]; field_simp [show (3 : ℝ) - 2 * t ≠ 0 by linarith]; ring
        refine ⟨?_, ?_⟩
        · simp only [edgeDist, edgeScale, hh, hhalves, hnorm, hab, hg]
          have : (1 + 2 * r) * (r / (p + q) * t) = 3 * r * r / (p + q) := by
            rw [← h3]; field_simp
          rw [this, ha, hb']
          refine Prod.ext ?_ ?_ <;> field_simp
        · rw [hnorm, hab, hr, div_lt_iff₀ (by linarith)]
          rw [lt_div_iff₀ (by positivity)] at hlt
          nlinarith
    have hcoord : edgeCoord i (z, w) = c := by
      obtain ⟨ei, ei1, ei2⟩ := edgeCoord_apply i (z, w)
      rw [hdist.1] at ei ei2
      rw [hh] at ei1
      funext k
      obtain rfl | rfl | rfl : k = i ∨ k = i + 1 ∨ k = i + 2 := fin_three_cases i k
      · rw [ei, hp]; ring
      · exact ei1
      · exact ei2
    refine ⟨(z, w), ⟨mem_univ _, mem_ball_zero_iff.2 hdist.2⟩, Subtype.ext ?_⟩
    rw [coreTube_eq (σ := σ) ?_, hcoord, hy]
    refine ⟨?_, ?_, ?_⟩
    · show 0 ≤ ((σ i : ℤ) : ℝ) * ((σ i : ℤ) * (2 * Real.sqrt (a * b)))
      rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    · show 0 ≤ ((σ (i + 1) : ℤ) : ℝ) * ((σ (i + 1) : ℤ) * Real.sqrt (1 - u))
      rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    · show 0 ≤ ((σ (i + 2) : ℤ) : ℝ) * ((σ (i + 2) : ℤ) * Real.sqrt u)
      rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp

/-- Points of the sphere over the points of a closed part of the cube form a closed set. -/
theorem isClosed_setOf_octantPoint {s : Set (Fin 3 → ℝ)} (hs : IsClosed s) :
    IsClosed {y : SphereThree | ∃ σ, ∃ c ∈ cube ∩ s, octantPoint σ c =
      (y : EuclideanSpace ℝ (Fin 4))} := by
  rw [show {y : SphereThree | ∃ σ, ∃ c ∈ cube ∩ s, octantPoint σ c =
      (y : EuclideanSpace ℝ (Fin 4))} =
    Subtype.val ⁻¹' ⋃ σ, octantPoint σ '' (cube ∩ s) by ext y; simp]
  exact (isClosed_iUnion_of_finite fun σ =>
    ((isCompact_Icc.inter_right hs).image_of_continuousOn
      ((continuous_signFlipVec σ).comp_continuousOn
      (BorromeanOctant.continuousOn_point.mono inter_subset_left))).isClosed).preimage
      continuous_subtype_val

/-- Every point of the sphere lies over a point of the cube. -/
theorem exists_octantPoint_eq (y : SphereThree) :
    ∃ σ, ∃ c ∈ cube, octantPoint σ c = (y : EuclideanSpace ℝ (Fin 4)) := by
  let σ : Fin 3 → ℤˣ := fun i => signOf ((y : EuclideanSpace ℝ (Fin 4)) i.castSucc)
  obtain ⟨c, hc, hp⟩ := BorromeanOctant.exists_point_eq
    (y := signFlipVec σ y) (by rw [norm_signFlipVec]; exact mem_sphere_zero_iff_norm.1 y.2)
    fun i => by rw [signFlipVec_apply_castSucc]; exact signOf_mul_nonneg _
  exact ⟨σ, c, hc, by rw [octantPoint, hp, signFlipVec_signFlipVec]⟩

theorem isOpenEmbedding_coreTube (i : Fin 3) : IsOpenEmbedding (coreTube i) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_coreTube i)
    (injective_coreTube i) fun U hU => ?_
  have hball : ∀ R : ℝ, 0 < R → IsOpen (coreTube i '' (univ ×ˢ ball 0 R)) := fun R hR => by
    rw [image_coreTube_ball hR, ← isClosed_compl_iff]
    convert isClosed_setOf_octantPoint (s := {c | 3 * R / (1 + 2 * R) ≤
      edgeGauge (max 0 (c (i + 1))) (1 - c i) (c (i + 2))})
      (isClosed_le continuous_const (continuous_edgeGauge.comp (by fun_prop :
        Continuous fun c : Fin 3 → ℝ => (c (i + 1), 1 - c i, c (i + 2))))) using 1
    ext y
    simp only [mem_compl_iff, mem_ofPred_eq, mem_inter_iff]
    constructor
    · intro h
      obtain ⟨σ, c, hc, hy⟩ := exists_octantPoint_eq y
      refine ⟨σ, c, ⟨hc, not_lt.1 fun hlt => h ⟨σ, c, hc, ?_, hy⟩⟩, hy⟩
      rwa [max_eq_right (BorromeanOctant.mem_cube_iff.1 hc _).1] at hlt
    · rintro ⟨σ, c, ⟨hc, hle⟩, hy⟩ ⟨τ, d, hd, hlt, hy'⟩
      obtain rfl := ((octantPoint_eq_iff hc hd).1 (hy.trans hy'.symm)).1
      rw [max_eq_right (BorromeanOctant.mem_cube_iff.1 hc _).1] at hle
      exact hlt.not_ge hle
  rw [show coreTube i '' U = ⋃ m : ℕ, coreTube i '' (univ ×ˢ ball 0 (m + 1 : ℝ)) \
      coreTube i '' (univ ×ˢ closedBall 0 (m + 1 : ℝ) \ U) by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨m, hm⟩ := exists_nat_gt ‖x.2‖
      exact mem_iUnion.2 ⟨m, ⟨x, ⟨mem_univ _, mem_ball_zero_iff.2 (by linarith)⟩, rfl⟩,
        fun ⟨x', hx', e⟩ => hx'.2 (injective_coreTube i e ▸ hx)⟩
    · intro hy
      obtain ⟨m, ⟨x, hx, rfl⟩, h⟩ := mem_iUnion.1 hy
      exact ⟨x, by_contra fun hxU => h ⟨x, ⟨prod_mono_right ball_subset_closedBall hx, hxU⟩, rfl⟩,
        rfl⟩]
  exact isOpen_iUnion fun m => (hball _ (by positivity)).sdiff
    (((isCompact_univ.prod (isCompact_closedBall _ _)).diff hU).image
      (continuous_coreTube i)).isClosed

theorem disjoint_range_coreTube {i j : Fin 3} (h : i ≠ j) :
    Disjoint (range (coreTube i)) (range (coreTube j)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
  obtain ⟨hc, -⟩ := (octantPoint_eq_iff (edgeCoord_mem_cube j y) (edgeCoord_mem_cube i x)).1
    (congrArg Subtype.val hy)
  obtain ⟨ei, -, ei2⟩ := edgeCoord_apply i x
  obtain ⟨fj, -, fj2⟩ := edgeCoord_apply j y
  have hx := edgeDist_lt_half x
  have hy := edgeDist_lt_half y
  obtain rfl | rfl : j = i + 1 ∨ j = i + 2 := (fin_three_cases i j).resolve_left (Ne.symm h)
  · rw [hc, add_one_add_two, ei] at fj2; linarith
  · rw [hc, ei2] at fj; linarith

/-- The core is the exterior of the three unit tubes. -/
theorem borromeanCore_eq :
    borromeanCore = (⋃ i, coreTube i '' (univ ×ˢ ball 0 1))ᶜ := by
  ext y
  simp only [mem_compl_iff, mem_iUnion, image_coreTube_ball one_pos, not_exists, mem_ofPred_eq]
  norm_num
  constructor
  · rintro ⟨σ, c, ⟨hc, hg⟩, hy⟩ i τ d hd hlt hy'
    obtain rfl := ((octantPoint_eq_iff hc hd).1 (hy.trans hy'.symm)).1
    exact (hg i).not_gt hlt
  · intro h
    obtain ⟨σ, c, hc, hy⟩ := exists_octantPoint_eq y
    exact ⟨σ, c, ⟨hc, fun i => not_lt.1 fun hlt => h i σ c hc hlt hy⟩, hy⟩

theorem coreTube_exp (i : Fin 3) (θ : ℝ) :
    (coreTube i (Circle.exp θ, 0) : EuclideanSpace ℝ (Fin 4)) = borromeanCurve i θ := by
  set σ := edgeSigns i (Circle.exp θ, 0) with hσ
  obtain ⟨θ', hh, hcos, hsin⟩ := exists_angle_of_signs (σ (i + 1)) (σ (i + 2)) θ
  obtain ⟨h0, h1, h2⟩ := inOctant_edgeSigns i (Circle.exp θ, 0)
  have hre : ((Circle.exp θ : Circle) : ℂ).re = Real.cos θ := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : ((Circle.exp θ : Circle) : ℂ).im = Real.sin θ := by
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rw [← hσ, hre] at h1
  rw [← hσ, him] at h2
  have hu : edgeCoord i (Circle.exp θ, 0) = BorromeanOctant.skewPoint i (Real.sin θ' ^ 2) := by
    have hsq : Real.sin θ' ^ 2 = Real.sin θ ^ 2 := by
      rw [hsin, mul_pow]
      rcases Int.units_eq_one_or (σ (i + 2)) with e | e <;> simp [e]
    funext k
    simp [edgeCoord, BorromeanOctant.skewPoint, edgeDist, halves, edgeHeight, hsq]
  show octantPoint σ (edgeCoord i (Circle.exp θ, 0)) = _
  rw [octantPoint, hu, BorromeanOctant.point_skewPoint i (hcos ▸ h1) (hsin ▸ h2)]
  have hr := borromeanRadius_eq_of_height_eq hh
  have hsign : ∀ (e : ℤˣ) (t : ℝ), ((e : ℤ) : ℝ) * (borromeanRadius θ * ((e : ℤ) * t)) =
      borromeanRadius θ * t := fun e t => by
    rcases Int.units_eq_one_or e with rfl | rfl <;> simp
  refine euclideanSpace_four_ext (fun k => ?_) ?_
  · rw [signFlipVec_apply_castSucc]
    fin_cases i <;> fin_cases k <;> simp [borromeanCurve, hr] <;>
      simp only [hcos, hsin] <;> exact hsign _ _
  · show borromeanCurve i θ' 3 = borromeanCurve i θ 3
    fin_cases i <;> simpa [borromeanCurve] using hh

/-- The cores of the tubes are the components of the Borromean rings. -/
theorem range_coreTube_core (i : Fin 3) :
    (range fun z => coreTube i (z, 0)) = range (borromeanRings i) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact ⟨θ, Subtype.ext (coreTube_exp i θ).symm⟩
  · rintro _ ⟨θ, rfl⟩
    exact ⟨Circle.exp θ, Subtype.ext (coreTube_exp i θ)⟩

end Knot.BorromeanIdeal

end
