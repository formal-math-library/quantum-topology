/-
The rows of a plane curve with a new zigzag.
-/
import Canon.Lemmas.ComparisonTheorems.AnnularIsotopy.ZigzagMotion

/-!
# The rows of a curve with a new zigzag

When a zigzag is put into a string of a plane curve, the rows outside of a small rectangle stay the
same.  At the heights of the two new turning points one of them has one point more on its left.
-/

open Set Filter PlanarAlgebra IsotopyExtension
open scoped ContDiff Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- The sign of a turning point: `-1` for a maximum and `1` for a minimum. -/
noncomputable def turnSign (b : Bool) : ℝ := if b then -1 else 1

namespace IsZigzag

variable {ζ : ℝ → ℝ} (h : IsZigzag ζ)
include h

/-- The slope is the same at opposite points. -/
theorem deriv_neg (t : ℝ) : deriv ζ (-t) = deriv ζ t := by
  have h1 : (fun t => ζ (-t)) = fun t => -ζ t := funext h.odd
  have h2 := congrArg (fun f => deriv f t) h1
  simp only [deriv_comp_neg, deriv.fun_neg, neg_inj] at h2
  exact h2

/-- The critical points are a maximum and a minimum. -/
theorem deriv_turnSign (b : Bool) : deriv ζ (turnSign b / 4) = 0 ∧
    if b then deriv (deriv ζ) (turnSign b / 4) < 0 else 0 < deriv (deriv ζ) (turnSign b / 4) := by
  cases b
  · exact ⟨h.deriv_min, h.deriv_deriv_pos⟩
  · have h1 : (turnSign true / 4 : ℝ) = -(1 / 4) := by norm_num [turnSign]
    have h2 : (fun t => deriv ζ (-t)) = deriv ζ := funext h.deriv_neg
    have h3 := congrArg (fun f => deriv f (1 / 4)) h2
    simp only [deriv_comp_neg] at h3
    rw [h1, h.deriv_neg]
    refine ⟨h.deriv_min, ?_⟩
    simp only [if_true]
    linarith [h.deriv_deriv_pos]

/-- The critical values are taken twice. -/
theorem eq_turnSign_iff (b : Bool) (t : ℝ) :
    ζ t = -(turnSign b / 6) ↔ t = turnSign b / 4 ∨ t = -(turnSign b / 2) := by
  cases b
  · exact h.eq_min_iff t
  · have h1 := h.eq_min_iff (-t)
    rw [h.odd, neg_inj] at h1
    have h2 : (turnSign true : ℝ) = -1 := rfl
    rw [h2, show -((-1 : ℝ) / 6) = 1 / 6 by norm_num, h1]
    constructor <;> rintro (h3 | h3)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

end IsZigzag

namespace ZigzagPlace

variable {T : Set ℂ} (Z : ZigzagPlace T)

/-- Off the rectangle the curve does not change. -/
theorem mem_image_iff {z : ℂ} (hz : z ∉ Z.box) : z ∈ Z.map '' T ↔ z ∈ T := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases Z.cases hp with ⟨hb, hg⟩ | ⟨-, h⟩
    · rw [Z.map_of_eq hg] at hz
      exact absurd (Z.mk_mem_box ((Z.mem_box hg).1 hb)) hz
    · rwa [h]
  · intro h
    exact ⟨z, h, ((Z.cases h).resolve_left fun h' => hz h'.1).2⟩

/-- The new place of the string is on the changed curve. -/
theorem mk_mem_image {y : ℝ} (hy : |Z.time y| < 3) :
    (⟨Z.abscissa y, Z.height y⟩ : ℂ) ∈ Z.map '' T := by
  have h1 := Z.abs_time_lt_iff.1 hy
  exact ⟨⟨Z.g y, y⟩, (Z.mem_iff ⟨Z.g y, y⟩ h1 (Z.abs_sub_lt y h1)).2 rfl, Z.map_of_eq rfl⟩

/-- The rows above and below the rectangle do not change. -/
theorem row_image {y : ℝ} (hy : 3 ≤ |Z.time y|) : row (Z.map '' T) y = row T y := by
  ext x
  exact Z.mem_image_iff fun h => hy.not_gt (Z.abs_time_lt_iff.2 h.1)

/-- The points of the changed curve on the left of a point in the rectangle. -/
theorem row_image_inter {y x : ℝ} (hy : |Z.time y| < 1) (hx : |x - Z.c.re| < Z.r) :
    row (Z.map '' T) y ∩ Iio x = row T y ∩ Iio (Z.g y) ∪
      {x' | (∃ t, Z.ζ t = Z.time y ∧ x' = Z.c.re + Z.δ * t) ∧ x' < x} := by
  have hy3 : |Z.time y| < 3 := hy.trans (by norm_num)
  have hg := abs_lt.1 (Z.abs_sub_lt y (Z.abs_time_lt_iff.1 hy3))
  -- points off the rectangle
  have hoff : ∀ x', (⟨x', y⟩ : ℂ) ∉ Z.box ↔ Z.r ≤ |x' - Z.c.re| := fun x' => by
    rw [← not_lt]
    exact not_congr ⟨And.right, fun h => ⟨Z.abs_time_lt_iff.1 hy3, h⟩⟩
  have hleft : ∀ {x'}, (⟨x', y⟩ : ℂ) ∉ Z.box → x' < Z.c.re + Z.r → x' ≤ Z.c.re - Z.r :=
    fun h1 h2 => by
      rcases le_abs'.1 ((hoff _).1 h1) with h3 | h3 <;> linarith
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  ext x'
  constructor
  · rintro ⟨hx', hlt⟩
    have hlt' : x' < x := hlt
    by_cases hb : (⟨x', y⟩ : ℂ) ∈ Z.box
    · obtain ⟨p, hp, hpx⟩ := hx'
      rcases Z.cases hp with ⟨-, hg⟩ | ⟨hpb, hpp⟩
      · rw [Z.map_of_eq hg] at hpx
        have hre : Z.abscissa p.im = x' := congrArg Complex.re hpx
        have him : Z.height p.im = y := congrArg Complex.im hpx
        have h1 : |Z.time p.im| < 1 := by
          by_contra! h1
          rw [Z.height_eq h1] at him
          exact hy.not_ge (him ▸ h1)
        refine Or.inr ⟨⟨Z.time p.im, ?_, ?_⟩, hlt'⟩
        · rw [← him, height, Z.time_im_add]
        · rw [← Z.abscissa_eq h1.le, hre]
      · rw [hpp] at hpx
        exact absurd hb (hpx ▸ hpb)
    · refine Or.inl ⟨(Z.mem_image_iff hb).1 hx', ?_⟩
      show x' < Z.g y
      linarith [hleft hb (by linarith)]
  · rintro (⟨hx', hlt⟩ | ⟨⟨t, ht, rfl⟩, hlt⟩)
    · have hlt' : x' < Z.g y := hlt
      have hb : (⟨x', y⟩ : ℂ) ∉ Z.box := fun hb => hlt'.ne ((Z.mem_iff _ hb.1 hb.2).1 hx')
      refine ⟨(Z.mem_image_iff hb).2 hx', ?_⟩
      show x' < x
      linarith [hleft hb (by linarith)]
    · refine ⟨?_, hlt⟩
      have h1 : |t| < 1 := by
        by_contra! h1
        rw [Z.isZigzag.eq_self t h1] at ht
        exact hy.not_ge (ht ▸ h1)
      have h2 := Z.time_im_add t
      have h3 := Z.mk_mem_image (y := Z.c.im + Z.h * t) (by rw [h2]; linarith)
      rwa [height, h2, ht, Z.im_add_mul_time, Z.abscissa_eq (by rw [h2]; exact h1.le), h2] at h3

/-- The new turning points: a maximum (`b = true`) and a minimum. -/
noncomputable def turnPoint (b : Bool) : ℂ :=
  ⟨Z.c.re + Z.δ * (turnSign b / 4), Z.c.im + Z.h * -(turnSign b / 6)⟩

/-- The new turning points are the new places of the points of the string where its height has a
critical point. -/
theorem turnPoint_eq (b : Bool) :
    Z.turnPoint b = ⟨Z.abscissa (Z.c.im + Z.h * (turnSign b / 4)),
      Z.height (Z.c.im + Z.h * (turnSign b / 4))⟩ := by
  have hs : |turnSign b / 4| ≤ 1 := by cases b <;> norm_num [turnSign, abs_div]
  have ht := Z.time_im_add (turnSign b / 4)
  rw [Z.abscissa_eq (by rwa [ht]), height, ht, (Z.isZigzag.eq_turnSign_iff b _).2 (Or.inl rfl),
    turnPoint]

/-- One of the two new turning points has one point more on its left. -/
theorem rank_turnPoint (b : Bool) {i : ℕ} (hfin : (row T (Z.turnPoint b).im).Finite)
    (hi : (row T (Z.turnPoint b).im ∩ Iio (Z.g (Z.turnPoint b).im)).ncard = i) :
    rank (Z.map '' T) (Z.turnPoint b) = i + if 0 < Z.δ * turnSign b then 1 else 0 := by
  have hs : |turnSign b| = 1 := by cases b <;> norm_num [turnSign]
  have ht : Z.time (Z.turnPoint b).im = -(turnSign b / 6) := Z.time_im_add _
  have hlt : |Z.time (Z.turnPoint b).im| < 1 := by
    rw [ht, abs_neg, abs_div, hs]
    norm_num
  have hx : |(Z.turnPoint b).re - Z.c.re| < Z.r := by
    rw [turnPoint, add_sub_cancel_left, abs_mul, abs_div, hs]
    norm_num
    linarith [Z.δ_lt, abs_nonneg Z.δ]
  have hset : {x' | (∃ t, Z.ζ t = Z.time (Z.turnPoint b).im ∧ x' = Z.c.re + Z.δ * t) ∧
      x' < (Z.turnPoint b).re} =
      if 0 < Z.δ * turnSign b then {Z.c.re + Z.δ * -(turnSign b / 2)} else ∅ := by
    rw [ht]
    ext x'
    split_ifs with h
    · constructor
      · rintro ⟨⟨t, h1, rfl⟩, h2⟩
        rcases (Z.isZigzag.eq_turnSign_iff b t).1 h1 with rfl | rfl
        · exact absurd h2 (lt_irrefl _)
        · rfl
      · rintro rfl
        refine ⟨⟨_, (Z.isZigzag.eq_turnSign_iff b _).2 (Or.inr rfl), rfl⟩, ?_⟩
        simp only [turnPoint]
        linarith
    · refine iff_of_false ?_ (notMem_empty x')
      rintro ⟨⟨t, h1, rfl⟩, h2⟩
      simp only [turnPoint] at h2
      rcases (Z.isZigzag.eq_turnSign_iff b t).1 h1 with rfl | rfl
      · exact lt_irrefl _ h2
      · linarith
  rw [rank, Z.row_image_inter hlt hx, hset]
  split_ifs with h
  · rw [ncard_union_eq ?_ (hfin.inter_of_left _) (finite_singleton _), hi, ncard_singleton]
    refine disjoint_singleton_right.2 fun ⟨h1, h2⟩ => ?_
    have h3 : |Z.c.re + Z.δ * -(turnSign b / 2) - Z.c.re| < Z.r := by
      rw [add_sub_cancel_left, abs_mul, abs_neg, abs_div, hs]
      norm_num
      linarith [Z.δ_lt, abs_nonneg Z.δ]
    exact (mem_Iio.1 h2).ne ((Z.mem_iff ⟨Z.c.re + Z.δ * -(turnSign b / 2), (Z.turnPoint b).im⟩
      (Z.abs_time_lt_iff.1 (hlt.trans (by norm_num))) h3).1 h1)
  · rw [union_empty, hi, add_zero]

end ZigzagPlace

end ComparisonTheorems.AnnularIsotopy
