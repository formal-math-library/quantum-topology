import Canon.Geometry.Manifold.GeometricStructure.SmillieTorus.Region

namespace SmillieAffine

open Set Topology

/-- The cross product in polar form. -/
theorem cross_eq_norm_mul_sin (z e : ℂ) :
    cross z e = ‖z‖ * ‖e‖ * Real.sin (Complex.arg e - Complex.arg z) := by
  have h1 := Complex.norm_mul_cos_arg z
  have h2 := Complex.norm_mul_sin_arg z
  have h3 := Complex.norm_mul_cos_arg e
  have h4 := Complex.norm_mul_sin_arg e
  rw [Real.sin_sub, cross, ← h1, ← h2, ← h3, ← h4]
  ring

/-- A point of the open upper half-plane has its argument strictly between `0` and `π`. -/
theorem arg_mem_Ioo_of_pos_im {e : ℂ} (he : 0 < e.im) :
    0 < Complex.arg e ∧ Complex.arg e < Real.pi := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 he.le) fun h => ?_,
    Complex.arg_lt_pi_iff.2 (Or.inr he.ne')⟩
  exact he.ne' (Complex.arg_eq_zero_iff.1 h.symm).2

/-- For `z ≠ 0` and `e` in the open upper half-plane, the turn from `1` to `z`, taken in
`[0, 2π)`, is at most the turn to `e` exactly when `z` lies weakly above the real axis and weakly
to the right of the direction `e`. -/
theorem toIcoMod_arg_le_iff {z e : ℂ} (hz : z ≠ 0) (he : 0 < e.im) :
    toIcoMod Real.two_pi_pos 0 (Complex.arg z) ≤ Complex.arg e ↔
      0 ≤ z.im ∧ 0 ≤ cross z e := by
  obtain ⟨hψ0, hψπ⟩ := arg_mem_Ioo_of_pos_im he
  have hφ1 := Complex.neg_pi_lt_arg z
  have hφ2 := Complex.arg_le_pi z
  have hne : e ≠ 0 := fun h => by rw [h, Complex.zero_im] at he; exact lt_irrefl _ he
  have hpos : 0 < ‖z‖ * ‖e‖ := mul_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hne)
  have hpi := Real.pi_pos
  rw [cross_eq_norm_mul_sin]
  constructor
  · intro h
    by_cases hφ : 0 ≤ Complex.arg z
    · rw [(toIcoMod_eq_self Real.two_pi_pos).2 ⟨hφ, by linarith⟩] at h
      exact ⟨Complex.arg_nonneg_iff.1 hφ, mul_nonneg hpos.le
        (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))⟩
    · exfalso
      have e2 : toIcoMod Real.two_pi_pos 0 (Complex.arg z) = Complex.arg z + 2 * Real.pi := by
        rw [toIcoMod_eq_iff]
        refine ⟨⟨by linarith, by linarith⟩, -1, ?_⟩
        rw [neg_one_zsmul]
        ring
      rw [e2] at h
      linarith
  · rintro ⟨h1, h2⟩
    have hφ := Complex.arg_nonneg_iff.2 h1
    rw [(toIcoMod_eq_self Real.two_pi_pos).2 ⟨hφ, by linarith⟩]
    by_contra hlt
    rw [not_le] at hlt
    have hs := Real.sin_neg_of_neg_of_neg_pi_lt (x := Complex.arg e - Complex.arg z)
      (by linarith) (by linarith)
    nlinarith

/-- A real number is its reduction to `[0, 2π)` up to whole turns. -/
theorem eq_toIcoMod_add (x : ℝ) :
    ∃ n : ℤ, x = toIcoMod Real.two_pi_pos 0 x + 2 * Real.pi * n := by
  obtain ⟨-, n, hn⟩ := (toIcoMod_eq_iff Real.two_pi_pos).1
    (rfl : toIcoMod Real.two_pi_pos 0 x = _)
  refine ⟨n, ?_⟩
  rw [zsmul_eq_mul] at hn
  linear_combination hn

/-- The cross product scales by `normSq a` under multiplication by `a`. -/
theorem cross_mul_mul (z e a : ℂ) : cross (z * a) (e * a) = Complex.normSq a * cross z e := by
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- The cross product of `a` with `z a` is `normSq a` times the imaginary part of `z`. -/
theorem cross_mul_right (z a : ℂ) : cross a (z * a) = Complex.normSq a * z.im := by
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- The orientation is invariant under a cyclic shift of the three points. -/
theorem orient_rot (a b c : ℂ) : orient a b c = orient b c a := by
  simp only [orient, cross, Complex.sub_re, Complex.sub_im]
  ring

/-- Swapping the last two points changes the sign of the orientation. -/
theorem orient_swap_right (a b c : ℂ) : orient a c b = -orient a b c := by
  simp only [orient, cross, Complex.sub_re, Complex.sub_im]
  ring

/-- A counterclockwise triangle `p, q, s` has `q ≠ p`, `s ≠ p`, and the turn from `q - p` to
`s - p` lies in the open upper half-plane. -/
theorem orient_pos_facts {p q s : ℂ} (hD : 0 < orient p q s) :
    q - p ≠ 0 ∧ s - p ≠ 0 ∧ 0 < ((s - p) / (q - p)).im := by
  have hq : q - p ≠ 0 := by
    intro h
    have : orient p q s = 0 := by
      simp only [orient, h, cross, Complex.zero_re, Complex.zero_im]
      ring
    linarith
  have hs : s - p ≠ 0 := by
    intro h
    have : orient p q s = 0 := by
      simp only [orient, h, cross, Complex.zero_re, Complex.zero_im]
      ring
    linarith
  refine ⟨hq, hs, ?_⟩
  have hN : 0 < Complex.normSq (q - p) := Complex.normSq_pos.2 hq
  have e : ((s - p) / (q - p)).im = orient p q s / Complex.normSq (q - p) := by
    rw [Complex.div_im]
    simp only [orient, cross]
    ring
  rw [e]
  exact div_pos hD hN

/-- The angle of a counterclockwise triangle `p, q, s` at `p` lies in `(0, π)`, and reducing it
to `(0, 2π]` changes nothing. -/
theorem angle_tri {p q s : ℂ} (hD : 0 < orient p q s) :
    toIocMod Real.two_pi_pos 0 (Complex.arg ((s - p) / (q - p))) =
      Complex.arg ((s - p) / (q - p)) ∧
    0 < Complex.arg ((s - p) / (q - p)) ∧ Complex.arg ((s - p) / (q - p)) < Real.pi := by
  obtain ⟨-, -, he⟩ := orient_pos_facts hD
  obtain ⟨h0, h1⟩ := arg_mem_Ioo_of_pos_im he
  refine ⟨(toIocMod_eq_self Real.two_pi_pos).2 ⟨h0, by linarith [Real.pi_pos]⟩, h0, h1⟩

/-- For a counterclockwise triangle `p, q, s`, a point lies in the sector at `p` from `q` to `s`
exactly when it is `p` or lies weakly left of `p → q` and weakly right of `p → s`. -/
theorem mem_sector_tri {p q s u : ℂ} (hD : 0 < orient p q s) :
    u ∈ sector p (q - p) (Complex.arg ((s - p) / (q - p))) ↔
      u = p ∨ (0 ≤ orient p q u ∧ 0 ≤ orient p u s) := by
  obtain ⟨ha, -, he⟩ := orient_pos_facts hD
  have hN : 0 < Complex.normSq (q - p) := Complex.normSq_pos.2 ha
  have hs : s - p = (s - p) / (q - p) * (q - p) := (div_mul_cancel₀ _ ha).symm
  show u = p ∨ _ ↔ _
  by_cases hu : u = p
  · simp [hu]
  have hz : (u - p) / (q - p) ≠ 0 := div_ne_zero (sub_ne_zero.2 hu) ha
  have hu' : u - p = (u - p) / (q - p) * (q - p) := (div_mul_cancel₀ _ ha).symm
  have e1 : orient p q u = Complex.normSq (q - p) * ((u - p) / (q - p)).im := by
    rw [← cross_mul_right, ← hu']
    rfl
  have e2 : orient p u s =
      Complex.normSq (q - p) * cross ((u - p) / (q - p)) ((s - p) / (q - p)) := by
    rw [← cross_mul_mul, ← hu', ← hs]
    rfl
  rw [toIcoMod_arg_le_iff hz he, e1, e2, mul_nonneg_iff_of_pos_left hN,
    mul_nonneg_iff_of_pos_left hN]

/-- Near the corner `p` of a counterclockwise triangle `p, q, s`, the triangle is the sector at
`p` from the direction of `q` to that of `s`. -/
theorem tri_corner {p q s : ℂ} (hD : 0 < orient p q s) : ∃ r > 0, ∀ u ∈ Metric.ball p r,
    (u ∈ convexHull ℝ {p, q, s} ↔ u ∈ sector p (q - p) (Complex.arg ((s - p) / (q - p)))) := by
  have hO : IsOpen {u | 0 < orient u q s} :=
    isOpen_lt continuous_const (continuous_orient_fst q s)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO p hD
  refine ⟨r, hr, fun u hu => ?_⟩
  have h1 : 0 < orient u q s := hball hu
  rw [convexHull_eq_triSet hD.ne', mem_sector_tri hD]
  constructor
  · rintro ⟨-, h2, h3⟩
    by_cases hup : u = p
    · exact Or.inl hup
    · exact Or.inr ⟨(mul_nonneg_iff_of_pos_left hD).1 h3, (mul_nonneg_iff_of_pos_left hD).1 h2⟩
  · rintro (rfl | ⟨h3, h2⟩)
    · refine ⟨mul_nonneg hD.le h1.le, le_of_eq ?_, le_of_eq ?_⟩ <;>
        simp [orient, cross]
    · exact ⟨mul_nonneg hD.le h1.le, mul_nonneg hD.le h2, mul_nonneg hD.le h3⟩

/-- Two turns `arg (c / a)` and `arg (b / c)` in `(0, π)` add up to the turn from `a` to `b`,
reduced to `(0, 2π]`. -/
theorem toIocMod_arg_div_add {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hα : 0 < Complex.arg (c / a)) (hα' : Complex.arg (c / a) < Real.pi)
    (hβ : 0 < Complex.arg (b / c)) (hβ' : Complex.arg (b / c) < Real.pi) :
    toIocMod Real.two_pi_pos 0 (Complex.arg (b / a)) =
      Complex.arg (c / a) + Complex.arg (b / c) := by
  have e : b / a = b / c * (c / a) := by field_simp
  have h := Complex.arg_mul_coe_angle (div_ne_zero hb hc) (div_ne_zero hc ha)
  rw [← e, ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  rw [toIocMod_eq_iff]
  refine ⟨⟨by linarith, by linarith⟩, k, ?_⟩
  rw [zsmul_eq_mul]
  linear_combination hk

/-- A sector splits along any ray inside it: the sector at `p` from `a` through the angle
`arg (c / a) + β` is the sector from `a` to `c` together with the sector from `c` through `β`. -/
theorem mem_sector_split {p a c u : ℂ} {β : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hα : 0 < Complex.arg (c / a)) (hβ : 0 < β) :
    u ∈ sector p a (Complex.arg (c / a) + β) ↔
      u ∈ sector p a (Complex.arg (c / a)) ∨ u ∈ sector p c β := by
  show (u = p ∨ _) ↔ (u = p ∨ _) ∨ (u = p ∨ _)
  by_cases hu : u = p
  · simp [hu]
  simp only [hu, false_or]
  have hw : u - p ≠ 0 := sub_ne_zero.2 hu
  have e : (u - p) / a = (u - p) / c * (c / a) := by field_simp
  have h := Complex.arg_mul_coe_angle (div_ne_zero hw hc) (div_ne_zero hc ha)
  rw [← e, ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  obtain ⟨n1, hn1⟩ := eq_toIcoMod_add (Complex.arg ((u - p) / a))
  obtain ⟨n2, hn2⟩ := eq_toIcoMod_add (Complex.arg ((u - p) / c))
  have hs := toIcoMod_mem_Ico' Real.two_pi_pos (Complex.arg ((u - p) / a))
  have ht := toIcoMod_mem_Ico' Real.two_pi_pos (Complex.arg ((u - p) / c))
  have hαπ := Complex.arg_le_pi (c / a)
  have hpi := Real.pi_pos
  set s := toIcoMod Real.two_pi_pos 0 (Complex.arg ((u - p) / a))
  set t := toIcoMod Real.two_pi_pos 0 (Complex.arg ((u - p) / c))
  set α := Complex.arg (c / a)
  have hm : s - t - α = 2 * Real.pi * ((k - n1 + n2 : ℤ) : ℝ) := by
    push_cast
    linear_combination hk - hn1 + hn2
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  have hm1 : k - n1 + n2 < 1 := by
    by_contra h
    rw [not_lt] at h
    have : (1 : ℝ) ≤ ((k - n1 + n2 : ℤ) : ℝ) := by exact_mod_cast h
    nlinarith
  have hm2 : -1 ≤ k - n1 + n2 := by
    by_contra h
    rw [not_le] at h
    have : ((k - n1 + n2 : ℤ) : ℝ) ≤ -2 := by exact_mod_cast (by omega : k - n1 + n2 ≤ -2)
    nlinarith
  rcases (by omega : k - n1 + n2 = 0 ∨ k - n1 + n2 = -1) with h0 | h0
  · rw [h0] at hm
    push_cast at hm
    constructor
    · intro h
      right
      linarith
    · rintro (h | h) <;> linarith
  · rw [h0] at hm
    push_cast at hm
    constructor
    · intro _
      left
      linarith
    · intro _
      linarith

/-- Near `c` the set `R` is the closed sector at `c` from the direction of `a` counterclockwise
to the direction of `b`. -/
def IsCornerOf (R : Set ℂ) (c a b : ℂ) : Prop :=
  ∃ r > 0, R ∩ Metric.ball c r =
    sector c (a - c) (toIocMod Real.two_pi_pos 0 (Complex.arg ((b - c) / (a - c)))) ∩
      Metric.ball c r

/-- Three points listed from the second on give the same set. -/
theorem tri_cycle (a b c : ℂ) : ({a, b, c} : Set ℂ) = {b, c, a} := by
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-- At the common corner `p` of two counterclockwise triangles `p, q, m` and `p, m, s`, their
union is near `p` the sector from `q` to `s`. Its angle may pass `π`: the reflex corner. -/
theorem two_tri_corner {p q m s : ℂ} (h1 : 0 < orient p q m) (h2 : 0 < orient p m s) :
    IsCornerOf (convexHull ℝ {p, q, m} ∪ convexHull ℝ {p, m, s}) p q s := by
  obtain ⟨r1, hr1, H1⟩ := tri_corner h1
  obtain ⟨r2, hr2, H2⟩ := tri_corner h2
  obtain ⟨hq, hm, -⟩ := orient_pos_facts h1
  obtain ⟨-, hs, -⟩ := orient_pos_facts h2
  obtain ⟨-, hα0, hα1⟩ := angle_tri h1
  obtain ⟨-, hβ0, hβ1⟩ := angle_tri h2
  refine ⟨min r1 r2, lt_min hr1 hr2, ?_⟩
  rw [toIocMod_arg_div_add hq hs hm hα0 hα1 hβ0 hβ1]
  ext u
  simp only [mem_inter_iff, mem_union]
  constructor
  · rintro ⟨hu, hb⟩
    have hb1 : u ∈ Metric.ball p r1 := Metric.ball_subset_ball (min_le_left _ _) hb
    have hb2 : u ∈ Metric.ball p r2 := Metric.ball_subset_ball (min_le_right _ _) hb
    refine ⟨?_, hb⟩
    rw [mem_sector_split hq hm hα0 hβ0]
    rcases hu with hu | hu
    · exact Or.inl ((H1 u hb1).1 hu)
    · exact Or.inr ((H2 u hb2).1 hu)
  · rintro ⟨hu, hb⟩
    have hb1 : u ∈ Metric.ball p r1 := Metric.ball_subset_ball (min_le_left _ _) hb
    have hb2 : u ∈ Metric.ball p r2 := Metric.ball_subset_ball (min_le_right _ _) hb
    refine ⟨?_, hb⟩
    rcases (mem_sector_split hq hm hα0 hβ0).1 hu with hu | hu
    · exact Or.inl ((H1 u hb1).2 hu)
    · exact Or.inr ((H2 u hb2).2 hu)

/-- At the corner `q` of the counterclockwise triangle `p, q, m`, which the counterclockwise
triangle `p, m, s` on its edge `[p, m]` does not reach, the union is near `q` the sector from
`m` to `p`. -/
theorem one_tri_corner {p q m s : ℂ} (h1 : 0 < orient p q m) (h2 : 0 < orient p m s) :
    IsCornerOf (convexHull ℝ {p, q, m} ∪ convexHull ℝ {p, m, s}) q m p := by
  have h1' : 0 < orient q m p := by rw [← orient_rot]; exact h1
  obtain ⟨r1, hr1, H1⟩ := tri_corner h1'
  obtain ⟨e1, -, -⟩ := angle_tri h1'
  have hO : IsOpen {u | orient p m u < 0} :=
    isOpen_lt (continuous_orient_thd p m) continuous_const
  have hq : orient p m q < 0 := by rw [orient_swap_right]; linarith
  obtain ⟨r2, hr2, hball⟩ := Metric.isOpen_iff.1 hO q hq
  refine ⟨min r1 r2, lt_min hr1 hr2, ?_⟩
  rw [e1, tri_cycle p q m]
  ext u
  simp only [mem_inter_iff, mem_union]
  constructor
  · rintro ⟨hu, hb⟩
    have hb1 : u ∈ Metric.ball q r1 := Metric.ball_subset_ball (min_le_left _ _) hb
    have hb2 : u ∈ Metric.ball q r2 := Metric.ball_subset_ball (min_le_right _ _) hb
    refine ⟨?_, hb⟩
    rcases hu with hu | hu
    · exact (H1 u hb1).1 hu
    · exfalso
      rw [convexHull_eq_triSet h2.ne'] at hu
      have h3 : orient p m u < 0 := hball hb2
      have h4 := (mul_nonneg_iff_of_pos_left h2).1 hu.2.2
      linarith
  · rintro ⟨hu, hb⟩
    have hb1 : u ∈ Metric.ball q r1 := Metric.ball_subset_ball (min_le_left _ _) hb
    exact ⟨Or.inl ((H1 u hb1).2 hu), hb⟩

/-- The four corners of the union of two counterclockwise triangles `p0, p1, p2` and
`p0, p2, p3` on the diagonal `[p0, p2]`: near each `pi` it is the sector from the next point to
the previous one. -/
theorem quad_corners {p0 p1 p2 p3 : ℂ} (h1 : 0 < orient p0 p1 p2) (h2 : 0 < orient p0 p2 p3) :
    IsCornerOf (convexHull ℝ {p0, p1, p2} ∪ convexHull ℝ {p0, p2, p3}) p0 p1 p3 ∧
    IsCornerOf (convexHull ℝ {p0, p1, p2} ∪ convexHull ℝ {p0, p2, p3}) p1 p2 p0 ∧
    IsCornerOf (convexHull ℝ {p0, p1, p2} ∪ convexHull ℝ {p0, p2, p3}) p2 p3 p1 ∧
    IsCornerOf (convexHull ℝ {p0, p1, p2} ∪ convexHull ℝ {p0, p2, p3}) p3 p0 p2 := by
  have h1' : 0 < orient p2 p3 p0 := by rw [← orient_rot]; exact h2
  have h2' : 0 < orient p2 p0 p1 := by rw [← orient_rot, ← orient_rot]; exact h1
  have eR : convexHull ℝ {p2, p3, p0} ∪ convexHull ℝ {p2, p0, p1} =
      convexHull ℝ {p0, p1, p2} ∪ convexHull ℝ {p0, p2, p3} := by
    rw [← tri_cycle p0 p2 p3, ← tri_cycle p1 p2 p0, ← tri_cycle p0 p1 p2]
    exact union_comm _ _
  refine ⟨two_tri_corner h1 h2, one_tri_corner h1 h2, ?_, ?_⟩
  · rw [← eR]; exact two_tri_corner h1' h2'
  · rw [← eR]; exact one_tri_corner h1' h2'

variable {v : Fin 4 → ℂ}

/-- The shoelace sum in four terms. -/
theorem signedArea_four : signedArea v =
    cross (v 0) (v 1) + cross (v 1) (v 2) + cross (v 2) (v 3) + cross (v 3) (v 0) := by
  rw [signedArea, Fin.sum_univ_four]
  rfl

/-- The shoelace sum splits along the diagonal `[v 0, v 2]`. -/
theorem signedArea_eq_zero_two :
    signedArea v = orient (v 0) (v 1) (v 2) + orient (v 0) (v 2) (v 3) := by
  rw [signedArea_four]
  simp only [orient, cross, Complex.sub_re, Complex.sub_im]
  ring

/-- The shoelace sum splits along the diagonal `[v 1, v 3]`. -/
theorem signedArea_eq_one_three :
    signedArea v = orient (v 1) (v 2) (v 3) + orient (v 1) (v 3) (v 0) := by
  rw [signedArea_four]
  simp only [orient, cross, Complex.sub_re, Complex.sub_im]
  ring

/-- Two reals with positive product and positive sum are both positive. -/
theorem pos_of_mul_pos_of_add_pos {x y : ℝ} (h : 0 < x * y) (hs : 0 < x + y) : 0 < x ∧ 0 < y := by
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with h' | h'
  · exact h'
  · exact absurd hs (by linarith [h'.1, h'.2])

/-- (G5a) Near each vertex, the region of a simple counterclockwise quadrilateral is the sector
of its interior angle between its two edges. -/
theorem cornerSector (hv : IsSimpleQuadrilateral v) (hA : 0 < signedArea v) : CornerSector v := by
  show ∀ k : Fin 4, IsCornerOf (quadrilateralRegion v) (v k) (v (k + 1)) (v (k - 1))
  rcases dichotomy hv with h | h
  · have hx := diagSep_zero_iff.1 h
    rw [← orient_rot (v 0) (v 2) (v 3)] at hx
    obtain ⟨h1, h2⟩ := pos_of_mul_pos_of_add_pos hx (by rw [← signedArea_eq_zero_two]; exact hA)
    obtain ⟨c0, c1, c2, c3⟩ := quad_corners h1 h2
    have eR : quadrilateralRegion v =
        convexHull ℝ {v 0, v 1, v 2} ∪ convexHull ℝ {v 0, v 2, v 3} := regionTriangles h
    rw [eR]
    intro k
    fin_cases k
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  · have h' : cross (v 3 - v 1) (v 2 - v 1) * cross (v 3 - v 1) (v 0 - v 1) < 0 := h
    have hr : DiagSep (rot v) 0 := h'
    have eR : quadrilateralRegion v =
        convexHull ℝ {v 1, v 2, v 3} ∪ convexHull ℝ {v 1, v 3, v 0} := by
      rw [← region_rot (v := v)]
      exact regionTriangles hr
    have e1 : cross (v 3 - v 1) (v 2 - v 1) = -orient (v 1) (v 2) (v 3) := by
      simp only [orient, cross, Complex.sub_re, Complex.sub_im]
      ring
    have e2 : cross (v 3 - v 1) (v 0 - v 1) = orient (v 1) (v 3) (v 0) := rfl
    have hx : 0 < orient (v 1) (v 2) (v 3) * orient (v 1) (v 3) (v 0) := by
      rw [e1, e2, neg_mul] at h'
      linarith
    obtain ⟨h1, h2⟩ := pos_of_mul_pos_of_add_pos hx (by rw [← signedArea_eq_one_three]; exact hA)
    obtain ⟨c1, c2, c3, c0⟩ := quad_corners h1 h2
    rw [eR]
    intro k
    fin_cases k
    · exact c0
    · exact c1
    · exact c2
    · exact c3

end SmillieAffine
