/-
The straight picture in the strip across an interval cut: points and conditions.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.UncutCollar

/-!
# The picture across a cut interval

In grid units the point `(u, v)` of the strip is `((u - 20) / 25, b * (20 - v) / 40)`, so the lines
`u = 10` and `u = 30` are `x = ∓2/5` and the level `v = 20` is the interval.  The edge between the
two boundary lines is the graph of a height over `u`.  A collar of the uncut sheet is wanted which
near the interval has just the polar lines of its two ends.

## Main definitions

* `DefectTQFT.FRS.stripPoint b p`: the point with the grid coordinates `p`.
* `DefectTQFT.FRS.IsEdgeHeight e`: the heights of the edge with the slots at the three coupons.
* `DefectTQFT.FRS.edgeArc f c b e`: the points which the collar moves onto the edge.
* `DefectTQFT.FRS.IsChordCollar f c r a φ₁`: collars with the polar lines near the interval.

## Main results

* `DefectTQFT.FRS.IsChordCollar.eq_or_exists_endPolar`: what the collar moves near the interval.
* `DefectTQFT.FRS.IsChordCollar.edgeArc_subset`: the edge arc is in a thin strip.
-/

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- The point of the strip with the coordinates `(u, v)` in fortieths of the column. -/
def stripPoint (b : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := ((p.1 - 20) / 25, b * (20 - p.2) / 40)

/-- The height of the edge over the sideways coordinate, in the straight picture. -/
structure IsEdgeHeight (e : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ e
  mem : ∀ u, e u ∈ Ioo (1 : ℝ) 39
  ends : e 10 = 20 ∧ e 30 = 20
  atM : e 11 = 19 ∧ deriv e 11 < 0 ∧ (∀ u ∈ Ico (10 : ℝ) 11, e u ∈ Ioo (19 : ℝ) 21) ∧
    ∀ u ∈ Ioc (11 : ℝ) 12, e u < 19
  atN : e 28 = 21 ∧ deriv e 28 < 0 ∧ (∀ u ∈ Ioc (28 : ℝ) 30, e u ∈ Ioo (19 : ℝ) 21) ∧
    ∀ u ∈ Ico (26 : ℝ) 28, 21 < e u
  atPair : e (39 / 2) = 34 ∧ e (41 / 2) = 34 ∧ 0 < deriv e (39 / 2) ∧ deriv e (41 / 2) < 0 ∧
    (∀ u ∈ Ioo (39 / 2 : ℝ) (41 / 2), e u ∈ Ioo (34 : ℝ) 36) ∧
    (∀ u ∈ Ico (37 / 2 : ℝ) (39 / 2), e u < 34) ∧ ∀ u ∈ Ioc (41 / 2 : ℝ) (43 / 2), e u < 34

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} (f : ℝ × ℝ → X.carrier) (c : BoundaryCollar X.carrier)

/-- The points which the collar moves onto the edge of height `e` in the strip of width `b`. -/
def edgeArc (b : ℝ) (e : ℝ → ℝ) : Set X.carrier :=
  c.push ⁻¹' ((fun u => f (stripPoint b (u, e u))) '' Icc 10 30)

/-- The collar has near the two ends of the interval the polar lines of the radius of the band,
down to a depth where their radius is at most `1/4`, and no other lines near the interval. -/
structure IsChordCollar (r : ℝ → ℝ) (a φ₁ : ℝ) : Prop where
  depth : a ∈ Ico (4 : ℝ) 5 ∧ ∀ φ, BandProfile.radiusAt (r φ) a ≤ 1 / 4
  lines : ∃ bottom : Bool → ℝ → c.base.carrier,
    (∀ right, ∀ t ∈ Icc (0 : ℝ) a, ∀ φ ∈ Icc (-φ₁) φ₁, c.point t (bottom right φ) =
      f (endPolar right (BandProfile.radiusAt (r φ) t) φ)) ∧
    ∀ t ∈ Icc (0 : ℝ) a, ∀ m, ∀ z ∈ unitDisc, |z.2| ≤ φ₁ / 8 → c.point t m = f z →
      ∃ right, ∃ φ ∈ Icc (-φ₁) φ₁, m = bottom right φ

namespace IsChordCollar

variable {f c} {r : ℝ → ℝ} {a φ₁ ε : ℝ} {M N : Mod C A} (hc : IsChordCollar f c r a φ₁)
  (hf : IsIntervalCollar X f ε M N) (hr : IsLineRadius r) (hφ₁ : φ₁ ∈ Ioo 0 ε)
  {x : X.carrier} {z : ℝ × ℝ}

open BandProfile (radiusAt radiusAt_of_le lt_radiusAt strictAnti_radiusAt)

omit [BraidedCategory C] [MonObj A] in
include hr in
theorem radius_mem (φ : ℝ) : r φ ∈ Ioo (4 / 25 : ℝ) 1 :=
  ⟨(show (4 / 25 : ℝ) < 2 / 5 by norm_num).trans_le (hr.mem φ).1, (hr.mem φ).2⟩

omit [BraidedCategory C] [MonObj A] in
include hr in
theorem radiusAt_mem {t : ℝ} (ht : 0 ≤ t) (φ : ℝ) : radiusAt (r φ) t ∈ Icc (4 / 25 : ℝ) 1 := by
  refine ⟨(lt_radiusAt (radius_mem hr φ) t).le,
    ((strictAnti_radiusAt (radius_mem hr φ)).antitone ht).trans_eq ?_⟩
  rw [radiusAt_of_le (radius_mem hr φ) zero_le_one, zero_mul, sub_zero]

omit [BraidedCategory C] [MonObj A] in
include hr hφ₁ in
/-- The polar lines near the ends are in the strip. -/
theorem endPolar_mem_strip (s : Bool) {t φ : ℝ} (ht : 0 ≤ t) (hφ : φ ∈ Icc (-φ₁) φ₁) :
    endPolar s (radiusAt (r φ) t) φ ∈ discStrip ε := by
  have hR : radiusAt (r φ) t ∈ Icc (0 : ℝ) 1 :=
    ⟨(show (0 : ℝ) ≤ 4 / 25 by norm_num).trans (radiusAt_mem hr ht φ).1,
      (radiusAt_mem hr ht φ).2⟩
  exact ⟨endPolar_mem_disc s φ hR,
    ((abs_endPolar_snd_le s φ hR).trans (abs_le.2 hφ)).trans_lt hφ₁.2⟩

include hc hf hr hφ₁ in
/-- **What is moved near the interval.**  It is fixed and on no line up to depth `4`, or it is on
a polar line of an end and moves along it. -/
theorem eq_or_exists_endPolar (hz : z ∈ unitDisc) (hz2 : |z.2| ≤ φ₁ / 8)
    (h : c.push x = f z) :
    (x = f z ∧ ∀ t ∈ Icc (0 : ℝ) 4, ∀ m, c.point t m ≠ x) ∨
      ∃ s, ∃ φ ∈ Icc (-φ₁) φ₁, ∃ t ∈ Icc (0 : ℝ) 4,
        x = f (endPolar s (radiusAt (r φ) t) φ) ∧
          z = endPolar s (radiusAt (r φ) (BoundaryCollar.shift t)) φ := by
  by_cases hx : ∃ t ∈ Icc (0 : ℝ) 4, ∃ m, c.point t m = x
  · obtain ⟨t, ht, m, rfl⟩ := hx
    obtain ⟨bottom, hb, honly⟩ := hc.lines
    have ht' : BoundaryCollar.shift t ∈ Icc (0 : ℝ) a :=
      ⟨zero_le_one.trans (BoundaryCollar.one_le_shift ht.1),
        ((BoundaryCollar.strictMono_shift.monotone ht.2).trans_eq
          (BoundaryCollar.shift_of_ge (by norm_num))).trans hc.depth.1.1⟩
    rw [c.push_point ht.1] at h
    obtain ⟨s, φ, hφ, rfl⟩ := honly _ ht' m z hz hz2 h
    refine .inr ⟨s, φ, hφ, t, ht, hb s t ⟨ht.1, ht.2.trans hc.depth.1.1⟩ φ hφ, ?_⟩
    rw [hb s _ ht' φ hφ] at h
    exact (hf.injOn (endPolar_mem_strip hr hφ₁ s ht'.1 hφ)
      ⟨hz, hz2.trans_lt (by linarith [hφ₁.1, hφ₁.2])⟩ h).symm
  · push Not at hx
    refine .inl ⟨?_, hx⟩
    rwa [c.push_eq_self fun p hp he => hx _ ⟨Manifold.halfLineCoord_nonneg _, hp⟩ p.2
      ((congrArg c.map (show (Manifold.halfLineMk (Manifold.halfLineCoord p.1), p.2) = p from
        Prod.ext (Manifold.halfLineMk_coord _) rfl)).trans he)] at h

include hc hf hr hφ₁ in
/-- What is moved into a thin strip lies in a strip at most `25/4` times as wide. -/
theorem exists_eq_of_push_eq (hz : z ∈ unitDisc) (hz2 : |z.2| ≤ φ₁ / 8) (h : c.push x = f z) :
    ∃ w ∈ unitDisc, |w.2| ≤ 25 / 4 * |z.2| ∧ x = f w := by
  obtain ⟨rfl, -⟩ | ⟨s, φ, hφ, t, ht, rfl, rfl⟩ := hc.eq_or_exists_endPolar hf hr hφ₁ hz hz2 h
  · exact ⟨z, hz, by linarith [abs_nonneg z.2], rfl⟩
  · refine ⟨_, (endPolar_mem_strip hr hφ₁ s ht.1 hφ).1, ?_, rfl⟩
    have h1 := radiusAt_mem hr ht.1 φ
    have h2 := radiusAt_mem hr (zero_le_one.trans (BoundaryCollar.one_le_shift ht.1)) φ
    show |_ * Real.sin φ| ≤ 25 / 4 * |_ * Real.sin φ|
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ radiusAt (r φ) t by linarith [h1.1]),
      abs_of_nonneg (show (0 : ℝ) ≤ radiusAt (r φ) (BoundaryCollar.shift t) by linarith [h2.1]),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [h1.2, h2.1]) (abs_nonneg _)

include hf hφ₁ in
theorem half_le_abs_cos {φ : ℝ} (hφ : φ ∈ Icc (-φ₁) φ₁) : 1 / 2 ≤ |Real.cos φ| := by
  have h1 : |φ| ≤ 1 := (abs_le.2 hφ).trans (hφ₁.2.le.trans hf.width.2.le)
  refine le_trans ?_ (le_abs_self _)
  have h2 : φ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one φ).2 h1
  linarith [Real.one_sub_sq_div_two_le_cos (x := φ)]

omit [BraidedCategory C] [MonObj A] in
theorem abs_endPolar_fst (s : Bool) {ρ : ℝ} (hρ : 0 ≤ ρ) (φ : ℝ) :
    |(endPolar s ρ φ).1| = ρ * |Real.cos φ| := by
  show |side s * (ρ * Real.cos φ)| = _
  rw [abs_mul, abs_mul, abs_of_nonneg hρ, show |side s| = 1 by cases s <;> simp [side], one_mul]

include hc hf hr hφ₁ in
/-- A boundary point moved into the strip comes to the lines `x = ±2/5`. -/
theorem abs_fst_of_push_boundary (hx : x ∈ (𝓡∂ 2).boundary X.carrier) (hz : z ∈ unitDisc)
    (hz2 : |z.2| ≤ φ₁ / 8) (h : c.push x = f z) : |z.1| = 2 / 5 := by
  obtain ⟨m, rfl⟩ := c.mem_boundary_iff.1 hx
  obtain ⟨bottom, hb, honly⟩ := hc.lines
  have ha : (1 : ℝ) ∈ Icc 0 a := ⟨zero_le_one, by linarith [hc.depth.1.1]⟩
  rw [c.push_point_of_le le_rfl zero_le_one, zero_add] at h
  obtain ⟨s, φ, hφ, rfl⟩ := honly 1 ha m z hz hz2 h
  rw [hb s 1 ha φ hφ] at h
  rw [← hf.injOn (endPolar_mem_strip hr hφ₁ s zero_le_one hφ)
      ⟨hz, hz2.trans_lt (by linarith [hφ₁.1, hφ₁.2])⟩ h,
    abs_endPolar_fst s (by linarith [(radiusAt_mem hr zero_le_one φ).1]),
    radiusAt_of_le (radius_mem hr φ) le_rfl, one_mul, sub_sub_cancel]
  exact hr.straight φ (half_le_abs_cos hf hφ₁ hφ)

include hc hf hr hφ₁ in
/-- The strip between the lines `x = ±2/5` is in the image of the collar's push. -/
theorem mem_range_push (hz : z ∈ unitDisc) (hz2 : |z.2| ≤ φ₁ / 8) (hz1 : |z.1| ≤ 2 / 5) :
    f z ∈ range c.push := by
  rw [c.range_push]
  by_contra hlt
  rw [mem_ofPred_eq, not_le] at hlt
  obtain ⟨t, ht, m, he⟩ := c.exists_point_eq (show c.depth (f z) < 2 by linarith) le_rfl
  obtain ⟨bottom, hb, honly⟩ := hc.lines
  have hta : t ∈ Icc 0 a := ⟨ht.1, by linarith [ht.2, hc.depth.1.1]⟩
  obtain ⟨s, φ, hφ, rfl⟩ := honly t hta m z hz hz2 he
  rw [hb s t hta φ hφ] at he
  rw [← hf.injOn (endPolar_mem_strip hr hφ₁ s ht.1 hφ)
      ⟨hz, hz2.trans_lt (by linarith [hφ₁.1, hφ₁.2])⟩ he,
    abs_endPolar_fst s (by linarith [(radiusAt_mem hr ht.1 φ).1]),
    radiusAt_of_le (radius_mem hr φ) (by linarith [ht.2])] at hz1
  have hcos := half_le_abs_cos hf hφ₁ hφ
  have h1 := hr.straight φ hcos
  nlinarith [mul_pos (show 0 < 1 - t by linarith [ht.2])
    (show 0 < 1 - r φ by linarith [(hr.mem φ).2])]

include hc hf hr hφ₁ in
/-- The arc moved onto the edge is in the strip of the half width `φ₁ / 8`. -/
theorem edgeArc_subset {e : ℝ → ℝ} (he : ∀ u, e u ∈ Ioo (1 : ℝ) 39) {b : ℝ}
    (hb : b ∈ Ioc 0 (φ₁ / 25)) : edgeArc f c b e ⊆ f '' {z ∈ unitDisc | |z.2| ≤ φ₁ / 8} := by
  rintro x ⟨u, hu, h⟩
  have hz2 : |(stripPoint b (u, e u)).2| ≤ b / 2 := abs_le.2
    ⟨show -(b / 2) ≤ b * (20 - e u) / 40 by nlinarith [(he u).2, hb.1],
      show b * (20 - e u) / 40 ≤ b / 2 by nlinarith [(he u).1, hb.1]⟩
  have hε := hf.width
  have hz : stripPoint b (u, e u) ∈ unitDisc := by
    show ((u - 20) / 25) ^ 2 + (stripPoint b (u, e u)).2 ^ 2 ≤ 1
    have h2 : (stripPoint b (u, e u)).2 ^ 2 ≤ (1 / 4) ^ 2 :=
      sq_le_sq' (by linarith [(abs_le.1 hz2).1, hb.2, hφ₁.2, hε.2])
        (by linarith [(abs_le.1 hz2).2, hb.2, hφ₁.2, hε.2])
    nlinarith [hu.1, hu.2]
  obtain ⟨w, hw, hw2, rfl⟩ := hc.exists_eq_of_push_eq hf hr hφ₁ hz
    (hz2.trans (by linarith [hb.1, hb.2])) h.symm
  exact mem_image_of_mem f ⟨hw, by linarith [hb.2]⟩

end IsChordCollar

end DefectTQFT.FRS

end
