/-
The leaves that cut a tunnel out of the part of space below a band.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# The leaves at a crossing

In the coordinates `(p, q, z)` of a box the band is, in each plane of constant `p`, the segment
from `(-p, -h p)` to `(p, h p)` of the coordinates `(q, z)`. In polar coordinates `(ρ, α)` about
its lower end, with the unit its half length and `α` measured from it, the leaf `t` comes
straight from the boundary of the band with the tube of radius `r` about the lower end to a point
at radius `outer` near the downward direction, and goes down from there.

## Main definitions

* `SkeinStructure.Guts.BoxLeaf.sectionPoint`: the polar coordinates in a plane.
* `SkeinStructure.Guts.BoxLeaf.point`: the leaves.

## Main results

* `SkeinStructure.Guts.BoxLeaf.injOn_point`: the leaves are disjoint.
* `SkeinStructure.Guts.BoxLeaf.point_height_nonpos`: they stay below the projection plane.
* `SkeinStructure.Guts.BoxLeaf.point_ne_band`, `SkeinStructure.Guts.BoxLeaf.tube_lt_point`: away
  from their inner ends they avoid band and tube.
-/

open Real Set

noncomputable section

namespace SkeinStructure.Guts.BoxLeaf

/-- The half width of the range of the leaves. -/
def width : ℝ := 3

/-- The radius at which the leaves turn down. -/
def outer : ℝ := 1 / 4

/-- How fast the downward ends turn with the leaf. -/
def speed : ℝ := 1 / 40

/-- The point with the polar coordinates `(ρ, α)` about the lower end of the band in the plane
`p`, the band having the height `η` there. -/
def sectionPoint (η p ρ α : ℝ) : ℝ × ℝ × ℝ :=
  (p, -p + ρ * (p * cos α - η * sin α), -η + ρ * (p * sin α + η * cos α))

/-- The distance along the boundary beyond the tube. -/
def excess (τ : ℝ) : ℝ := max (max (-τ) (τ - 2 * π)) 0

/-- The radius of the boundary point `τ`. -/
def innerRadius (r τ : ℝ) : ℝ := r + (outer - r) / 2 * (excess τ / (1 + excess τ))

/-- The angle of the boundary point `τ`. -/
def innerAngle (τ : ℝ) : ℝ := min (max τ 0) (2 * π)

/-- The half length of the band. -/
def halfLength (η p : ℝ) : ℝ := √(p ^ 2 + η ^ 2)

/-- The downward direction, measured from the band. -/
def downAngle (η p : ℝ) : ℝ := π + arcsin (p / halfLength η p)

/-- The tilt of the downward end of a leaf from the vertical. -/
def tilt (p t : ℝ) : ℝ := p * (π / 4) + speed * t

/-- The angle of the outer end of a leaf. -/
def outerAngle (η p t : ℝ) : ℝ := downAngle η p + tilt p t

/-- The boundary parameter of the inner end of a leaf, the crossing of the tube taking place
where `|p| ≤ c`. -/
def innerParam (c p t : ℝ) : ℝ := π + 4 * π / c * p + t

/-- The straight part of a leaf. -/
def bend (h : ℝ → ℝ) (r c p t l : ℝ) : ℝ × ℝ × ℝ :=
  sectionPoint (h p) p ((1 - l) * innerRadius r (innerParam c p t) + l * outer)
    ((1 - l) * innerAngle (innerParam c p t) + l * outerAngle (h p) p t)

/-- The foot of the straight part of a leaf. -/
def knee (h : ℝ → ℝ) (p t : ℝ) : ℝ × ℝ × ℝ :=
  sectionPoint (h p) p outer (outerAngle (h p) p t)

/-- The height of the horizontal part that continues a leaf. -/
def floor (t : ℝ) : ℝ := -1 + speed * (|t| - 2)

/-- A leaf: the straight part for parameters up to `1`, then down to the horizontal part. -/
def point (h : ℝ → ℝ) (r c p t l : ℝ) : ℝ × ℝ × ℝ :=
  (p, (bend h r c p t (min l 1)).2.1,
    (1 - max (l - 1) 0) * (bend h r c p t (min l 1)).2.2 + max (l - 1) 0 * floor t)

section Section

variable {η p ρ α : ℝ}

/-- The band does not shrink to a point. -/
theorem halfLength_pos (h : p ≠ 0 ∨ η ≠ 0) : 0 < halfLength η p := by
  refine sqrt_pos.2 ?_
  rcases h with h | h <;> positivity

/-- The coordinate of a plane divided by the half length of the band lies between `-1` and `1`. -/
theorem abs_div_halfLength_le (h : p ≠ 0 ∨ η ≠ 0) : |p / halfLength η p| ≤ 1 := by
  rw [abs_div, abs_of_pos (halfLength_pos h), div_le_one (halfLength_pos h), halfLength,
    ← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (by nlinarith [sq_nonneg η])

/-- The cosine and the sine of the downward direction. -/
theorem cos_sin_downAngle (hη : 0 ≤ η) (h : p ≠ 0 ∨ η ≠ 0) :
    cos (downAngle η p) = -η / halfLength η p ∧ sin (downAngle η p) = -p / halfLength η p := by
  have hL := halfLength_pos h
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_div_halfLength_le h)
  constructor
  · rw [downAngle, add_comm, cos_add_pi, cos_arcsin, neg_div]
    congr 1
    rw [sqrt_eq_iff_eq_sq (by nlinarith) (by positivity), div_pow, div_pow, one_sub_div
      (by positivity)]
    congr 1
    rw [halfLength, sq_sqrt (by positivity)]
    ring
  · rw [downAngle, add_comm, sin_add_pi, sin_arcsin h1 h2, neg_div]

/-- A point near the downward direction in coordinates. -/
theorem sectionPoint_down (hη : 0 ≤ η) (h : p ≠ 0 ∨ η ≠ 0) (w : ℝ) :
    sectionPoint η p ρ (downAngle η p + w) =
      (p, -p + ρ * (halfLength η p * sin w), -η - ρ * (halfLength η p * cos w)) := by
  obtain ⟨hc, hs⟩ := cos_sin_downAngle hη h
  have hL := (halfLength_pos h).ne'
  have hsq : halfLength η p ^ 2 = p ^ 2 + η ^ 2 := sq_sqrt (by positivity)
  have h1 : p * cos (downAngle η p + w) - η * sin (downAngle η p + w) = halfLength η p * sin w := by
    rw [cos_add, sin_add, hc, hs]
    field_simp
    linear_combination -(sin w) * hsq
  have h2 : p * sin (downAngle η p + w) + η * cos (downAngle η p + w) =
      -(halfLength η p * cos w) := by
    rw [cos_add, sin_add, hc, hs]
    field_simp
    linear_combination cos w * hsq
  rw [sectionPoint, h1, h2]
  ring_nf

/-- Equal points of one plane have equal radii, and equal angles up to full turns. -/
theorem sectionPoint_eq_iff (h : p ≠ 0 ∨ η ≠ 0) {ρ' α' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') :
    sectionPoint η p ρ α = sectionPoint η p ρ' α' ↔ ρ = ρ' ∧ ∃ k : ℤ, α' = α + k * (2 * π) := by
  constructor
  · intro e
    simp only [sectionPoint, Prod.mk.injEq, add_right_inj, true_and] at e
    obtain ⟨e1, e2⟩ := e
    have hsq : p ^ 2 + η ^ 2 ≠ 0 := by rcases h with h | h <;> positivity
    have ec : ρ * cos α = ρ' * cos α' :=
      mul_left_cancel₀ hsq (by linear_combination p * e1 + η * e2)
    have es : ρ * sin α = ρ' * sin α' :=
      mul_left_cancel₀ hsq (by linear_combination -η * e1 + p * e2)
    obtain rfl : ρ = ρ' := by
      have : ρ ^ 2 = ρ' ^ 2 := by
        linear_combination (ρ * cos α + ρ' * cos α') * ec + (ρ * sin α + ρ' * sin α') * es -
          ρ ^ 2 * sin_sq_add_cos_sq α + ρ' ^ 2 * sin_sq_add_cos_sq α'
      nlinarith
    refine ⟨rfl, ?_⟩
    obtain ⟨k, hk⟩ := (cos_eq_one_iff (α' - α)).1 (by
      rw [cos_sub, ← mul_left_cancel₀ hρ.ne' ec, ← mul_left_cancel₀ hρ.ne' es]
      linear_combination cos_sq_add_sin_sq α)
    exact ⟨k, by linarith⟩
  · rintro ⟨rfl, k, rfl⟩
    simp [sectionPoint, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]

end Section

section Boundary

variable {r τ τ' : ℝ}

/-- The excess is nowhere negative. -/
theorem excess_nonneg (τ : ℝ) : 0 ≤ excess τ := le_max_right _ _

/-- Before the tube the excess is the distance to it. -/
theorem excess_of_nonpos (h : τ ≤ 0) : excess τ = -τ := by
  have := pi_pos
  rw [excess, max_eq_left (by linarith : τ - 2 * π ≤ -τ), max_eq_left (by linarith)]

/-- Beyond the tube the excess is the distance to it. -/
theorem excess_of_ge (h : 2 * π ≤ τ) : excess τ = τ - 2 * π := by
  have := pi_pos
  rw [excess, max_eq_right (by linarith : -τ ≤ τ - 2 * π), max_eq_left (by linarith)]

/-- On the tube there is no excess. -/
theorem excess_of_mem (h : τ ∈ Icc 0 (2 * π)) : excess τ = 0 := by
  rw [excess, max_eq_right (max_le (by linarith [h.1]) (by linarith [h.2]))]

/-- The squeeze of the excess into the unit interval is strictly increasing. -/
theorem div_one_add_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) : x / (1 + x) < y / (1 + y) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- The radii of the boundary lie between those of the tube and of the knees. -/
theorem innerRadius_mem (hr : r < outer) (τ : ℝ) : innerRadius r τ ∈ Ico r outer := by
  have h0 := excess_nonneg τ
  have h1 : excess τ / (1 + excess τ) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h2 : 0 ≤ excess τ / (1 + excess τ) := by positivity
  constructor <;> unfold innerRadius <;> nlinarith

/-- On the tube the radius is that of the tube. -/
theorem innerRadius_of_mem (h : τ ∈ Icc 0 (2 * π)) : innerRadius r τ = r := by
  simp [innerRadius, excess_of_mem h]

/-- The radius grows strictly with the excess. -/
theorem innerRadius_lt (hr : r < outer) (h : excess τ < excess τ') :
    innerRadius r τ < innerRadius r τ' := by
  have h1 := div_one_add_lt (excess_nonneg τ) h
  unfold innerRadius
  nlinarith

/-- Before the tube the angle is zero. -/
theorem innerAngle_of_nonpos (h : τ ≤ 0) : innerAngle τ = 0 := by
  rw [innerAngle, max_eq_right h, min_eq_left (by positivity)]

/-- On the tube the angle is the parameter. -/
theorem innerAngle_of_mem (h : τ ∈ Icc 0 (2 * π)) : innerAngle τ = τ := by
  rw [innerAngle, max_eq_left h.1, min_eq_left h.2]

/-- Beyond the tube the angle is a full turn. -/
theorem innerAngle_of_ge (h : 2 * π ≤ τ) : innerAngle τ = 2 * π := by
  rw [innerAngle, max_eq_left (le_trans (by positivity) h), min_eq_right h]

/-- The angles of the boundary lie in one turn. -/
theorem innerAngle_mem (τ : ℝ) : innerAngle τ ∈ Icc 0 (2 * π) :=
  ⟨le_min (le_max_right _ _) (by positivity), min_le_right _ _⟩

/-- The angle is zero only before the tube. -/
theorem nonpos_of_innerAngle_eq_zero (h : innerAngle τ = 0) : τ ≤ 0 := by
  by_contra h'
  rcases le_or_gt τ (2 * π) with h'' | h''
  · linarith [innerAngle_of_mem ⟨(not_le.1 h').le, h''⟩]
  · linarith [innerAngle_of_ge h''.le, pi_pos]

/-- The angle is a full turn only beyond the tube. -/
theorem le_of_innerAngle_eq_two_pi (h : innerAngle τ = 2 * π) : 2 * π ≤ τ := by
  by_contra h'
  rcases le_or_gt τ 0 with h'' | h''
  · linarith [innerAngle_of_nonpos h'', pi_pos]
  · linarith [innerAngle_of_mem ⟨h''.le, (not_le.1 h').le⟩]

/-- Two straight parts with ends in the same order are disjoint. -/
theorem eq_of_segment_eq (hr : r < outer) {e e' l l' : ℝ} (hτ : τ < τ') (he : e < e')
    (he0 : 0 < e) (he' : e' < 2 * π) (hl : l ∈ Icc (0 : ℝ) 1) (hl' : l' ∈ Icc (0 : ℝ) 1)
    (hρ : (1 - l) * innerRadius r τ + l * outer = (1 - l') * innerRadius r τ' + l' * outer)
    (hα : (1 - l) * innerAngle τ + l * e = (1 - l') * innerAngle τ' + l' * e') : False := by
  obtain ⟨hl0, hl1⟩ := hl
  obtain ⟨hl0', hl1'⟩ := hl'
  obtain ⟨hρ1, hρ2⟩ := innerRadius_mem hr τ
  obtain ⟨hρ1', hρ2'⟩ := innerRadius_mem hr τ'
  rcases le_or_gt τ 0 with h | h
  · rw [innerAngle_of_nonpos h] at hα
    rcases le_or_gt τ' 0 with h' | h'
    · rw [innerAngle_of_nonpos h'] at hα
      have hlt : innerRadius r τ' < innerRadius r τ :=
        innerRadius_lt hr (by rw [excess_of_nonpos h, excess_of_nonpos h']; linarith)
      rcases eq_or_lt_of_le hl0 with rfl | hl0
      · obtain rfl : l' = 0 := by nlinarith
        linarith
      · have hll : l' < l := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.2 hl1) (sub_nonneg.2 hlt.le),
          mul_pos (sub_pos.2 hll) (sub_pos.2 hρ2')]
    · rcases le_or_gt τ' (2 * π) with h'' | h''
      · rw [innerAngle_of_mem ⟨h'.le, h''⟩] at hα
        rw [innerRadius_of_mem ⟨h'.le, h''⟩] at hρ
        have : l ≤ l' := by nlinarith
        rcases eq_or_lt_of_le hl0 with rfl | hl0
        · rcases eq_or_lt_of_le hl1' with rfl | hl1'
          · linarith
          · nlinarith [mul_pos (sub_pos.2 hl1') h', mul_nonneg hl0' (he0.trans he).le]
        · nlinarith [mul_nonneg (sub_nonneg.2 hl1') h'.le, mul_pos hl0 (sub_pos.2 he),
            mul_nonneg (sub_nonneg.2 this) (he0.trans he).le]
      · rw [innerAngle_of_ge h''.le] at hα
        nlinarith
  · have h' : 0 < τ' := h.trans hτ
    rcases le_or_gt τ' (2 * π) with h'' | h''
    · rw [innerRadius_of_mem ⟨h.le, by linarith⟩, innerRadius_of_mem ⟨h'.le, h''⟩] at hρ
      obtain rfl : l = l' := by nlinarith
      rw [innerAngle_of_mem ⟨h.le, by linarith⟩, innerAngle_of_mem ⟨h'.le, h''⟩] at hα
      rcases eq_or_lt_of_le hl1 with rfl | hl1 <;> nlinarith
    · rw [innerAngle_of_ge h''.le] at hα
      rcases le_or_gt τ (2 * π) with h3 | h3
      · rw [innerAngle_of_mem ⟨h.le, h3⟩] at hα
        rw [innerRadius_of_mem ⟨h.le, h3⟩] at hρ
        have hlt : r < innerRadius r τ' := by
          simpa [innerRadius_of_mem (r := r) ⟨h.le, h3⟩] using innerRadius_lt hr
            (show excess τ < excess τ' by
              rw [excess_of_mem ⟨h.le, h3⟩, excess_of_ge h''.le]; linarith)
        have : l' ≤ l := by nlinarith
        rcases eq_or_lt_of_le hl0 with rfl | hl0
        · obtain rfl : l' = 0 := le_antisymm this hl0'
          linarith
        · nlinarith
      · rw [innerAngle_of_ge h3.le] at hα
        have hlt : innerRadius r τ < innerRadius r τ' :=
          innerRadius_lt hr (by rw [excess_of_ge h3.le, excess_of_ge h''.le]; linarith)
        rcases eq_or_lt_of_le hl0' with rfl | hl0'
        · obtain rfl : l = 0 := by nlinarith
          linarith
        · have hll : l < l' := by nlinarith
          nlinarith [mul_nonneg (sub_nonneg.2 hl1') (sub_nonneg.2 hlt.le),
            mul_pos (sub_pos.2 hll) (sub_pos.2 hρ2)]

end Boundary

section Leaves

variable {h : ℝ → ℝ} {r c p t t' l l' : ℝ}

/-- What the leaves ask of the height of the upper arc and of the crossing interval. -/
structure IsHeight (h : ℝ → ℝ) (c : ℝ) : Prop where
  continuous : Continuous h
  nonneg : ∀ p, 0 ≤ h p
  le_quarter : ∀ p, h p ≤ 1 / 4
  pos : 0 < c
  le_self : ∀ p, |p| ≤ c → c ≤ h p

namespace IsHeight

/-- The band does not shrink to a point in any plane. -/
theorem ne_zero (hh : IsHeight h c) (p : ℝ) : p ≠ 0 ∨ h p ≠ 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact .inr (hh.pos.trans_le (hh.le_self 0 (by simpa using hh.pos.le))).ne'
  · exact .inl hp

/-- The half length of the band is small enough for the leaves. -/
theorem halfLength_le (hh : IsHeight h c) (hp : p ∈ Icc (-1 : ℝ) 1) :
    halfLength (h p) p ≤ 5 / 4 := by
  refine sqrt_le_iff.2 ⟨by norm_num, ?_⟩
  nlinarith [hp.1, hp.2, hh.nonneg p, hh.le_quarter p]

end IsHeight

/-- The tilt stays away from the horizontal. -/
theorem tilt_mem (hp : p ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-width) width) :
    tilt p t ∈ Ioo (-(π / 2)) (π / 2) := by
  simp only [tilt, speed, width] at *
  constructor <;> nlinarith [hp.1, hp.2, ht.1, ht.2, pi_gt_three]

/-- The outer ends lie strictly inside the turn. -/
theorem outerAngle_mem (η : ℝ) (hp : p ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-width) width) :
    outerAngle η p t ∈ Ioo 0 (2 * π) := by
  obtain ⟨h1, h2⟩ := tilt_mem hp ht
  have h3 := neg_pi_div_two_le_arcsin (p / halfLength η p)
  have h4 := arcsin_le_pi_div_two (p / halfLength η p)
  simp only [outerAngle, downAngle]
  constructor <;> linarith

/-- The outer ends follow the order of the leaves. -/
theorem outerAngle_lt (η p : ℝ) (h : t < t') : outerAngle η p t < outerAngle η p t' := by
  simp only [outerAngle, tilt, speed]
  linarith

/-- The inner ends follow the order of the leaves. -/
theorem innerParam_lt (c p : ℝ) (h : t < t') : innerParam c p t < innerParam c p t' := by
  simp only [innerParam]
  linarith

/-- Left of the crossing interval the inner end lies before the tube. -/
theorem innerParam_nonpos (hc : 0 < c) (hp : p ≤ -c) (ht : t ∈ Icc (-width) width) :
    innerParam c p t ≤ 0 := by
  have h1 : 4 * π / c * p ≤ -(4 * π) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    nlinarith [pi_pos]
  simp only [innerParam, width] at *
  linarith [ht.2, pi_gt_three]

/-- Right of the crossing interval the inner end lies beyond the tube. -/
theorem le_innerParam (hc : 0 < c) (hp : c ≤ p) (ht : t ∈ Icc (-width) width) :
    2 * π ≤ innerParam c p t := by
  have h1 : 4 * π ≤ 4 * π / c * p := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [pi_pos]
  simp only [innerParam, width] at *
  linarith [ht.1, pi_gt_three]

/-- The straight part away from the boundary is outside the tube and off the band. -/
theorem bend_mem (η : ℝ) (hr : r < outer) (hp : p ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-width) width) (hl : l ∈ Ioc (0 : ℝ) 1) (c : ℝ) :
    (1 - l) * innerRadius r (innerParam c p t) + l * outer ∈ Ioc r outer ∧
      (1 - l) * innerAngle (innerParam c p t) + l * outerAngle η p t ∈ Ioo 0 (2 * π) := by
  obtain ⟨h1, h2⟩ := innerRadius_mem hr (innerParam c p t)
  obtain ⟨h3, h4⟩ := innerAngle_mem (innerParam c p t)
  obtain ⟨h5, h6⟩ := outerAngle_mem η hp ht
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hl.1, hl.2]

/-- The squared distance of a point from the lower end of the band. -/
theorem sectionPoint_dist_sq (η p ρ α : ℝ) :
    ((sectionPoint η p ρ α).2.1 + p) ^ 2 + ((sectionPoint η p ρ α).2.2 + η) ^ 2 =
      (ρ * halfLength η p) ^ 2 := by
  simp only [sectionPoint, halfLength]
  rw [mul_pow, sq_sqrt (by positivity)]
  linear_combination ρ ^ 2 * (p ^ 2 + η ^ 2) * sin_sq_add_cos_sq α

/-- The straight part ends at the knee. -/
theorem bend_one (h : ℝ → ℝ) (r c p t : ℝ) : bend h r c p t 1 = knee h p t := by
  simp [bend, knee]

/-- The knee in coordinates. -/
theorem knee_eq (hh : IsHeight h c) (p t : ℝ) :
    knee h p t = (p, -p + outer * (halfLength (h p) p * sin (tilt p t)),
      -h p - outer * (halfLength (h p) p * cos (tilt p t))) :=
  sectionPoint_down (hh.nonneg p) (hh.ne_zero p) _

/-- The knee is below the band and above the horizontal parts. -/
theorem knee_height_mem (hh : IsHeight h c) (hp : p ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-width) width) :
    (knee h p t).2.2 ∈ Ioo (floor t) (-h p) := by
  rw [knee_eq hh]
  have h1 := halfLength_pos (hh.ne_zero p)
  have h2 := cos_pos_of_mem_Ioo (tilt_mem hp ht)
  have h3 : |t| ≤ 3 := abs_le.2 ht
  have h4 := mul_le_mul (hh.halfLength_le hp) (cos_le_one (tilt p t)) h2.le (by norm_num)
  have h5 := mul_pos h1 h2
  simp only [floor, speed, outer, mem_Ioo]
  constructor <;> linarith [hh.le_quarter p]

/-- A leaf below its knee. -/
theorem point_of_one_lt (hl : 1 < l) (h : ℝ → ℝ) (r c p t : ℝ) :
    point h r c p t l =
      (p, (knee h p t).2.1, (2 - l) * (knee h p t).2.2 + (l - 1) * floor t) := by
  rw [point, min_eq_right hl.le, max_eq_left (by linarith), bend_one]
  ring_nf

/-- A leaf above its knee. -/
theorem point_of_le_one (hl : l ≤ 1) (h : ℝ → ℝ) (r c p t : ℝ) :
    point h r c p t l = bend h r c p t l := by
  rw [point, min_eq_left hl, max_eq_right (by linarith)]
  simp only [sub_zero, one_mul, zero_mul, add_zero]
  rfl

/-- A point below a knee is strictly lower. -/
theorem height_lt_knee (hh : IsHeight h c) (hp : p ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-width) width) (hl : 1 < l) :
    (point h r c p t l).2.2 < (knee h p t).2.2 := by
  rw [point_of_one_lt hl]
  nlinarith [(knee_height_mem hh hp ht).1]

/-- The straight parts do not pass below the knees. -/
theorem bend_ne_below (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer) (hp : p ∈ Icc (-1 : ℝ) 1)
    (ht' : t' ∈ Icc (-width) width) (hl : l ∈ Icc (0 : ℝ) 1) (hl' : 1 < l') : bend h r c p t l ≠ point h r c p t' l' := by
  intro e
  set ρ := (1 - l) * innerRadius r (innerParam c p t) + l * outer
  have hρ : 0 ≤ ρ ∧ ρ ≤ outer := by
    obtain ⟨h1, h2⟩ := innerRadius_mem hr.2 (innerParam c p t)
    constructor <;> simp only [ρ] <;> nlinarith [hl.1, hl.2, hr.1, hr.2]
  have hL := halfLength_pos (hh.ne_zero p)
  have h1 := height_lt_knee (r := r) hh hp ht' hl'
  have h2 := knee_height_mem hh hp ht'
  have h3 := sectionPoint_dist_sq (h p) p outer (outerAngle (h p) p t')
  have h4 : ((bend h r c p t l).2.1 + p) ^ 2 + ((bend h r c p t l).2.2 + h p) ^ 2 =
      (ρ * halfLength (h p) p) ^ 2 := sectionPoint_dist_sq _ _ _ _
  rw [← knee.eq_def] at h3
  rw [e, show (point h r c p t' l').2.1 = (knee h p t').2.1 by rw [point_of_one_lt hl']] at h4
  have h5 : (ρ * halfLength (h p) p) ^ 2 ≤ (outer * halfLength (h p) p) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hρ.1 hL.le) (mul_le_mul_of_nonneg_right hρ.2 hL.le) 2
  nlinarith [h2.2]

/-- **The leaves are disjoint.** -/
theorem injOn_point (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer) :
    InjOn (fun x : ℝ × ℝ × ℝ => point h r c x.1 x.2.1 x.2.2)
      (Icc (-1) 1 ×ˢ Icc (-width) width ×ˢ Icc 0 2) := by
  rintro ⟨p, t, l⟩ ⟨hp, ht, hl⟩ ⟨p', t', l'⟩ ⟨-, ht', hl'⟩ e
  obtain rfl : p = p' := congrArg Prod.fst e
  simp only [Prod.mk.injEq, true_and] at e ⊢
  have hL := halfLength_pos (hh.ne_zero p)
  by_cases h1 : l ≤ 1 <;> by_cases h1' : l' ≤ 1
  · rw [point_of_le_one h1, point_of_le_one h1', bend, bend] at e
    have hpos : ∀ {s m : ℝ}, m ∈ Icc (0 : ℝ) 1 →
        0 < (1 - m) * innerRadius r (innerParam c p s) + m * outer := fun {s m} hm => by
      obtain ⟨h1, h2⟩ := innerRadius_mem hr.2 (innerParam c p s)
      nlinarith [hm.1, hm.2, hr.1, hr.2]
    obtain ⟨eρ, k, eα⟩ := (sectionPoint_eq_iff (hh.ne_zero p) (hpos ⟨hl.1, h1⟩)
      (hpos ⟨hl'.1, h1'⟩)).1 e
    have hπ := pi_gt_three
    have hrng : ∀ {s m : ℝ}, s ∈ Icc (-width) width → m ∈ Icc (0 : ℝ) 1 →
        (1 - m) * innerAngle (innerParam c p s) + m * outerAngle (h p) p s ∈ Icc 0 (2 * π) :=
      fun {s m} hs hm => by
        obtain ⟨h3, h4⟩ := innerAngle_mem (innerParam c p s)
        obtain ⟨h5, h6⟩ := outerAngle_mem (h p) hp hs
        constructor <;> nlinarith [hm.1, hm.2]
    have hk : k = 0 := by
      obtain ⟨a1, a2⟩ := hrng ht ⟨hl.1, h1⟩
      obtain ⟨b1, b2⟩ := hrng ht' ⟨hl'.1, h1'⟩
      have hk1 : k ≤ 1 := by
        have : (k : ℝ) ≤ 1 := by nlinarith
        exact_mod_cast this
      have hk2 : -1 ≤ k := by
        have : (-1 : ℝ) ≤ k := by nlinarith
        exact_mod_cast this
      obtain rfl | rfl | rfl : k = -1 ∨ k = 0 ∨ k = 1 := by omega
      rotate_left
      · rfl
      all_goals
        exfalso
        push_cast at eα
        obtain rfl : l = 0 := by
          by_contra hne
          obtain ⟨-, h5, h6⟩ := bend_mem (h p) hr.2 hp ht ⟨lt_of_le_of_ne hl.1 (Ne.symm hne), h1⟩ c
          linarith
        obtain rfl : l' = 0 := by
          by_contra hne
          obtain ⟨-, h5, h6⟩ :=
            bend_mem (h p) hr.2 hp ht' ⟨lt_of_le_of_ne hl'.1 (Ne.symm hne), h1'⟩ c
          linarith
        simp only [sub_zero, one_mul, zero_mul, add_zero] at eα a1 a2 b1 b2
        simp only [width] at ht ht'
        rcases eq_or_lt_of_le a1 with e2 | e2
        · have e1 : innerAngle (innerParam c p t') = 2 * π := by linarith
          have := le_of_innerAngle_eq_two_pi e1
          have := nonpos_of_innerAngle_eq_zero e2.symm
          simp only [innerParam] at *
          linarith [ht.1, ht.2, ht'.1, ht'.2]
        · have e1 : innerAngle (innerParam c p t) = 2 * π := by linarith
          have e3 : innerAngle (innerParam c p t') = 0 := by linarith
          have := le_of_innerAngle_eq_two_pi e1
          have := nonpos_of_innerAngle_eq_zero e3
          simp only [innerParam] at *
          linarith [ht.1, ht.2, ht'.1, ht'.2]
    subst hk
    simp only [Int.cast_zero, zero_mul, add_zero] at eα
    obtain rfl : t = t' := by
      rcases lt_trichotomy t t' with hlt | heq | hlt
      · exact (eq_of_segment_eq hr.2 (innerParam_lt c p hlt) (outerAngle_lt _ p hlt)
          (outerAngle_mem _ hp ht).1 (outerAngle_mem _ hp ht').2 ⟨hl.1, h1⟩ ⟨hl'.1, h1'⟩ eρ
          eα.symm).elim
      · exact heq
      · exact (eq_of_segment_eq hr.2 (innerParam_lt c p hlt) (outerAngle_lt _ p hlt)
          (outerAngle_mem _ hp ht').1 (outerAngle_mem _ hp ht).2 ⟨hl'.1, h1'⟩ ⟨hl.1, h1⟩ eρ.symm
          eα).elim
    have h2 := (innerRadius_mem hr.2 (innerParam c p t)).2
    exact ⟨rfl, by nlinarith⟩
  · rw [point_of_le_one h1] at e
    exact absurd e (bend_ne_below hh hr hp ht' ⟨hl.1, h1⟩ (not_le.1 h1'))
  · rw [point_of_le_one h1'] at e
    exact absurd e.symm (bend_ne_below hh hr hp ht ⟨hl'.1, h1'⟩ (not_le.1 h1))
  · rw [point_of_one_lt (not_le.1 h1), point_of_one_lt (not_le.1 h1')] at e
    simp only [Prod.mk.injEq, true_and, knee_eq hh, add_right_inj] at e
    obtain ⟨eq1, eq2⟩ := e
    have hsin : sin (tilt p t) = sin (tilt p t') :=
      mul_left_cancel₀ hL.ne' (mul_left_cancel₀ (by norm_num [outer]) eq1)
    have htilt := injOn_sin (Ioo_subset_Icc_self (tilt_mem hp ht))
      (Ioo_subset_Icc_self (tilt_mem hp ht')) hsin
    obtain rfl : t = t' := by
      simp only [tilt, speed] at htilt
      linarith
    have h2 := (knee_height_mem hh hp ht).1
    rw [knee_eq hh] at h2
    exact ⟨rfl, by nlinarith⟩

/-- The leaves are continuous. -/
theorem continuous_point (hh : IsHeight h c) (r : ℝ) :
    Continuous fun x : ℝ × ℝ × ℝ => point h r c x.1 x.2.1 x.2.2 := by
  have hc := hh.continuous
  have hdown : Continuous fun p => downAngle (h p) p :=
    continuous_const.add (continuous_arcsin.comp (continuous_id.div
      ((continuous_id.pow 2).add (hc.pow 2)).sqrt fun p => (halfLength_pos (hh.ne_zero p)).ne'))
  have hexc : Continuous excess :=
    ((continuous_neg).max (continuous_id.sub continuous_const)).max continuous_const
  have hrad : Continuous (innerRadius r) :=
    continuous_const.add (continuous_const.mul (hexc.div (continuous_const.add hexc) fun τ => by
      have := excess_nonneg τ
      positivity))
  have hang : Continuous innerAngle :=
    (continuous_id.max continuous_const).min continuous_const
  have hτ : Continuous fun x : ℝ × ℝ × ℝ => innerParam c x.1 x.2.1 :=
    (continuous_const.add (continuous_const.mul continuous_fst)).add
      (continuous_fst.comp continuous_snd)
  have hout : Continuous fun x : ℝ × ℝ × ℝ => outerAngle (h x.1) x.1 x.2.1 :=
    (hdown.comp continuous_fst).add ((continuous_fst.mul continuous_const).add
      (continuous_const.mul (continuous_fst.comp continuous_snd)))
  have hl : Continuous fun x : ℝ × ℝ × ℝ => min x.2.2 1 :=
    (continuous_snd.comp continuous_snd).min continuous_const
  have hb : Continuous fun x : ℝ × ℝ × ℝ => bend h r c x.1 x.2.1 (min x.2.2 1) := by
    have hρ : Continuous fun x : ℝ × ℝ × ℝ => (1 - min x.2.2 1) *
        innerRadius r (innerParam c x.1 x.2.1) + min x.2.2 1 * outer :=
      ((continuous_const.sub hl).mul (hrad.comp hτ)).add (hl.mul continuous_const)
    have hα : Continuous fun x : ℝ × ℝ × ℝ => (1 - min x.2.2 1) *
        innerAngle (innerParam c x.1 x.2.1) + min x.2.2 1 * outerAngle (h x.1) x.1 x.2.1 :=
      ((continuous_const.sub hl).mul (hang.comp hτ)).add (hl.mul hout)
    simp only [bend, sectionPoint]
    fun_prop
  simp only [point, floor]
  fun_prop

/-- A leaf away from its inner end misses the band. -/
theorem point_ne_band (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer) (hp : p ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-width) width) (hl : l ∈ Ioc (0 : ℝ) 2) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    point h r c p t l ≠ (p, s * p, s * h p) := by
  intro e
  rcases le_or_gt l 1 with h1 | h1
  · obtain ⟨⟨hρ, -⟩, hα⟩ := bend_mem (h p) hr.2 hp ht ⟨hl.1, h1⟩ c
    rw [point_of_le_one h1, bend] at e
    have hband : (p, s * p, s * h p) = sectionPoint (h p) p (s + 1) 0 := by
      simp [sectionPoint]
      constructor <;> ring
    rw [hband] at e
    rcases eq_or_lt_of_le hs.1 with hs1 | hs1
    · have h3 := sectionPoint_dist_sq (h p) p (s + 1) 0
      rw [← e, sectionPoint_dist_sq, ← hs1] at h3
      have := halfLength_pos (hh.ne_zero p)
      nlinarith [mul_pos (hr.1.trans hρ) this]
    · obtain ⟨-, k, hk⟩ :=
        (sectionPoint_eq_iff (hh.ne_zero p) (hr.1.trans hρ) (by linarith)).1 e
      have hk0 : (k : ℝ) < 0 := by nlinarith [hα.1, pi_pos]
      have hk1 : (-1 : ℝ) < k := by nlinarith [hα.2, pi_pos]
      norm_cast at hk0 hk1
      omega
  · have h2 := height_lt_knee (r := r) hh hp ht h1
    rw [e] at h2
    nlinarith [(knee_height_mem hh hp ht).2, hs.1, hh.nonneg p]

/-- A leaf away from its inner end is outside the tube. -/
theorem tube_lt_point (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer) (hp : p ∈ Icc (-1 : ℝ) 1)
    (ht : t ∈ Icc (-width) width) (hl : l ∈ Ioc (0 : ℝ) 2) :
    (r * halfLength (h p) p) ^ 2 <
      ((point h r c p t l).2.1 + p) ^ 2 + ((point h r c p t l).2.2 + h p) ^ 2 := by
  have hL := halfLength_pos (hh.ne_zero p)
  rcases le_or_gt l 1 with h1 | h1
  · rw [point_of_le_one h1, bend, sectionPoint_dist_sq]
    obtain ⟨⟨hρ, -⟩, -⟩ := bend_mem (h p) hr.2 hp ht ⟨hl.1, h1⟩ c
    exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hρ hL) (mul_nonneg hr.1.le hL.le) two_ne_zero
  · have h2 := height_lt_knee (r := r) hh hp ht h1
    have h3 := sectionPoint_dist_sq (h p) p outer (outerAngle (h p) p t)
    rw [← knee.eq_def] at h3
    rw [show (point h r c p t l).2.1 = (knee h p t).2.1 by rw [point_of_one_lt h1]]
    have h4 : (r * halfLength (h p) p) ^ 2 ≤ (outer * halfLength (h p) p) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hr.1.le hL.le) (mul_le_mul_of_nonneg_right hr.2.le hL.le) 2
    nlinarith [(knee_height_mem hh hp ht).2]

/-- A direction past half a turn that is near the downward one occurs only for small `|p|`. -/
theorem abs_le_of_tilt (hh : IsHeight h c) (hx : |arcsin (p / halfLength (h p) p)| ≤ 3 / 40) :
    |p| ≤ h p := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_div_halfLength_le (hh.ne_zero p))
  have hL := halfLength_pos (hh.ne_zero p)
  have h3 : |p / halfLength (h p) p| ≤ 3 / 40 := by
    rw [← sin_arcsin h1 h2]
    exact (abs_sin_le_abs).trans hx
  rw [abs_div, abs_of_pos hL, div_le_iff₀ hL] at h3
  have h4 : halfLength (h p) p ≤ |p| + h p :=
    sqrt_le_iff.2 ⟨add_nonneg (abs_nonneg p) (hh.nonneg p),
      by nlinarith [abs_nonneg p, hh.nonneg p, sq_abs p]⟩
  linarith

/-- The leaves are below the plane by half the height of the band. -/
theorem point_height_le (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer)
    (hp : p ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-width) width) (hl : l ∈ Icc (0 : ℝ) 2) :
    (point h r c p t l).2.2 ≤ -(h p) / 2 := by
  have h0 := hh.nonneg p
  rcases lt_or_ge 1 l with h1 | h1
  · linarith [height_lt_knee (r := r) hh hp ht h1, (knee_height_mem hh hp ht).2]
  rw [point_of_le_one h1, bend]
  set ρ := (1 - l) * innerRadius r (innerParam c p t) + l * outer
  set α := (1 - l) * innerAngle (innerParam c p t) + l * outerAngle (h p) p t
  have hρ : 0 ≤ ρ ∧ ρ ≤ 1 / 4 := by
    obtain ⟨h2, h3⟩ := innerRadius_mem hr.2 (innerParam c p t)
    simp only [ρ, outer] at *
    constructor <;> nlinarith [hl.1, hr.1, hr.2]
  show -h p + ρ * (p * sin α + h p * cos α) ≤ -(h p) / 2
  suffices h2 : p * sin α + h p * cos α ≤ 2 * h p by nlinarith
  have hcos : h p * cos α ≤ h p := mul_le_of_le_one_right h0 (cos_le_one α)
  have hsmall : |p| ≤ h p → p * sin α + h p * cos α ≤ 2 * h p := fun h3 => by
    have : p * sin α ≤ |p| * 1 := (le_abs_self _).trans
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_sin_le_one α) (abs_nonneg p))
    linarith
  by_cases hpc : |p| ≤ c
  · exact hsmall (hpc.trans (hh.le_self p hpc))
  obtain ⟨he1, he2⟩ := outerAngle_mem (h p) hp ht
  have hq := neg_pi_div_two_le_arcsin (p / halfLength (h p) p)
  have hq' := arcsin_le_pi_div_two (p / halfLength (h p) p)
  simp only [width] at ht
  have hsign := abs_le.1 (abs_div_halfLength_le (hh.ne_zero p))
  rcases lt_or_ge p 0 with hp0 | hp0
  · rw [abs_of_neg hp0, not_le] at hpc
    have hα : α = l * outerAngle (h p) p t := by
      simp only [α]
      rw [innerAngle_of_nonpos (innerParam_nonpos hh.pos (by linarith) ht), mul_zero, zero_add]
    rcases le_or_gt α π with hαπ | hαπ
    · have : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi (by rw [hα]; nlinarith [hl.1]) hαπ
      nlinarith
    · refine hsmall (abs_le_of_tilt hh ?_)
      have h4 : π < outerAngle (h p) p t := by nlinarith [hl.1]
      have h5 : arcsin (p / halfLength (h p) p) ≤ 0 :=
        arcsin_nonpos.2 (div_nonpos_of_nonpos_of_nonneg hp0.le (sqrt_nonneg _))
      rw [abs_of_nonpos h5]
      simp only [outerAngle, downAngle, tilt, speed] at h4
      nlinarith [pi_pos, ht.2]
  · rw [abs_of_nonneg hp0, not_le] at hpc
    have hα : α = (1 - l) * (2 * π) + l * outerAngle (h p) p t := by
      simp only [α]
      rw [innerAngle_of_ge (le_innerParam hh.pos hpc.le ht)]
    rcases le_or_gt π α with hαπ | hαπ
    · have : sin α ≤ 0 := by
        rw [← sin_sub_two_pi]
        exact sin_nonpos_of_nonpos_of_neg_pi_le
          (by rw [hα]; nlinarith [hl.1, pi_pos]) (by linarith)
      nlinarith
    · refine hsmall (abs_le_of_tilt hh ?_)
      have h4 : outerAngle (h p) p t < π := by nlinarith [hl.1, pi_pos]
      have h5 : 0 ≤ arcsin (p / halfLength (h p) p) :=
        arcsin_nonneg.2 (div_nonneg hp0 (sqrt_nonneg _))
      rw [abs_of_nonneg h5]
      simp only [outerAngle, downAngle, tilt, speed] at h4
      nlinarith [pi_pos, ht.1]

/-- **The leaves stay below the projection plane.** -/
theorem point_height_nonpos (hh : IsHeight h c) (hr : r ∈ Ioo 0 outer)
    (hp : p ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-width) width) (hl : l ∈ Icc (0 : ℝ) 2) :
    (point h r c p t l).2.2 ≤ 0 :=
  (point_height_le hh hr hp ht hl).trans (by linarith [hh.nonneg p])

/-- The inner end of a leaf on the boundary of band and tube. -/
theorem point_zero (h : ℝ → ℝ) (r c p t : ℝ) :
    point h r c p t 0 =
      sectionPoint (h p) p (innerRadius r (innerParam c p t))
        (innerAngle (innerParam c p t)) := by
  rw [point_of_le_one zero_le_one, bend]
  simp

/-- The foot of a leaf on the horizontal part. -/
theorem point_two (hh : IsHeight h c) (r p t : ℝ) :
    point h r c p t 2 = (p, -p + outer * (halfLength (h p) p * sin (tilt p t)), floor t) := by
  rw [point_of_one_lt one_lt_two, knee_eq hh]
  norm_num

end Leaves

end SkeinStructure.Guts.BoxLeaf

end
