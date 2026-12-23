import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# A knotted trochoid in a solid torus

The open solid torus is the product of the plane of the coordinates `y`, `z` and of a circle of
length `30` with the coordinate `x`.  The trochoid is the closed curve
`t ↦ (x, y, z) = (t - sin (2 π t), - cos (2 π t), - sin (4 π t) / 2)` in it.  It has winding number
one.  Each plane on which `y` is constant and between `-1` and `1` meets it in two rows of points.

## Main definitions

* `Disproofs.Trochoid.SolidTorus`: the solid torus.
* `Disproofs.Trochoid.knot`: the set of the points of the curve.

## Main results

* `Disproofs.Trochoid.mk_mem_knot_iff`: the two rows of points.
-/

open Set Real

namespace Disproofs.Trochoid

/-- The open solid torus, with the coordinates `((y, z), x)`. -/
abbrev SolidTorus : Type := (ℝ × ℝ) × AddCircle (30 : ℝ)

instance fact_zero_lt_thirty : Fact ((0 : ℝ) < 30) :=
  ⟨by norm_num⟩

/-- The parametrisation of the trochoid. -/
noncomputable def param (t : ℝ) : SolidTorus :=
  ((-cos (2 * π * t), -(sin (2 * π * t) * cos (2 * π * t))), ((t - sin (2 * π * t) : ℝ) :))

/-- The trochoid, a knot in the solid torus. -/
def knot : Set SolidTorus :=
  range param

/-- The distance of the two rows of points of the trochoid from the row of the integers. -/
noncomputable def shift (y : ℝ) : ℝ :=
  arccos (-y) / (2 * π) - √(1 - y ^ 2)

/-- The height of the second row of points of the trochoid, and of the first one up to the sign. -/
noncomputable def height (y : ℝ) : ℝ :=
  -(y * √(1 - y ^ 2))

/-- Equality in the circle of length `30`. -/
theorem coe_addCircle_eq_iff {a b : ℝ} :
    (a : AddCircle (30 : ℝ)) = b ↔ ∃ n : ℤ, a = b + n * 30 := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine exists_congr fun n => ?_
  rw [zsmul_eq_mul, eq_comm, sub_eq_iff_eq_add']

/-- The functions of the two rows in the parameter of the trochoid. -/
theorem shift_neg_cos {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    shift (-cos (2 * π * s)) = s - sin (2 * π * s) ∧
      height (-cos (2 * π * s)) = sin (2 * π * s) * cos (2 * π * s) := by
  have h₀ : 0 ≤ 2 * π * s := by positivity
  have h₁ : 2 * π * s ≤ π := by nlinarith [pi_pos]
  have h : √(1 - (-cos (2 * π * s)) ^ 2) = sin (2 * π * s) := by
    rw [neg_sq, ← sin_sq, sqrt_sq (sin_nonneg_of_nonneg_of_le_pi h₀ h₁)]
  rw [shift, height, h, neg_neg, arccos_cos h₀ h₁,
    mul_div_cancel_left₀ _ (by positivity)]
  exact ⟨rfl, by ring⟩

/-- The trochoid is invariant under translations by integers. -/
theorem param_intCast_add (k : ℤ) (s : ℝ) :
    param (k + s) = ((-cos (2 * π * s), -(sin (2 * π * s) * cos (2 * π * s))),
      ((k + (s - sin (2 * π * s)) : ℝ) : AddCircle (30 : ℝ))) := by
  have h : 2 * π * (k + s) = 2 * π * s + k * (2 * π) := by ring
  rw [param, h, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi, add_sub_assoc]

/-- **The points of the trochoid on a plane**: a row of points at `k + shift y` and a row at
`k - shift y`, for the integers `k`. -/
theorem mk_mem_knot_iff {x y z : ℝ} :
    (((y, z), (x : AddCircle (30 : ℝ))) : SolidTorus) ∈ knot ↔
      |y| ≤ 1 ∧ ∃ k : ℤ, (x = k + shift y ∧ z = -height y) ∨
        (x = k - shift y ∧ z = height y) := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨k, s, hs, rfl⟩ : ∃ (k : ℤ) (s : ℝ), |s| ≤ 1 / 2 ∧ k + s = t :=
      ⟨round t, t - round t, abs_sub_round t, by ring⟩
    rw [param_intCast_add] at ht
    obtain ⟨ht', hx⟩ := Prod.mk.inj ht
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ht'
    obtain ⟨n, hn⟩ := coe_addCircle_eq_iff.1 hx.symm
    refine ⟨by rw [abs_neg]; exact abs_cos_le_one _, k + n * 30, ?_⟩
    rcases le_total 0 s with h | h
    · obtain ⟨h₁, h₂⟩ := shift_neg_cos h (le_of_abs_le hs)
      exact .inl ⟨by rw [hn, h₁]; push_cast; ring, by rw [h₂]⟩
    · obtain ⟨h₁, h₂⟩ := shift_neg_cos (neg_nonneg.2 h) (by linarith [(abs_le.1 hs).1])
      rw [mul_neg, cos_neg, sin_neg] at h₁ h₂
      exact .inr ⟨by rw [hn, h₁]; push_cast; ring, by rw [h₂]; ring⟩
  · rintro ⟨hy, k, h⟩
    have h₀ := neg_le_of_abs_le hy
    have h₁ := le_of_abs_le hy
    have hπ : 2 * π * (arccos (-y) / (2 * π)) = arccos (-y) := mul_div_cancel₀ _ (by positivity)
    have hs : sin (arccos (-y)) = √(1 - y ^ 2) := by rw [sin_arccos, neg_sq]
    have hc : cos (arccos (-y)) = -y := cos_arccos (by linarith) (by linarith)
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨k + arccos (-y) / (2 * π), ?_⟩
      rw [param_intCast_add, hπ, hs, hc, neg_neg, shift, height]
      congr 2
      ring
    · refine ⟨k + -(arccos (-y) / (2 * π)), ?_⟩
      rw [param_intCast_add, mul_neg, cos_neg, sin_neg, hπ, hs, hc, neg_neg, shift,
        height]
      congr 2
      · ring
      · ring_nf

end Disproofs.Trochoid

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
