import Canon.Lemmas.FareySet.Circular
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Order.CountableDenseLinearOrder

/-!
# The cyclic order of angles

The cyclic order of `Real.Angle` is that of the unit circle, run through counterclockwise. This
file computes it on real representatives and derives the facts that tie an abstract countable
cyclic order to the boundary circle of the disc.

## Main results

* `FareySet.sbtw_coe_angle_iff_of_abs_sub_lt`, `FareySet.sbtw_coe_angle_iff`: for three reals
  that pairwise differ by less than `2 * π`, in particular for three reals of `[0, 2 * π)`, the
  angles are in strict cyclic order exactly when the reals are increasing up to a cyclic
  permutation.
* `FareySet.exists_angle_sbtw_iff`: every countable cyclic order embeds in the circle of angles,
  the strict cyclic order being preserved and reflected.
* `FareySet.cross_pos_of_sbtw`: three points of the unit circle in strict cyclic order span a
  positively oriented triangle.
-/

namespace FareySet

open Real

/-- The cyclic order of three angles whose real representatives pairwise differ by less than a
full turn: the representatives are weakly increasing up to a cyclic permutation. -/
theorem btw_coe_angle_iff_of_abs_sub_lt {x y z : ℝ} (hxy : |x - y| < 2 * π)
    (hyz : |y - z| < 2 * π) (hxz : |x - z| < 2 * π) :
    btw (x : Real.Angle) y z ↔ (x ≤ y ∧ y ≤ z) ∨ (y ≤ z ∧ z ≤ x) ∨ (z ≤ x ∧ x ≤ y) := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  have : Fact ((0 : ℝ) < 2 * π) := ⟨hp⟩
  rw [abs_lt] at hxy hyz hxz
  have key : btw (x : Real.Angle) y z ↔
      toIcoMod hp 0 (y - x) ≤ toIocMod hp 0 (z - x) := QuotientAddGroup.btw_coe_iff'
  rw [key]
  have h1 : toIcoMod hp 0 (y - x) = if x ≤ y then y - x else y - x + 2 * π := by
    rw [toIcoMod_eq_iff]
    split_ifs with h
    · exact ⟨⟨by linarith, by linarith⟩, 0, by simp⟩
    · push Not at h
      exact ⟨⟨by linarith, by linarith⟩, -1, by simp⟩
  have h2 : toIocMod hp 0 (z - x) = if x < z then z - x else z - x + 2 * π := by
    rw [toIocMod_eq_iff]
    split_ifs with h
    · exact ⟨⟨by linarith, by linarith⟩, 0, by simp⟩
    · push Not at h
      exact ⟨⟨by linarith, by linarith⟩, -1, by simp⟩
  rw [h1, h2]
  split_ifs with h h' h'
  · constructor
    · intro h3; left; exact ⟨h, by linarith⟩
    · rintro (h3 | h3 | h3) <;> linarith [h3.1, h3.2]
  · push Not at h'
    constructor
    · intro _; right; right; exact ⟨h', h⟩
    · intro _; linarith
  · push Not at h
    constructor
    · intro h3; linarith
    · rintro (h3 | h3 | h3) <;> linarith [h3.1, h3.2]
  · push Not at h h'
    constructor
    · intro h3; right; left; exact ⟨by linarith, h'⟩
    · rintro (h3 | h3 | h3) <;> linarith [h3.1, h3.2]

/-- The strict cyclic order of three angles whose real representatives pairwise differ by less
than a full turn: the representatives are strictly increasing up to a cyclic permutation. -/
theorem sbtw_coe_angle_iff_of_abs_sub_lt {x y z : ℝ} (hxy : |x - y| < 2 * π)
    (hyz : |y - z| < 2 * π) (hxz : |x - z| < 2 * π) :
    sbtw (x : Real.Angle) y z ↔ (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y) := by
  rw [sbtw_iff_btw_not_btw, btw_coe_angle_iff_of_abs_sub_lt hxy hyz hxz,
    btw_coe_angle_iff_of_abs_sub_lt (x := z) (y := y) (z := x) (by rwa [abs_sub_comm])
      (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])]
  rcases lt_trichotomy x y with h1 | h1 | h1 <;> rcases lt_trichotomy y z with h2 | h2 | h2 <;>
    rcases lt_trichotomy x z with h3 | h3 | h3 <;>
    simp [h1, h2, h3, h1.le, h2.le, h3.le, not_le.2, not_lt.2]

/-- The strict cyclic order of the angles of three reals of `[0, 2 * π)`: the reals are
strictly increasing up to a cyclic permutation. -/
theorem sbtw_coe_angle_iff {x y z : ℝ} (hx : x ∈ Set.Ico 0 (2 * π))
    (hy : y ∈ Set.Ico 0 (2 * π)) (hz : z ∈ Set.Ico 0 (2 * π)) :
    sbtw (x : Real.Angle) y z ↔ (x < y ∧ y < z) ∨ (y < z ∧ z < x) ∨ (z < x ∧ x < y) := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  obtain ⟨hz0, hz1⟩ := hz
  exact sbtw_coe_angle_iff_of_abs_sub_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
    (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)

/-- Every countable cyclic order embeds in the circle of angles: there is a map to `Real.Angle`
that preserves and reflects the strict cyclic order. The circle is cut at a point, the resulting
countable linear order is embedded in the rationals, and these are sent into `(0, 2 * π)` by
`q ↦ π + 2 * arctan q`. -/
theorem exists_angle_sbtw_iff {C : Type*} [CircularOrder C] [Countable C] :
    ∃ θ : C → Real.Angle, ∀ a b c, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c) := by
  rcases isEmpty_or_nonempty C with hC | ⟨⟨o⟩⟩
  · exact ⟨fun _ => 0, fun a => isEmptyElim a⟩
  obtain ⟨L, -, hL⟩ := exists_linearOrder_sbtw o
  obtain ⟨f⟩ := @Order.embedding_from_countable_to_dense C ℚ L _ _ _ _
  have hmono : ∀ a b : C, π + 2 * arctan (f a) < π + 2 * arctan (f b) ↔ a < b := by
    intro a b
    rw [add_lt_add_iff_left, mul_lt_mul_iff_right₀ two_pos, arctan_strictMono.lt_iff_lt,
      Rat.cast_lt, f.lt_iff_lt]
  have hmem : ∀ a : C, π + 2 * arctan (f a) ∈ Set.Ico 0 (2 * π) := by
    intro a
    have h1 := neg_pi_div_two_lt_arctan (f a)
    have h2 := arctan_lt_pi_div_two (f a)
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun a => ((π + 2 * arctan (f a) : ℝ) : Real.Angle), fun a b c => ?_⟩
  rw [sbtw_coe_angle_iff (hmem a) (hmem b) (hmem c), hL]
  simp only [hmono]

/-- For reals `p < q < r` within one full turn, `sin (q - p) + sin (r - q) + sin (p - r)` is
positive: it is `4 * sin ((q - p) / 2) * sin ((r - q) / 2) * sin ((r - p) / 2)`, twice the
signed area of the triangle with vertices at the angles `p`, `q`, `r` of the unit circle. -/
theorem sin_add_sin_add_sin_pos {p q r : ℝ} (hpq : p < q) (hqr : q < r)
    (hrp : r - p < 2 * π) : 0 < sin (q - p) + sin (r - q) + sin (p - r) := by
  have ha : 0 < sin ((q - p) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hb : 0 < sin ((r - q) / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < sin ((q - p) / 2 + (r - q) / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have key : sin (q - p) + sin (r - q) + sin (p - r) =
      4 * sin ((q - p) / 2) * sin ((r - q) / 2) * sin ((q - p) / 2 + (r - q) / 2) := by
    have e1 : q - p = 2 * ((q - p) / 2) := by ring
    have e2 : r - q = 2 * ((r - q) / 2) := by ring
    have e3 : p - r = -(2 * ((q - p) / 2 + (r - q) / 2)) := by ring
    rw [e3, sin_neg, sin_two_mul, e1, e2, sin_two_mul, sin_two_mul]
    simp only [← e1, ← e2]
    rw [sin_add, cos_add]
    linear_combination (-2 * sin ((q - p) / 2) * cos ((q - p) / 2)) *
        sin_sq_add_cos_sq ((r - q) / 2) +
      (-2 * sin ((r - q) / 2) * cos ((r - q) / 2)) * sin_sq_add_cos_sq ((q - p) / 2)
  rw [key]
  positivity

/-- Three points of the unit circle in strict cyclic order span a positively oriented triangle:
the cross product of the two edge vectors issued from the first point is positive. -/
theorem cross_pos_of_sbtw {α β γ : Real.Angle} (h : sbtw α β γ) :
    0 < ((starRingEnd ℂ) ((β.toCircle : ℂ) - α.toCircle) *
      ((γ.toCircle : ℂ) - α.toCircle)).im := by
  have hx := Real.Angle.neg_pi_lt_toReal α
  have hx' := Real.Angle.toReal_le_pi α
  have hy := Real.Angle.neg_pi_lt_toReal β
  have hy' := Real.Angle.toReal_le_pi β
  have hz := Real.Angle.neg_pi_lt_toReal γ
  have hz' := Real.Angle.toReal_le_pi γ
  rw [← Real.Angle.coe_toReal α, ← Real.Angle.coe_toReal β, ← Real.Angle.coe_toReal γ] at h ⊢
  generalize α.toReal = x at *
  generalize β.toReal = y at *
  generalize γ.toReal = z at *
  rw [sbtw_coe_angle_iff_of_abs_sub_lt (abs_lt.2 ⟨by linarith, by linarith⟩)
    (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)] at h
  have hval : ((starRingEnd ℂ) (((y : Real.Angle).toCircle : ℂ) - (x : Real.Angle).toCircle) *
      (((z : Real.Angle).toCircle : ℂ) - (x : Real.Angle).toCircle)).im =
      sin (y - x) + sin (z - y) + sin (x - z) := by
    simp only [Real.Angle.coe_toCircle, Real.Angle.cos_coe, Real.Angle.sin_coe, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.I_re,
      Complex.I_im, sin_sub]
    ring
  rw [hval]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact sin_add_sin_add_sin_pos h1 h2 (by linarith)
  · have := sin_add_sin_add_sin_pos h1 h2 (by linarith)
    linarith
  · have := sin_add_sin_add_sin_pos h1 h2 (by linarith)
    linarith

end FareySet
