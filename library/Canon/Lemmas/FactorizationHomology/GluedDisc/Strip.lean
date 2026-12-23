/-
The disc with an arc of its rim as a strip of the plane.
-/
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The disc as a strip

The points at the angles `α` and `β` cut the rim of the closed unit disc into two arcs.  A Möbius
transformation followed by the logarithm carries the disc without the two points to the closed
strip `0 ≤ y ≤ π` of the plane.  The arc from `β` to `α + 2 π` becomes the lower edge of the strip,
from left to right, and the arc from `α` to `β` the upper edge.

## Main definitions

* `GluingPattern.GluedDisc.toStrip α β`: the map to the strip.
* `GluingPattern.GluedDisc.ofStrip α β`: its inverse.
* `GluingPattern.GluedDisc.edgePosition α β φ`: the place on the lower edge of the point at the
  angle `φ`.
-/

open Complex Set Filter Metric
open scoped Topology Real

noncomputable section

namespace GluingPattern.GluedDisc

/-! ### The Möbius transformation -/

/-- The Möbius transformation of order two that exchanges `c` and the point at infinity.  For `c` on
the lower half of the unit circle it exchanges the disc and the upper half-plane. -/
def exchange (c z : ℂ) : ℂ := (1 - c * z) / (c - z)

section Exchange

variable {c z : ℂ}

/-- The transformation has order two. -/
theorem exchange_exchange (hc : c ^ 2 ≠ 1) (hz : z ≠ c) : exchange c (exchange c z) = z := by
  have h1 : c - z ≠ 0 := sub_ne_zero.2 hz.symm
  have h2 : c ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hc
  have h3 : c - (1 - c * z) / (c - z) = (c ^ 2 - 1) / (c - z) := by
    field_simp
    ring
  rw [exchange, exchange, h3]
  field_simp
  ring

/-- The point at infinity is not exchanged with another one. -/
theorem exchange_ne (hc : c ^ 2 ≠ 1) (hz : z ≠ c) : exchange c z ≠ c := fun h => by
  have h1 : c - z ≠ 0 := sub_ne_zero.2 hz.symm
  rw [exchange, div_eq_iff h1] at h
  exact hc (by linear_combination -h)

/-- The imaginary part measures the distance from the rim of the disc. -/
theorem im_exchange_mul (hc : normSq c = 1) (hz : z ≠ c) :
    (exchange c z).im * normSq (c - z) = -c.im * (1 - normSq z) := by
  have h1 : normSq (c - z) ≠ 0 := (normSq_pos.2 (sub_ne_zero.2 hz.symm)).ne'
  rw [exchange, div_im, sub_mul, div_mul_cancel₀ _ h1, div_mul_cancel₀ _ h1]
  rw [normSq_apply] at hc ⊢
  simp only [sub_im, one_im, mul_im, sub_re, one_re, mul_re]
  linear_combination -z.im * hc

/-- The derivative of the transformation. -/
theorem hasDerivAt_exchange (hz : z ≠ c) :
    HasDerivAt (exchange c) ((1 - c ^ 2) / (c - z) ^ 2) z := by
  have h1 : c - z ≠ 0 := sub_ne_zero.2 hz.symm
  have h := (((hasDerivAt_id z).const_mul c).const_sub 1).div ((hasDerivAt_id z).const_sub c) h1
  refine h.congr_deriv ?_
  simp only [id]
  congr 1
  ring

end Exchange

/-! ### The strip -/

variable (α β : ℝ)

/-- The point that the Möbius transformation exchanges with the point at infinity. -/
def pole : ℂ := exp (((α - β) / 2 : ℝ) * I)

/-- The turn that makes the arc from `α` to `β` symmetric about the real line. -/
def turn : ℂ := exp (((α + β) / 2 : ℝ) * I)

/-- The map of the disc to the strip. -/
def toStrip (z : ℂ) : ℂ := log (exchange (pole α β) (z / turn α β))

/-- The map of the strip to the disc. -/
def ofStrip (ζ : ℂ) : ℂ := turn α β * exchange (pole α β) (exp ζ)

/-- The place on the lower edge of the strip of the point at the angle `φ` of the rim. -/
def edgePosition (φ : ℝ) : ℝ := Real.log (Real.sin ((φ - β) / 2) / Real.sin ((φ - α) / 2))

variable {α β}

/-- The turn is not zero. -/
theorem turn_ne_zero : turn α β ≠ 0 := exp_ne_zero _

/-- The turn has absolute value one. -/
theorem norm_turn : ‖turn α β‖ = 1 := norm_exp_ofReal_mul_I _

/-- The pole lies on the unit circle. -/
theorem normSq_pole : normSq (pole α β) = 1 := by
  rw [normSq_eq_norm_sq, pole, norm_exp_ofReal_mul_I, one_pow]

section

variable (h : α < β) (h' : β < α + 2 * π)

include h h'

/-- The pole lies on the lower half of the circle. -/
theorem pole_im_neg : (pole α β).im < 0 := by
  rw [pole, exp_ofReal_mul_I_im]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)

/-- The pole is not real. -/
theorem pole_sq_ne_one : pole α β ^ 2 ≠ 1 := fun hc => by
  have := pole_im_neg h h'
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans hc) with hc | hc <;> simp [hc] at this

/-- The pole is not a value of the exponential on the strip. -/
theorem exp_ne_pole {ζ : ℂ} (h0 : 0 ≤ ζ.im) (h1 : ζ.im ≤ π) : exp ζ ≠ pole α β := fun he => by
  have := pole_im_neg h h'
  rw [← he, exp_im] at this
  exact this.not_ge (mul_nonneg (Real.exp_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1))

/-- The strip is carried to the disc and back. -/
theorem toStrip_ofStrip {ζ : ℂ} (h0 : 0 ≤ ζ.im) (h1 : ζ.im ≤ π) :
    toStrip α β (ofStrip α β ζ) = ζ := by
  rw [toStrip, ofStrip, mul_div_cancel_left₀ _ turn_ne_zero,
    exchange_exchange (pole_sq_ne_one h h') (exp_ne_pole h h' h0 h1),
    log_exp (by linarith [Real.pi_pos]) h1]

/-- The distance from the rim in the strip. -/
theorem mul_one_sub_normSq_ofStrip {ζ : ℂ} (h0 : 0 ≤ ζ.im) (h1 : ζ.im ≤ π) :
    ∃ r > 0, (exp ζ).im = r * (1 - normSq (ofStrip α β ζ)) := by
  have hne := exp_ne_pole h h' h0 h1
  have hne' := exchange_ne (pole_sq_ne_one h h') hne
  have hpos := normSq_pos.2 (sub_ne_zero.2 hne'.symm)
  have key := im_exchange_mul normSq_pole hne'
  rw [exchange_exchange (pole_sq_ne_one h h') hne] at key
  refine ⟨-(pole α β).im / normSq (pole α β - exchange (pole α β) (exp ζ)),
    div_pos (neg_pos.2 (pole_im_neg h h')) hpos, ?_⟩
  rw [ofStrip, normSq_mul, normSq_eq_norm_sq (turn α β), norm_turn, one_pow, one_mul,
    div_mul_eq_mul_div, eq_div_iff hpos.ne', key]

/-- The inside of the strip is carried to the inside of the disc. -/
theorem norm_ofStrip_lt_one {ζ : ℂ} (h0 : 0 < ζ.im) (h1 : ζ.im < π) : ‖ofStrip α β ζ‖ < 1 := by
  obtain ⟨r, hr, he⟩ := mul_one_sub_normSq_ofStrip h h' h0.le h1.le
  have hpos : 0 < (exp ζ).im := by
    rw [exp_im]
    exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h0 h1)
  rw [he, mul_pos_iff_of_pos_left hr, normSq_eq_norm_sq] at hpos
  nlinarith [norm_nonneg (ofStrip α β ζ)]

/-- The map of the strip to the disc is continuous. -/
theorem continuousOn_ofStrip : ContinuousOn (ofStrip α β) {ζ | 0 ≤ ζ.im ∧ ζ.im ≤ π} := fun _ hζ =>
  (continuousAt_const.mul ((hasDerivAt_exchange
    (exp_ne_pole h h' hζ.1 hζ.2)).continuousAt.comp continuous_exp.continuousAt)).continuousWithinAt

/-- A point inside the disc is not the pole, and it is exchanged with one above the real line. -/
theorem exchange_im_pos {z : ℂ} (hz : ‖z‖ < 1) :
    z / turn α β ≠ pole α β ∧ 0 < (exchange (pole α β) (z / turn α β)).im := by
  have hn : normSq (z / turn α β) = ‖z‖ ^ 2 := by
    rw [normSq_eq_norm_sq, norm_div, norm_turn, div_one]
  have hne : z / turn α β ≠ pole α β := fun he => by
    have h1 := normSq_pole (α := α) (β := β)
    rw [← he, hn] at h1
    nlinarith [norm_nonneg z]
  have hpos := normSq_pos.2 (sub_ne_zero.2 hne.symm)
  refine ⟨hne, pos_of_mul_pos_left ?_ hpos.le⟩
  rw [im_exchange_mul normSq_pole hne, hn]
  exact mul_pos (neg_pos.2 (pole_im_neg h h')) (by nlinarith [norm_nonneg z])

/-- The inside of the disc is carried to the inside of the strip. -/
theorem toStrip_im_mem {z : ℂ} (hz : ‖z‖ < 1) : (toStrip α β z).im ∈ Ioo 0 π := by
  have him := (exchange_im_pos h h' hz).2
  rw [toStrip, log_im]
  refine ⟨(arg_nonneg_iff.2 him.le).lt_of_ne fun he => ?_, arg_lt_pi_iff.2 (Or.inr him.ne')⟩
  exact him.ne' (arg_eq_zero_iff.1 he.symm).2

end

/-- A point of the disc is carried to the strip and back. -/
theorem ofStrip_toStrip (h : α < β) (h' : β < α + 2 * π) {z : ℂ} (hz : z / turn α β ≠ pole α β)
    (h0 : exchange (pole α β) (z / turn α β) ≠ 0) : ofStrip α β (toStrip α β z) = z := by
  rw [ofStrip, toStrip, exp_log h0, exchange_exchange (pole_sq_ne_one h h') hz,
    mul_div_cancel₀ _ turn_ne_zero]

/-- The map to the strip has a nonzero complex derivative. -/
theorem exists_hasDerivAt_toStrip (h : α < β) (h' : β < α + 2 * π) {z : ℂ}
    (hz : z / turn α β ≠ pole α β) (h0 : exchange (pole α β) (z / turn α β) ∈ slitPlane) :
    ∃ a ≠ 0, HasDerivAt (toStrip α β) a z := by
  have h1 := (HasDerivAt.comp (h₂ := exchange (pole α β)) (h := fun z => z / turn α β) z
    (hasDerivAt_exchange hz) ((hasDerivAt_id z).div_const (turn α β))).clog h0
  refine ⟨_, ?_, h1⟩
  refine div_ne_zero (mul_ne_zero (div_ne_zero (sub_ne_zero.2 (pole_sq_ne_one h h').symm)
    (pow_ne_zero _ (sub_ne_zero.2 hz.symm))) (div_ne_zero one_ne_zero turn_ne_zero))
      (slitPlane_ne_zero h0)

/-! ### The rim -/

/-- The Möbius transformation on the rim of the disc. -/
theorem exchange_exp {φ : ℝ} (hφ : Real.sin ((φ - α) / 2) ≠ 0) :
    exp (φ * I) / turn α β ≠ pole α β ∧ exchange (pole α β) (exp (φ * I) / turn α β) =
      (Real.sin ((φ - β) / 2) / Real.sin ((φ - α) / 2) : ℝ) := by
  let A := exp (((φ - α) / 2 : ℝ) * I)
  let B := exp (((φ - β) / 2 : ℝ) * I)
  have hA : A ≠ 0 := exp_ne_zero _
  have hB : B ≠ 0 := exp_ne_zero _
  have h1 : exp (φ * I) / turn α β = A * B := by
    rw [turn, ← exp_sub, ← exp_add]
    congr 1
    push_cast
    ring
  have h2 : pole α β = B / A := by
    rw [pole, ← exp_sub]
    congr 1
    push_cast
    ring
  have hsin : ∀ t : ℝ, (Real.sin t : ℂ) = ((exp (t * I))⁻¹ - exp (t * I)) * I / 2 := fun t => by
    rw [ofReal_sin, Complex.sin, ← exp_neg, neg_mul]
  have hs : A⁻¹ - A ≠ 0 := fun h0 => hφ (ofReal_injective (by
    rw [hsin, show exp (((φ - α) / 2 : ℝ) * I) = A from rfl, h0]
    simp))
  have h3 : B / A - A * B = B * (A⁻¹ - A) := by ring
  refine ⟨fun he => mul_ne_zero hB hs ?_, ?_⟩
  · rw [← h3, ← h1, ← h2, he, sub_self]
  · rw [exchange, h1, h2, h3, ofReal_div, hsin, hsin, show exp (((φ - α) / 2 : ℝ) * I) = A from rfl,
      show exp (((φ - β) / 2 : ℝ) * I) = B from rfl]
    field_simp

/-- The sines at an angle of the lower arc. -/
theorem sin_pos_of_mem (h : α < β) {φ : ℝ} (hφ : φ ∈ Ioo β (α + 2 * π)) :
    0 < Real.sin ((φ - β) / 2) ∧ 0 < Real.sin ((φ - α) / 2) :=
  ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2]),
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])⟩

/-- The arc from `β` to `α + 2 π` becomes the lower edge of the strip. -/
theorem toStrip_exp (h : α < β) {φ : ℝ} (hφ : φ ∈ Ioo β (α + 2 * π)) :
    toStrip α β (exp (φ * I)) = edgePosition α β φ := by
  obtain ⟨h1, h2⟩ := sin_pos_of_mem h hφ
  rw [toStrip, (exchange_exp h2.ne').2, edgePosition, ofReal_log (div_pos h1 h2).le]

/-- The lower edge of the strip runs counterclockwise round the disc. -/
theorem strictMonoOn_edgePosition (h : α < β) (h' : β < α + 2 * π) :
    StrictMonoOn (edgePosition α β) (Ioo β (α + 2 * π)) := fun φ hφ ψ hψ hlt => by
  obtain ⟨h1, h2⟩ := sin_pos_of_mem h hφ
  obtain ⟨h3, h4⟩ := sin_pos_of_mem h hψ
  refine Real.log_lt_log (div_pos h1 h2) ((div_lt_div_iff₀ h2 h4).2 (sub_pos.1 ?_))
  have key : Real.sin ((ψ - β) / 2) * Real.sin ((φ - α) / 2) -
      Real.sin ((φ - β) / 2) * Real.sin ((ψ - α) / 2) =
        Real.sin ((ψ - φ) / 2) * Real.sin ((β - α) / 2) := by
    simp only [sub_div, Real.sin_sub]
    ring
  rw [key]
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hφ.1, hψ.2]))
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- The place on the lower edge depends continuously on the angle. -/
theorem continuousOn_edgePosition (h : α < β) :
    ContinuousOn (edgePosition α β) (Ioo β (α + 2 * π)) := by
  refine ContinuousOn.log (ContinuousOn.div (by fun_prop) (by fun_prop) fun φ hφ =>
    (sin_pos_of_mem h hφ).2.ne') fun φ hφ => ?_
  obtain ⟨h1, h2⟩ := sin_pos_of_mem h hφ
  exact (div_pos h1 h2).ne'

/-- The arc from `α` to `β` becomes the upper edge of the strip. -/
theorem tendsto_toStrip_im (h : α < β) (h' : β < α + 2 * π) {φ : ℝ} (hφ : φ ∈ Ioo α β) :
    Tendsto (fun z => (toStrip α β z).im) (𝓝[ball 0 1] exp (φ * I)) (𝓝 π) := by
  have h1 : Real.sin ((φ - β) / 2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hφ.2]) (by linarith [hφ.1])
  have h2 : 0 < Real.sin ((φ - α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hφ.1]) (by linarith [hφ.2])
  obtain ⟨h3, h4⟩ := exchange_exp (β := β) h2.ne'
  have h5 : ContinuousAt (fun z => exchange (pole α β) (z / turn α β)) (exp (φ * I)) :=
    ContinuousAt.comp (f := fun z => z / turn α β) (hasDerivAt_exchange h3).continuousAt
      (continuousAt_id.div_const _)
  have h6 : Tendsto (fun z => exchange (pole α β) (z / turn α β)) (𝓝[ball 0 1] exp (φ * I))
      (𝓝[{z | 0 ≤ z.im}] exchange (pole α β) (exp (φ * I) / turn α β)) :=
    tendsto_nhdsWithin_iff.2 ⟨h5.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun z hz =>
        (exchange_im_pos h h' (mem_ball_zero_iff.1 hz)).2.le⟩
  refine ((tendsto_arg_nhdsWithin_im_nonneg_of_re_neg_of_im_zero ?_ ?_).comp h6).congr
    fun z => (log_im _).symm
  · rw [h4, ofReal_re]
    exact div_neg_of_neg_of_pos h1 h2
  · rw [h4, ofReal_im]

end GluingPattern.GluedDisc

end
