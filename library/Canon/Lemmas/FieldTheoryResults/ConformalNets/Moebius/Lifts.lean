/-
The lifts to the line of the Möbius transformations of the circle.
-/
import Canon.FieldTheoryResults.ConformalNets.QuarterRotation.Moebius
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Moebius.Splitting
import Canon.Lemmas.FieldTheoryResults.ConformalNets.RealGapUnit.Boost

/-!
# Lifts of Möbius transformations

The point `t` of the circle of length four is the line through the vector with the angle
`π / 4 * (t + 1)`, and a matrix of positive determinant moves these lines. A lift of this
transformation to the real line is determined by its value at one point. These lifts are the
elements of the universal cover of the Möbius group.

## Main definitions

* `FieldTheoryResults.ConformalNets.IsMoebiusLift`: the lifts of the transformation of a matrix.

## Main results

* `FieldTheoryResults.ConformalNets.exists_isMoebiusLift`: every matrix of positive determinant has a lift.
* `FieldTheoryResults.ConformalNets.mem_moebiusCover_iff`: the elements of the universal cover.
-/

open Set ConformalNet Complex
open scoped ComplexConjugate Real

noncomputable section

namespace FieldTheoryResults.ConformalNets

/-- The first coordinate of the vector of the point `t`. -/
def lineCos (t : ℝ) : ℝ := Real.cos (π / 4 * (t + 1))

/-- The second coordinate of the vector of the point `t`. -/
def lineSin (t : ℝ) : ℝ := Real.sin (π / 4 * (t + 1))

theorem lineCos_sq_add_lineSin_sq (t : ℝ) : lineCos t ^ 2 + lineSin t ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq _

/-- The diffeomorphism `g` of the circle moves the lines of the plane as the matrix with the
entries `a`, `b`, `c` and `d` does, and the angle of every vector as far as the lift to the line
says. -/
structure IsMoebiusLift (a b c d : ℝ) (g : ℝ → ℝ) : Prop where
  /-- It is a diffeomorphism of the circle. -/
  isCircleDiffeo : IsCircleDiffeo g
  /-- The matrix carries the vector of a point to a positive multiple of that of its image. -/
  exists_scale : ∀ t, ∃ r > 0, a * lineCos t + b * lineSin t = r * lineCos (g t) ∧
    c * lineCos t + d * lineSin t = r * lineSin (g t)

/-- Points whose vectors point in the same direction differ by a multiple of two turns. -/
theorem exists_sub_eq {x y r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h₁ : r * lineCos x = r' * lineCos y) (h₂ : r * lineSin x = r' * lineSin y) :
    ∃ k : ℤ, x - y = 8 * k := by
  have hrr : r = r' := by
    have e : r ^ 2 = r' ^ 2 := by
      linear_combination (-(r ^ 2)) * lineCos_sq_add_lineSin_sq x +
        r' ^ 2 * lineCos_sq_add_lineSin_sq y + (r * lineCos x + r' * lineCos y) * h₁ +
        (r * lineSin x + r' * lineSin y) * h₂
    exact (pow_left_inj₀ hr.le hr'.le two_ne_zero).1 e
  subst hrr
  have hc : lineCos x = lineCos y := mul_left_cancel₀ hr.ne' h₁
  have hs : lineSin x = lineSin y := mul_left_cancel₀ hr.ne' h₂
  have hcos : Real.cos (π / 4 * (x + 1) - π / 4 * (y + 1)) = 1 := by
    rw [Real.cos_sub]
    change lineCos x * lineCos y + lineSin x * lineSin y = 1
    rw [hc, hs, ← pow_two, ← pow_two, lineCos_sq_add_lineSin_sq]
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hcos
  refine ⟨k, ?_⟩
  have := Real.pi_pos
  field_simp at hk
  linarith

namespace IsMoebiusLift

variable {a b c d a' b' c' d' : ℝ} {g g' : ℝ → ℝ}

/-- Composites. -/
theorem comp (h : IsMoebiusLift a b c d g) (h' : IsMoebiusLift a' b' c' d' g') :
    IsMoebiusLift (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d')
      (g ∘ g') := by
  refine ⟨h.isCircleDiffeo.comp h'.isCircleDiffeo, fun t => ?_⟩
  obtain ⟨r', hr', e₁, e₂⟩ := h'.exists_scale t
  obtain ⟨r, hr, e₃, e₄⟩ := h.exists_scale (g' t)
  refine ⟨r * r', mul_pos hr hr', ?_, ?_⟩
  · show _ = r * r' * lineCos (g (g' t))
    linear_combination r' * e₃ + a * e₁ + b * e₂
  · show _ = r * r' * lineSin (g (g' t))
    linear_combination r' * e₄ + c * e₁ + d * e₂

/-- A lift of a matrix written differently. -/
theorem congr (h : IsMoebiusLift a b c d g) (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') : IsMoebiusLift a' b' c' d' g := by
  subst ha hb hc hd
  exact h

/-- A positive multiple of the matrix has the same lifts. -/
theorem smul (h : IsMoebiusLift a b c d g) {s : ℝ} (hs : 0 < s) :
    IsMoebiusLift (s * a) (s * b) (s * c) (s * d) g := by
  refine ⟨h.isCircleDiffeo, fun t => ?_⟩
  obtain ⟨r, hr, e₁, e₂⟩ := h.exists_scale t
  exact ⟨s * r, mul_pos hs hr, by linear_combination s * e₁, by linear_combination s * e₂⟩

/-- **A lift is determined by its value at one point.** -/
theorem eq_of_apply_eq (h : IsMoebiusLift a b c d g) (h' : IsMoebiusLift a b c d g') {p : ℝ}
    (hp : g p = g' p) : g = g' := by
  funext t
  obtain ⟨r, hr, e₁, e₂⟩ := h.exists_scale t
  obtain ⟨r', hr', e₁', e₂'⟩ := h'.exists_scale t
  obtain ⟨k, hk'⟩ := exists_sub_eq hr hr' (e₁.symm.trans e₁') (e₂.symm.trans e₂')
  -- and the images are less than a turn apart
  obtain ⟨m, hm₁, hm₂⟩ : ∃ m : ℤ, p + 4 * (m : ℝ) ≤ t ∧ t < p + 4 * (m : ℝ) + 4 :=
    ⟨⌊(t - p) / 4⌋, by linarith [Int.floor_le ((t - p) / 4)],
      by linarith [Int.lt_floor_add_one ((t - p) / 4)]⟩
  have key : ∀ {f : ℝ → ℝ}, IsCircleDiffeo f →
      f p + 4 * (m : ℝ) ≤ f t ∧ f t < f p + 4 * (m : ℝ) + 4 := fun {f} hf => by
    rw [← hf.map_add_int, ← hf.map_add_four]
    exact ⟨hf.strictMono.monotone hm₁, hf.strictMono hm₂⟩
  have h₁ := key h.isCircleDiffeo
  have h₂ := key h'.isCircleDiffeo
  rw [← hp] at h₂
  have hk0 : k = 0 := by
    have l₁ : (-1 : ℝ) < k := by linarith [h₁.1, h₂.2]
    have l₂ : (k : ℝ) < 1 := by linarith [h₁.2, h₂.1]
    have l₁' : -1 < k := by exact_mod_cast l₁
    have l₂' : k < 1 := by exact_mod_cast l₂
    omega
  rw [hk0, Int.cast_zero, mul_zero, sub_eq_zero] at hk'
  exact hk'

end IsMoebiusLift

/-- The vector of a point, as a complex number. -/
theorem exp_halfAngle (t : ℝ) :
    exp (((π / 4 * (t + 1) : ℝ) : ℂ) * I) = lineCos t + lineSin t * I := by
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  rfl

/-- **Every matrix of positive determinant has a lift**: a boost followed by a rotation. -/
theorem exists_isMoebiusLift {a b c d : ℝ} (h : 0 < a * d - b * c) :
    ∃ g, IsMoebiusLift a b c d g := by
  -- the matrix in the complex coordinate of the plane
  obtain ⟨α, hα⟩ : ∃ α : ℂ, α = ((a + d : ℝ) + (c - b : ℝ) * I) / 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℂ, β = ((a - d : ℝ) + (c + b : ℝ) * I) / 2 := ⟨_, rfl⟩
  have hαβ : ‖β‖ < ‖α‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    have hα' : ‖α‖ ^ 2 = ((a + d) ^ 2 + (c - b) ^ 2) / 4 := by
      rw [Complex.sq_norm, normSq_apply]
      simp [hα]
      ring
    have hβ' : ‖β‖ ^ 2 = ((a - d) ^ 2 + (c + b) ^ 2) / 4 := by
      rw [Complex.sq_norm, normSq_apply]
      simp [hβ]
      ring
    rw [hα', hβ']
    linarith
  have hα₀ : α ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hαβ)
  obtain ⟨w, hwα⟩ : ∃ w : ℂ, w = -(β / α) * circlePoint (-1) := ⟨_, rfl⟩
  have hw : ‖w‖ < 1 := by
    rw [hwα, norm_mul, norm_neg, norm_circlePoint, mul_one, norm_div,
      div_lt_one (norm_pos_iff.2 hα₀)]
    exact hαβ
  have hrot : IsCircleDiffeo fun t : ℝ => t + 4 / π * arg α :=
    ⟨contDiff_id.add contDiff_const, fun t => by simp, fun t => by ring⟩
  refine ⟨fun t => boost w t + 4 / π * arg α, hrot.comp (isCircleDiffeo_boost hw), fun t => ?_⟩
  obtain ⟨z, hz⟩ : ∃ z, z = 1 - w * circlePoint (-t) := ⟨_, rfl⟩
  have hz₀ : z ≠ 0 := fun h => by
    have := re_boostDenom_pos hw (-t)
    rw [← hz, h, zero_re] at this
    exact lt_irrefl _ this
  refine ⟨‖z‖ * ‖α‖, mul_pos (norm_pos_iff.2 hz₀) (norm_pos_iff.2 hα₀), ?_⟩
  -- the vector of the image
  have e₁ : ((‖z‖ * ‖α‖ : ℝ) : ℂ) *
      (lineCos (boost w t + 4 / π * arg α) + lineSin (boost w t + 4 / π * arg α) * I) =
        (lineCos t + lineSin t * I) * z * α := by
    have hangle : ((π / 4 * (boost w t + 4 / π * arg α + 1) : ℝ) : ℂ) * I =
        ((π / 4 * (t + 1) : ℝ) : ℂ) * I + arg z * I + arg α * I := by
      rw [← add_mul, ← add_mul]
      congr 1
      rw [boost, ← hz]
      push_cast
      field_simp
      ring
    rw [← exp_halfAngle, ← exp_halfAngle, hangle, Complex.exp_add, Complex.exp_add, ofReal_mul]
    linear_combination exp (((π / 4 * (t + 1) : ℝ) : ℂ) * I) * α * norm_mul_exp_arg_mul_I z +
      exp (((π / 4 * (t + 1) : ℝ) : ℂ) * I) * (‖z‖ * exp (arg z * I)) * norm_mul_exp_arg_mul_I α
  have e₂ : (lineCos t + lineSin t * I) * (circlePoint (-1) * circlePoint (-t)) =
      lineCos t - lineSin t * I := by
    have e : (lineCos t : ℂ) - lineSin t * I = exp (-(((π / 4 * (t + 1) : ℝ) : ℂ) * I)) := by
      rw [← neg_mul, ← ofReal_neg, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg,
        Real.sin_neg, ofReal_neg, neg_mul, ← sub_eq_add_neg]
      rfl
    rw [e, ← exp_halfAngle, ← circlePoint_add, circlePoint, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e₃ : (lineCos t + lineSin t * I) * z * α =
      ((a * lineCos t + b * lineSin t : ℝ) : ℂ) +
        ((c * lineCos t + d * lineSin t : ℝ) : ℂ) * I := by
    calc (lineCos t + lineSin t * I) * z * α = (lineCos t + lineSin t * I) * α + β *
          ((lineCos t + lineSin t * I) * (circlePoint (-1) * circlePoint (-t))) := by
          rw [hz, hwα]
          field_simp
          ring
      _ = _ := by
          rw [e₂, hα, hβ]
          push_cast
          linear_combination ((lineSin t : ℂ) * (c - b) - lineSin t * (c + b)) / 2 * I_sq
  rw [e₃] at e₁
  have h₁ := congrArg re e₁
  have h₂ := congrArg im e₁
  simp at h₁ h₂
  exact ⟨h₁.symm, h₂.symm⟩

/-- A lift moved by a turn is one of the negative matrix. -/
theorem IsMoebiusLift.add_four {a b c d : ℝ} {g : ℝ → ℝ} (hg : IsMoebiusLift a b c d g) :
    IsMoebiusLift (-a) (-b) (-c) (-d) fun t => g t + 4 := by
  have e : ∀ t, π / 4 * (t + 4 + 1) = π / 4 * (t + 1) + π := fun t => by ring
  have hrot : IsCircleDiffeo fun t : ℝ => t + 4 :=
    ⟨contDiff_id.add contDiff_const, fun t => by simp, fun t => rfl⟩
  refine ⟨hrot.comp hg.isCircleDiffeo, fun t => ?_⟩
  obtain ⟨r, hr, e₁, e₂⟩ := hg.exists_scale t
  refine ⟨r, hr, ?_, ?_⟩
  · rw [lineCos, lineCos, e, Real.cos_add_pi]
    change _ = r * -lineCos (g t)
    rw [mul_neg, ← e₁, lineCos]
    ring
  · rw [lineSin, lineSin, e, Real.sin_add_pi]
    change _ = r * -lineSin (g t)
    rw [mul_neg, ← e₂, lineSin]
    ring

/-- A lift moved by two turns is one. -/
theorem IsMoebiusLift.add_eight {a b c d : ℝ} {g : ℝ → ℝ} (hg : IsMoebiusLift a b c d g) (k : ℤ) :
    IsMoebiusLift a b c d fun t => g t + 8 * k := by
  have e : ∀ t, π / 4 * (t + 8 * k + 1) = π / 4 * (t + 1) + k * (2 * π) := fun t => by ring
  have hrot : IsCircleDiffeo fun t : ℝ => t + 8 * k :=
    ⟨contDiff_id.add contDiff_const, fun t => by simp, fun t => by ring⟩
  refine ⟨hrot.comp hg.isCircleDiffeo, fun t => ?_⟩
  obtain ⟨r, hr, e₁, e₂⟩ := hg.exists_scale t
  refine ⟨r, hr, e₁.trans ?_, e₂.trans ?_⟩
  · rw [lineCos, lineCos, e, Real.cos_add_int_mul_two_pi]
  · rw [lineSin, lineSin, e, Real.sin_add_int_mul_two_pi]

/-- The vector of a point and the point of the circle. -/
theorem coe_circleExp (t : ℝ) :
    (Circle.exp (π / 2 * t) : ℂ) = -I * (lineCos t + lineSin t * I) ^ 2 := by
  have h : exp (((π / 4 * (t + 1) : ℝ) : ℂ) * I) ^ 2 =
      exp (((π / 2 * t : ℝ) : ℂ) * I) * exp (π / 2 * I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← exp_halfAngle, h, Circle.coe_exp, exp_pi_div_two_mul_I]
  linear_combination exp (((π / 2 * t : ℝ) : ℂ) * I) * I_sq

/-- A lift moves the points of the circle by a Möbius transformation. -/
theorem IsMoebiusLift.circleExp_mul {a b c d : ℝ} {g : ℝ → ℝ} (hg : IsMoebiusLift a b c d g)
    {α β : ℂ} (h₁ : α + I * β = a + c * I) (h₂ : α - I * β = d - b * I) (t : ℝ) :
    Circle.exp (π / 2 * g t) * (conj β * Circle.exp (π / 2 * t) + conj α) =
      α * Circle.exp (π / 2 * t) + β := by
  obtain ⟨r, -, e₁, e₂⟩ := hg.exists_scale t
  have n : ∀ t : ℝ, (lineCos t + lineSin t * I) * (lineCos t - lineSin t * I : ℂ) = 1 := fun t => by
    have e : ((lineCos t ^ 2 + lineSin t ^ 2 : ℝ) : ℂ) = 1 := by
      rw [lineCos_sq_add_lineSin_sq, ofReal_one]
    push_cast at e
    linear_combination e - (lineSin t : ℂ) ^ 2 * I_sq
  have e₁' := congrArg ((↑) : ℝ → ℂ) e₁
  have e₂' := congrArg ((↑) : ℝ → ℂ) e₂
  push_cast at e₁' e₂'
  have h₁' := congrArg conj h₁
  have h₂' := congrArg conj h₂
  simp only [map_add, map_sub, map_mul, conj_I, conj_ofReal] at h₁' h₂'
  have r₁ : (r : ℂ) * (lineCos (g t) + lineSin (g t) * I) =
      α * (lineCos t + lineSin t * I) + I * β * (lineCos t - lineSin t * I) := by
    linear_combination -e₁' - I * e₂' - lineCos t * h₁ - lineSin t * I * h₂ + b * lineSin t * I_sq
  have r₂ : (r : ℂ) * (lineCos (g t) - lineSin (g t) * I) =
      conj α * (lineCos t - lineSin t * I) - I * conj β * (lineCos t + lineSin t * I) := by
    linear_combination -e₁' + I * e₂' - lineCos t * h₁' + lineSin t * I * h₂' +
      b * lineSin t * I_sq
  have n₁ := n t
  have n₂ := n (g t)
  rw [coe_circleExp, coe_circleExp]
  generalize (lineCos t + lineSin t * I : ℂ) = V at *
  generalize (lineCos t - lineSin t * I : ℂ) = V' at *
  generalize (lineCos (g t) + lineSin (g t) * I : ℂ) = W at *
  generalize (lineCos (g t) - lineSin (g t) * I : ℂ) = W' at *
  linear_combination (-I * r * V * W) * n₂ + W ^ 2 * I * V * r₂ + (W ^ 2 * I * conj α + β) * n₁ -
    I * V * r₁ - β * V * V' * I_sq

/-- **The universal cover of the Möbius group consists of the lifts of matrices.** -/
theorem mem_moebiusCover_iff {σ : ℝ ≃o ℝ} :
    σ ∈ moebiusCover ↔ ∃ a b c d, 0 < a * d - b * c ∧ IsMoebiusLift a b c d σ := by
  have hn : ∀ {a b c d : ℝ} {α β : ℂ}, α + I * β = a + c * I → α - I * β = d - b * I →
      ‖α‖ ^ 2 - ‖β‖ ^ 2 = a * d - b * c := fun {a b c d α β} h₁ h₂ => by
    have h := congrArg re h₁
    have h' := congrArg im h₁
    have k := congrArg re h₂
    have k' := congrArg im h₂
    simp at h h' k k'
    rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    rw [← h, ← h', ← k, show b = β.re - α.im by linarith]
    ring
  constructor
  · rintro ⟨α, β, hαβ, hσ⟩
    have h₁ : α + I * β = (α.re - β.im : ℝ) + (α.im + β.re : ℝ) * I := by
      apply Complex.ext <;> simp
      ring
    have h₂ : α - I * β = (α.re + β.im : ℝ) - (β.re - α.im : ℝ) * I := by
      apply Complex.ext <;> simp
    have hdet := hn h₁ h₂ ▸ sub_pos.2 (pow_lt_pow_left₀ hαβ (norm_nonneg _) two_ne_zero)
    obtain ⟨g, hg⟩ := exists_isMoebiusLift hdet
    -- the two lifts differ by a whole number of turns, which does not depend on the point
    have hk : ∀ t, ∃ k : ℤ, σ t = g t + 4 * k := fun t => by
      have hne : conj β * Circle.exp (π / 2 * t) + conj α ≠ 0 := fun h => by
        have h' := congrArg norm (eq_neg_of_add_eq_zero_left h)
        rw [norm_mul, Circle.norm_coe, mul_one, norm_neg, RCLike.norm_conj, RCLike.norm_conj] at h'
        exact hαβ.ne h'
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.ext
        (mul_right_cancel₀ hne ((hσ t).trans (hg.circleExp_mul h₁ h₂ t).symm)))
      refine ⟨k, ?_⟩
      have := Real.pi_pos
      field_simp at hk
      linarith
    have hc : ∀ t, (σ t - g t) / 4 = (σ 0 - g 0) / 4 := fun t =>
      isPreconnected_univ.constant_of_mapsTo
        Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.isDiscrete_range
        ((σ.continuous.sub hg.isCircleDiffeo.contDiff.continuous).div_const 4).continuousOn
        (fun t _ => by
          obtain ⟨k, hk⟩ := hk t
          exact ⟨k, by show (k : ℝ) = (σ t - g t) / 4; rw [hk]; ring⟩) (mem_univ t) (mem_univ 0)
    obtain ⟨k, hk₀⟩ := hk 0
    have e : ∀ t, σ t = g t + 4 * k := fun t => by linarith [hc t]
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact ⟨_, _, _, _, hdet, (show ⇑σ = fun t => g t + 8 * m from funext fun t => by
        rw [e]; push_cast; ring) ▸ hg.add_eight m⟩
    · exact ⟨_, _, _, _, lt_of_lt_of_eq hdet (by ring),
        (show ⇑σ = fun t => g t + 8 * m + 4 from funext fun t => by
          rw [e]; push_cast; ring) ▸ (hg.add_eight m).add_four⟩
  · rintro ⟨a, b, c, d, h, hσ⟩
    have h₁ : ((a + d : ℝ) + (c - b : ℝ) * I) / 2 + I * (((c + b : ℝ) - (a - d : ℝ) * I) / 2) =
        a + c * I := by
      push_cast
      linear_combination -((a - d) / 2 : ℂ) * I_sq
    have h₂ : ((a + d : ℝ) + (c - b : ℝ) * I) / 2 - I * (((c + b : ℝ) - (a - d : ℝ) * I) / 2) =
        d - b * I := by
      push_cast
      linear_combination ((a - d) / 2 : ℂ) * I_sq
    exact ⟨_, _, lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (sub_pos.1 ((hn h₁ h₂).symm ▸ h)),
      hσ.circleExp_mul h₁ h₂⟩

/-- Rotations belong to the universal cover of the Möbius group. -/
theorem addRight_mem_moebiusCover (s : ℝ) : OrderIso.addRight s ∈ moebiusCover := by
  refine ⟨Circle.exp (π / 4 * s), 0, by simp, fun t => ?_⟩
  have e : Circle.exp (π / 2 * OrderIso.addRight s t) =
      Circle.exp (π / 2 * t) * (Circle.exp (π / 4 * s) * Circle.exp (π / 4 * s)) := by
    rw [← Circle.exp_add, ← Circle.exp_add]
    congr 1
    show π / 2 * (t + s) = _
    ring
  rw [e, ← Circle.coe_inv_eq_conj]
  push_cast
  field_simp
  simp

/-- A lift of the transformation of a matrix, as an element of the group. -/
theorem IsMoebiusLift.exists_eq {a b c d : ℝ} {g : ℝ → ℝ} (h : 0 < a * d - b * c)
    (hg : IsMoebiusLift a b c d g) : ∃ σ : moebiusCover, ⇑σ.1 = g := by
  obtain ⟨Ψ, -, -, hr⟩ := hg.isCircleDiffeo.exists_inverse
  exact ⟨⟨hg.isCircleDiffeo.strictMono.orderIsoOfRightInverse g Ψ hr,
    mem_moebiusCover_iff.2 ⟨a, b, c, d, h, hg⟩⟩, rfl⟩

theorem lineCos_neg_one : lineCos (-1) = 1 := by simp [lineCos]

theorem lineSin_neg_one : lineSin (-1) = 0 := by simp [lineSin]

/-- A triangular matrix has a lift that fixes the point `-1`. -/
theorem exists_triangularLift {s : ℝ} (hs : 0 < s) (a : ℝ) :
    ∃ σ : moebiusCover, IsMoebiusLift s a 0 1 σ.1 ∧ σ.1 (-1) = -1 := by
  have hd : 0 < s * 1 - a * 0 := by simpa using hs
  obtain ⟨g, hg⟩ := exists_isMoebiusLift hd
  obtain ⟨r, hr, e₁, e₂⟩ := hg.exists_scale (-1)
  rw [lineCos_neg_one, lineSin_neg_one] at e₁ e₂
  obtain ⟨k, hk⟩ := exists_sub_eq (x := g (-1)) (y := -1) hr hs
    (by rw [← e₁, lineCos_neg_one]; ring) (by rw [← e₂, lineSin_neg_one]; ring)
  have hk' : g (-1) = -1 + 8 * k := by linarith
  obtain ⟨σ, hσ⟩ := (hg.add_eight (-k)).exists_eq hd
  exact ⟨σ, hσ ▸ hg.add_eight (-k), (congrFun hσ _).trans (by rw [hk']; push_cast; ring)⟩

end FieldTheoryResults.ConformalNets
