import Canon.Lemmas.Disproofs.FactorizationHomology.Trochoid
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# A retraction of the complement of the trochoid

The trochoid is the zero set of a function with values in the plane.  Outside a compact set this
function is homotopic, without zeros, to the coordinate `(y, z)` of the solid torus.  So there is a
map that carries the complement of the trochoid to the complement of the core of the solid torus
and is the identity outside a compact set.

## Main definitions

* `Disproofs.Trochoid.field`: the function with values in the plane.

## Main results

* `Disproofs.Trochoid.exists_retraction`: the map.
-/

open Set Real

namespace Disproofs.Trochoid

/-- A function that is one on `[-3, 3]` and zero outside `[-4, 4]`. -/
noncomputable def cutoff (z : ℝ) : ℝ :=
  max 0 (min 1 (4 - |z|))

/-- The point `exp (2 π i x)` of the unit circle. -/
noncomputable def turn (x : AddCircle (30 : ℝ)) : ℂ :=
  (AddCircle.toCircle x : ℂ) ^ 30

/-- A function with values in the plane whose zero set is the trochoid. -/
noncomputable def field (p : SolidTorus) : ℝ × ℝ :=
  let φ := arccos (-p.1.1) - 2 * π * (cutoff p.1.2 * √(1 - p.1.1 ^ 2))
  (p.1.1 + cos (arccos (-p.1.1)) + cutoff p.1.2 * ((turn p.2).re * cosh (height p.1.1)) -
      cos φ * cosh p.1.2,
    cutoff p.1.2 * ((turn p.2).im * sinh (height p.1.1)) + sin φ * sinh p.1.2)

/-- The function with values in the plane is continuous. -/
theorem continuous_field : Continuous field := by
  unfold field turn cutoff height
  fun_prop

/-- The value of `turn` at the class of a real number. -/
theorem turn_coe (x : ℝ) : turn x = Complex.exp ((2 * π * x : ℝ) * Complex.I) := by
  rw [turn, AddCircle.toCircle_apply_mk, Circle.coe_exp, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Equal complex cosines with the real and the imaginary parts written out. -/
theorem cos_sub_mul_I_eq {a b g z : ℝ} (h₁ : cos a * cosh g = cos b * cosh z)
    (h₂ : sin a * sinh g = -(sin b * sinh z)) :
    Complex.cos (a - g * Complex.I) = Complex.cos (b + z * Complex.I) := by
  rw [Complex.cos_sub, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I, Complex.cos_mul_I,
    Complex.sin_mul_I]
  norm_cast
  rw [← mul_assoc, ← mul_assoc]
  norm_cast
  rw [h₁, h₂]
  push_cast
  ring

/-- The second row of points of the trochoid has a height of at most one. -/
theorem abs_height_le_one (y : ℝ) : |height y| ≤ 1 := by
  rw [height, abs_neg, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  rcases le_total |y| 1 with h | h
  · exact mul_le_one₀ h (sqrt_nonneg _) (sqrt_le_one.2 (by nlinarith [sq_nonneg y]))
  · rw [sqrt_eq_zero'.2 (by nlinarith [sq_abs y]), mul_zero]
    exact zero_le_one

/-- The zeros of the function with `|y| ≤ 1` lie on the trochoid. -/
theorem mem_knot_of_field_eq_zero {x y z : ℝ} (hy : |y| ≤ 1)
    (h : field ((y, z), (x : AddCircle (30 : ℝ))) = 0) :
    (((y, z), (x : AddCircle (30 : ℝ))) : SolidTorus) ∈ knot := by
  have hc : cos (arccos (-y)) = -y :=
    cos_arccos (by linarith [le_of_abs_le hy]) (by linarith [neg_le_of_abs_le hy])
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  simp only [hc, turn_coe, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h₁ h₂
  set φ := arccos (-y) - 2 * π * (cutoff z * √(1 - y ^ 2)) with hφ
  rcases le_or_gt |z| 3 with hz | hz
  · have hκ : cutoff z = 1 := by
      rw [cutoff, min_eq_left (by linarith), max_eq_right zero_le_one]
    have hφ' : φ = 2 * π * shift y := by
      rw [hφ, hκ, shift]
      field_simp
    rw [hκ, hφ'] at h₁ h₂
    have key := cos_sub_mul_I_eq (a := 2 * π * x) (b := 2 * π * shift y) (g := height y) (z := z)
      (by linarith) (by linarith)
    refine mk_mem_knot_iff.2 ⟨hy, ?_⟩
    have hπ : 2 * π ≠ 0 := by positivity
    obtain ⟨k, hk | hk⟩ := Complex.cos_eq_cos_iff.1 key
    · have h₃ : 2 * π * shift y = 2 * k * π + 2 * π * x := by simpa using congrArg Complex.re hk
      have h₄ : z = -height y := by simpa using congrArg Complex.im hk
      refine ⟨-k, .inl ⟨mul_left_cancel₀ hπ ?_, h₄⟩⟩
      push_cast
      linarith
    · have h₃ : 2 * π * shift y = 2 * k * π - 2 * π * x := by simpa using congrArg Complex.re hk
      have h₄ : z = height y := by simpa using congrArg Complex.im hk
      exact ⟨k, .inr ⟨mul_left_cancel₀ hπ (by linarith), h₄⟩⟩
  · exfalso
    have hz' : 9 < sinh z ^ 2 := by
      have := self_le_sinh_iff.2 (abs_nonneg z)
      rw [← abs_sinh] at this
      nlinarith [sq_abs (sinh z)]
    have hg : cosh (height y) < 3 := by
      refine (cosh_le_exp_half_sq _).trans_lt (lt_of_le_of_lt (exp_le_exp.2 ?_) exp_one_lt_three)
      nlinarith [sq_abs (height y), abs_height_le_one y, abs_nonneg (height y)]
    have e₁ : cos φ * cosh z = cutoff z * (cos (2 * π * x) * cosh (height y)) := by linarith
    have e₂ : sin φ * sinh z = -(cutoff z * (sin (2 * π * x) * sinh (height y))) := by linarith
    have e₃ : (cos φ * cosh z) ^ 2 + (sin φ * sinh z) ^ 2 = cos φ ^ 2 + sinh z ^ 2 := by
      rw [mul_pow, mul_pow, cosh_sq, sin_sq]
      ring
    have e₄ : (cos (2 * π * x) * cosh (height y)) ^ 2 + (sin (2 * π * x) * sinh (height y)) ^ 2 =
        cosh (height y) ^ 2 - sin (2 * π * x) ^ 2 := by
      rw [mul_pow, mul_pow, sinh_sq, cos_sq']
      ring
    have hκ : cutoff z ^ 2 ≤ 1 :=
      pow_le_one₀ (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))
    rw [e₁, e₂, neg_sq, mul_pow, mul_pow (cutoff z), ← mul_add, e₄] at e₃
    nlinarith [sq_nonneg (cos φ), sq_nonneg (sin (2 * π * x)), one_le_cosh (height y),
      sq_nonneg (cutoff z)]

/-- The function with values in the plane on the slices with `1 < |y|`. -/
theorem mul_fst_field_pos {y : ℝ} (hy : 1 < |y|) (z : ℝ) (x : AddCircle (30 : ℝ)) :
    0 < y * (field ((y, z), x)).1 ∧ (field ((y, z), x)).2 = 0 := by
  have hs : √(1 - y ^ 2) = 0 := sqrt_eq_zero'.2 (by nlinarith [sq_abs y])
  have hg : height y = 0 := by rw [height, hs, mul_zero, neg_zero]
  have hre : |cutoff z * (turn x).re| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ cutoff z from le_max_left _ _)]
    refine mul_le_one₀ (max_le zero_le_one (min_le_left _ _)) (abs_nonneg _) ?_
    exact (Complex.abs_re_le_norm _).trans (by rw [turn, norm_pow, Circle.norm_coe, one_pow])
  obtain ⟨h₁, h₂⟩ := abs_le.1 hre
  have hz := one_le_cosh z
  simp only [field, hs, hg, mul_zero, sub_zero, cosh_zero, sinh_zero, mul_one, zero_add]
  rcases lt_abs.1 hy with h | h
  · rw [arccos_of_le_neg_one (by linarith), cos_pi, sin_pi, zero_mul]
    exact ⟨mul_pos (by linarith) (by linarith), rfl⟩
  · rw [arccos_of_one_le (by linarith), cos_zero, sin_zero, zero_mul]
    exact ⟨mul_pos_of_neg_of_neg (by linarith) (by linarith), rfl⟩

/-- The function with values in the plane does not point to the origin far from the core. -/
theorem field_pos {p : SolidTorus} (hp : 4 ≤ ‖p.1‖) :
    0 < p.1.1 * (field p).1 + p.1.2 * (field p).2 := by
  obtain ⟨⟨y, z⟩, x⟩ := p
  rcases le_or_gt |y| 1 with hy | hy
  · have hz : 4 ≤ |z| := by
      rcases le_max_iff.1 (hp : 4 ≤ max ‖y‖ ‖z‖) with h | h
      · exact absurd (h.trans hy) (by norm_num)
      · exact h
    have hκ : cutoff z = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    have hc : cos (arccos (-y)) = -y :=
      cos_arccos (by linarith [le_of_abs_le hy]) (by linarith [neg_le_of_abs_le hy])
    have hs : sin (arccos (-y)) = √(1 - y ^ 2) := by rw [sin_arccos, neg_sq]
    have hzs : 0 < z * sinh z := by
      rcases lt_abs.1 (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hz) with h | h
      · exact mul_pos h (sinh_pos_iff.2 h)
      · exact mul_pos_of_neg_of_neg (neg_pos.1 h) (sinh_neg_iff.2 (neg_pos.1 h))
    have key : 0 < y ^ 2 * cosh z + √(1 - y ^ 2) * (z * sinh z) := by
      rcases eq_or_ne y 0 with rfl | h
      · simpa using hzs
      · exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (cosh_pos z))
          (mul_nonneg (sqrt_nonneg _) hzs.le)
    simp only [field, hκ, zero_mul, mul_zero, sub_zero, zero_add, add_zero, hc, hs]
    linarith
  · obtain ⟨h₁, h₂⟩ := mul_fst_field_pos hy z x
    simpa [h₂] using h₁

/-- **The retraction.**  A map of the solid torus to itself carries the complement of the trochoid
to the complement of the core and is the identity outside a compact set. -/
theorem exists_retraction : ∃ (r : SolidTorus → SolidTorus) (Q : Set SolidTorus), Continuous r ∧
    MapsTo r knotᶜ ({0} ×ˢ univ)ᶜ ∧ IsCompact Q ∧ EqOn r id Qᶜ := by
  let χ (p : SolidTorus) : ℝ := max 0 (min 1 (‖p.1‖ - 4))
  have hχ : Continuous χ := by fun_prop
  have hfield := continuous_field
  refine ⟨fun p => ((1 - χ p) • field p + χ p • p.1, p.2), Metric.closedBall 0 5 ×ˢ univ,
    by fun_prop, fun p => mt fun hp => ?_, (isCompact_closedBall _ _).prod isCompact_univ,
    fun p hp => ?_⟩
  · replace hp := hp.1
    obtain ⟨⟨y, z⟩, x⟩ := p
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
    rcases le_total ‖(y, z)‖ 4 with h | h
    · have h₀ : χ ((y, z), x) = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      have hF : field ((y, z), x) = 0 := by simpa [h₀] using hp
      rcases le_or_gt |y| 1 with hy | hy
      · exact mem_knot_of_field_eq_zero hy hF
      · exact absurd (mul_fst_field_pos hy z x).1 (by simp [hF])
    · have h₁ : χ ((y, z), x) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have h₀ : 0 ≤ χ ((y, z), x) := le_max_left _ _
      have hF := field_pos (p := ((y, z), (x : AddCircle (30 : ℝ)))) h
      obtain ⟨h₂, h₃⟩ := Prod.mk.inj hp
      set c := χ ((y, z), (x : AddCircle (30 : ℝ)))
      set F := field ((y, z), (x : AddCircle (30 : ℝ)))
      change (1 - c) * F.1 + c * y = 0 at h₂
      change (1 - c) * F.2 + c * z = 0 at h₃
      change 0 < y * F.1 + z * F.2 at hF
      have key : (1 - c) * (y * F.1 + z * F.2) + c * (y ^ 2 + z ^ 2) = 0 := by
        linear_combination y * h₂ + z * h₃
      have hw : 0 < y ^ 2 + z ^ 2 := by
        by_contra! hw
        have hy : y = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
        have hz : z = 0 := by nlinarith [sq_nonneg y, sq_nonneg z]
        simp [hy, hz] at hF
      rcases h₀.eq_or_lt with h₀ | h₀
      · rw [← h₀] at key
        linarith
      · linarith [mul_pos h₀ hw, mul_nonneg (sub_nonneg.2 h₁) hF.le]
  · have h : 5 < ‖p.1‖ := by simpa using hp
    have h₁ : χ p = 1 := by
      change max 0 (min 1 (‖p.1‖ - 4)) = 1
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    simp [h₁]

end Disproofs.Trochoid

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
