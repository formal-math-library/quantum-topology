import Canon.Lemmas.Complex.DiscMoebiusValues
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The Möbius transformations of the unit disc as maps

For `‖a‖ < 1` and `‖c‖ = 1` the Möbius transformation `w ↦ (c w + a) / (1 + ā c w)` maps the
closed unit disc bijectively onto itself, the open disc onto the open disc and the unit circle
onto the unit circle; it is continuous on the closed disc and complex differentiable inside, and
its inverse is the transformation with `-c̄ a`, `c̄` in place of `a`, `c`.  Two distinct points of
the unit circle can be moved to `1` and `-1` by a rotation followed by such a transformation.
-/

open Set Metric
open scoped ComplexConjugate

namespace Complex

/-- The Möbius transformation `w ↦ (c w + a) / (1 + ā c w)`. -/
noncomputable def discMoebius (a c w : ℂ) : ℂ := (c * w + a) / (1 + conj a * c * w)

/-- The denominator of a Möbius transformation of the disc does not vanish on the closed disc. -/
theorem one_add_conj_mul_mul_ne_zero_of_le {a c w : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1)
    (hw : ‖w‖ ≤ 1) : 1 + conj a * c * w ≠ 0 := by
  have h := one_add_conj_mul_ne_zero (w := c * w) ha (by rw [norm_mul, hc, one_mul]; exact hw)
  rwa [← mul_assoc] at h

/-- For `‖c‖ = 1`, `|c w + a|² - |1 + ā c w|² = (|w|² - 1) (1 - |a|²)`. -/
theorem norm_sq_sub_norm_sq_discMoebius {a c : ℂ} (hc : ‖c‖ = 1) (w : ℂ) :
    ‖c * w + a‖ ^ 2 - ‖1 + conj a * c * w‖ ^ 2 = (‖w‖ ^ 2 - 1) * (1 - ‖a‖ ^ 2) := by
  have hcw : ‖c * w‖ ^ 2 = ‖w‖ ^ 2 := by rw [norm_mul, hc, one_mul]
  rw [mul_assoc, ← hcw]
  generalize c * w = u
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im]
  ring

/-- A Möbius transformation of the disc maps the closed unit disc into itself. -/
theorem norm_discMoebius_le_one {a c w : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (hw : ‖w‖ ≤ 1) :
    ‖discMoebius a c w‖ ≤ 1 := by
  have hden := one_add_conj_mul_mul_ne_zero_of_le ha hc hw
  have h := norm_sq_sub_norm_sq_discMoebius (a := a) hc w
  have h1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  have h2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [discMoebius, norm_div, div_le_one (norm_pos_iff.2 hden)]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  nlinarith [mul_nonneg (sub_nonneg.2 h1) h2.le]

/-- A Möbius transformation of the disc maps the open unit disc into itself. -/
theorem norm_discMoebius_lt_one {a c w : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (hw : ‖w‖ < 1) :
    ‖discMoebius a c w‖ < 1 := by
  have hden := one_add_conj_mul_mul_ne_zero_of_le ha hc hw.le
  have h := norm_sq_sub_norm_sq_discMoebius (a := a) hc w
  have h1 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
  have h2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [discMoebius, norm_div, div_lt_one (norm_pos_iff.2 hden)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  nlinarith [mul_pos (sub_pos.2 h1) h2]

/-- A Möbius transformation of the disc maps the unit circle into itself. -/
theorem norm_discMoebius_eq_one {a c w : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (hw : ‖w‖ = 1) :
    ‖discMoebius a c w‖ = 1 := by
  have hden := one_add_conj_mul_mul_ne_zero_of_le ha hc hw.le
  have h := norm_sq_sub_norm_sq_discMoebius (a := a) hc w
  rw [hw] at h
  rw [discMoebius, norm_div, div_eq_one_iff_eq (norm_pos_iff.2 hden).ne']
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  linarith

/-- The parameters `-c̄ a`, `c̄` of the inverse transformation satisfy the same bounds. -/
theorem norm_neg_conj_mul_lt_one {a c : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) :
    ‖-(conj c * a)‖ < 1 ∧ ‖conj c‖ = 1 := by
  rw [norm_neg, norm_mul, RCLike.norm_conj, hc, one_mul]
  exact ⟨ha, rfl⟩

/-- The transformation with `-c̄ a`, `c̄` undoes the transformation with `a`, `c` on the closed
unit disc. -/
theorem discMoebius_inv_apply {a c w : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (hw : ‖w‖ ≤ 1) :
    discMoebius (-(conj c * a)) (conj c) (discMoebius a c w) = w := by
  have hden := one_add_conj_mul_mul_ne_zero_of_le ha hc hw
  have haa : 1 - conj a * a ≠ 0 := one_sub_conj_mul_ne_zero ha ha.le
  have hcc : conj c * c = 1 := by
    rw [Complex.conj_mul', hc]; norm_num
  have hm : discMoebius a c w * (1 + conj a * c * w) = c * w + a := div_mul_cancel₀ _ hden
  have h1 : discMoebius a c w - a = c * w * (1 - conj a * a) / (1 + conj a * c * w) := by
    rw [eq_div_iff hden]; linear_combination hm
  have h2 : 1 - conj a * discMoebius a c w = (1 - conj a * a) / (1 + conj a * c * w) := by
    rw [eq_div_iff hden]; linear_combination (-(conj a)) * hm
  have hout : ∀ v, discMoebius (-(conj c * a)) (conj c) v =
      (conj c * v + -(conj c * a)) / (1 + conj (-(conj c * a)) * conj c * v) := fun _ => rfl
  have e1 : conj c * discMoebius a c w + -(conj c * a) = conj c * (discMoebius a c w - a) := by
    ring
  have e2 : 1 + conj (-(conj c * a)) * conj c * discMoebius a c w =
      1 - conj a * discMoebius a c w := by
    simp only [map_neg, map_mul, conj_conj]
    linear_combination (-(conj a) * discMoebius a c w) * hcc
  rw [hout, e1, e2, h1, h2, mul_div_assoc', div_div_div_cancel_right₀ hden, div_eq_iff haa]
  linear_combination (w * (1 - conj a * a)) * hcc

/-- The transformation with `a`, `c` undoes the transformation with `-c̄ a`, `c̄` on the closed
unit disc. -/
theorem discMoebius_apply_inv {a c w : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (hw : ‖w‖ ≤ 1) :
    discMoebius a c (discMoebius (-(conj c * a)) (conj c) w) = w := by
  have hcc : c * conj c = 1 := by
    rw [Complex.mul_conj', hc]; norm_num
  have h := discMoebius_inv_apply (norm_neg_conj_mul_lt_one ha hc).1
    (norm_neg_conj_mul_lt_one ha hc).2 hw
  have e : -(conj (conj c) * -(conj c * a)) = a := by
    rw [conj_conj]; linear_combination a * hcc
  rwa [e, conj_conj] at h

/-- A Möbius transformation of the disc maps the closed unit disc bijectively onto itself. -/
theorem bijOn_discMoebius_closedBall {a c : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) :
    BijOn (discMoebius a c) (closedBall 0 1) (closedBall 0 1) := by
  have hinv : InvOn (discMoebius (-(conj c * a)) (conj c)) (discMoebius a c) (closedBall 0 1)
      (closedBall 0 1) :=
    ⟨fun w hw => discMoebius_inv_apply ha hc (mem_closedBall_zero_iff.1 hw),
      fun w hw => discMoebius_apply_inv ha hc (mem_closedBall_zero_iff.1 hw)⟩
  exact hinv.bijOn
    (fun w hw => mem_closedBall_zero_iff.2 (norm_discMoebius_le_one ha hc
      (mem_closedBall_zero_iff.1 hw)))
    (fun w hw => mem_closedBall_zero_iff.2 (norm_discMoebius_le_one
      (norm_neg_conj_mul_lt_one ha hc).1 (norm_neg_conj_mul_lt_one ha hc).2
      (mem_closedBall_zero_iff.1 hw)))

/-- A Möbius transformation of the disc maps the open unit disc bijectively onto itself. -/
theorem bijOn_discMoebius_ball {a c : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) :
    BijOn (discMoebius a c) (ball 0 1) (ball 0 1) := by
  have hinv : InvOn (discMoebius (-(conj c * a)) (conj c)) (discMoebius a c) (ball 0 1)
      (ball 0 1) :=
    ⟨fun w hw => discMoebius_inv_apply ha hc (mem_ball_zero_iff.1 hw).le,
      fun w hw => discMoebius_apply_inv ha hc (mem_ball_zero_iff.1 hw).le⟩
  exact hinv.bijOn
    (fun w hw => mem_ball_zero_iff.2 (norm_discMoebius_lt_one ha hc (mem_ball_zero_iff.1 hw)))
    (fun w hw => mem_ball_zero_iff.2 (norm_discMoebius_lt_one
      (norm_neg_conj_mul_lt_one ha hc).1 (norm_neg_conj_mul_lt_one ha hc).2
      (mem_ball_zero_iff.1 hw)))

/-- A Möbius transformation of the disc is continuous on the closed unit disc. -/
theorem continuousOn_discMoebius {a c : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) :
    ContinuousOn (discMoebius a c) (closedBall 0 1) :=
  ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw =>
    one_add_conj_mul_mul_ne_zero_of_le ha hc (mem_closedBall_zero_iff.1 hw)

/-- A Möbius transformation of the disc is complex differentiable on the open unit disc. -/
theorem differentiableOn_discMoebius {a c : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) :
    DifferentiableOn ℂ (discMoebius a c) (ball 0 1) :=
  DifferentiableOn.div (by fun_prop) (by fun_prop) fun w hw =>
    one_add_conj_mul_mul_ne_zero_of_le ha hc (mem_ball_zero_iff.1 hw).le

/-- A Möbius transformation of the disc, as a homeomorphism of the unit circle. -/
noncomputable def discMoebiusCircle (a c : ℂ) (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) : Circle ≃ₜ Circle where
  toFun ζ := ⟨discMoebius a c ζ, mem_sphere_zero_iff_norm.2
    (norm_discMoebius_eq_one ha hc ζ.norm_coe)⟩
  invFun ζ := ⟨discMoebius (-(conj c * a)) (conj c) ζ, mem_sphere_zero_iff_norm.2
    (norm_discMoebius_eq_one (norm_neg_conj_mul_lt_one ha hc).1 (norm_neg_conj_mul_lt_one ha hc).2
      ζ.norm_coe)⟩
  left_inv ζ := Circle.ext (discMoebius_inv_apply ha hc ζ.norm_coe.le)
  right_inv ζ := Circle.ext (discMoebius_apply_inv ha hc ζ.norm_coe.le)
  continuous_toFun := Continuous.subtype_mk
    (Continuous.div (by fun_prop) (by fun_prop) fun ζ : Circle =>
      one_add_conj_mul_mul_ne_zero_of_le ha hc ζ.norm_coe.le) _
  continuous_invFun := Continuous.subtype_mk
    (Continuous.div (by fun_prop) (by fun_prop) fun ζ : Circle =>
      one_add_conj_mul_mul_ne_zero_of_le (norm_neg_conj_mul_lt_one ha hc).1
        (norm_neg_conj_mul_lt_one ha hc).2 ζ.norm_coe.le) _

/-- The homeomorphism of the unit circle is the Möbius transformation. -/
theorem coe_discMoebiusCircle (a c : ℂ) (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (ζ : Circle) :
    (discMoebiusCircle a c ha hc ζ : ℂ) = discMoebius a c ζ := rfl

/-- A point `ζ ≠ 1` of the unit circle is moved to `-1` by a Möbius transformation of the disc
that fixes `1` (a parabolic one). -/
theorem exists_discMoebius_one_neg_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) (hne : ζ ≠ 1) :
    ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧ discMoebius a c 1 = 1 ∧ discMoebius a c ζ = -1 := by
  have hxy : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
    have h := Complex.sq_norm ζ
    rw [hζ, normSq_apply] at h
    linarith
  have hx : 1 - ζ.re ≠ 0 := by
    intro h
    have hre : ζ.re = 1 := by linarith
    have him : ζ.im = 0 := by
      rw [hre] at hxy
      nlinarith
    exact hne (Complex.ext hre him)
  set β : ℝ := ζ.im / (1 - ζ.re) with hβ
  have key : I * (ζ + 1) = (β : ℂ) * (ζ - 1) := by
    apply Complex.ext
    · simp only [mul_re, I_re, I_im, add_re, add_im, one_re, one_im, ofReal_re, ofReal_im,
        sub_re, sub_im]
      rw [hβ]
      field_simp
      ring
    · simp only [mul_im, I_re, I_im, add_re, add_im, one_re, one_im, ofReal_re, ofReal_im,
        sub_re, sub_im]
      rw [hβ]
      field_simp
      nlinarith
  have hD : (2 * I + (β : ℂ)) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  have hD' : ((β : ℂ) - 2 * I) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp at this
  have hca : conj ((β : ℂ) / (2 * I + β)) = β / (β - 2 * I) := by
    rw [map_div₀, map_add, map_mul, conj_ofReal, conj_I, map_ofNat]
    congr 1
    ring
  have hprod : conj ((β : ℂ) / (2 * I + β)) * ((2 * I - β) / (2 * I + β)) =
      -((β : ℂ) / (2 * I + β)) := by
    rw [hca]
    field_simp
    ring
  have hN : normSq (2 * I + (β : ℂ)) = β * β + 4 := by
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      re_ofNat, im_ofNat]
    ring
  have hN' : normSq (2 * I - (β : ℂ)) = β * β + 4 := by
    simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      re_ofNat, im_ofNat]
    ring
  have hna : ‖(β : ℂ) / (2 * I + β)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hD)]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [Complex.sq_norm, Complex.sq_norm, hN, normSq_ofReal]
    linarith
  have hnc : ‖(2 * I - (β : ℂ)) / (2 * I + β)‖ = 1 := by
    rw [norm_div, div_eq_one_iff_eq (norm_pos_iff.2 hD).ne']
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [Complex.sq_norm, Complex.sq_norm, hN, hN']
  refine ⟨(β : ℂ) / (2 * I + β), (2 * I - β) / (2 * I + β), hna, hnc, ?_, ?_⟩
  · have hden := one_add_conj_mul_mul_ne_zero_of_le hna hnc (w := 1) (by simp)
    rw [discMoebius, div_eq_iff hden, hprod]
    field_simp
    ring
  · have hden := one_add_conj_mul_mul_ne_zero_of_le hna hnc hζ.le
    rw [discMoebius, div_eq_iff hden, hprod]
    field_simp
    linear_combination (2 : ℂ) * key

/-- Rotating the argument is the same as multiplying the parameter `c`. -/
theorem discMoebius_mul_right (a c u w : ℂ) :
    discMoebius a (c * u) w = discMoebius a c (u * w) := by
  simp only [discMoebius, mul_assoc]

/-- Two distinct points of the unit circle are moved to `1` and `-1` by a Möbius transformation
of the disc: a rotation followed by a parabolic transformation. -/
theorem exists_discMoebius_pair {z₀ z₁ : ℂ} (h₀ : ‖z₀‖ = 1) (h₁ : ‖z₁‖ = 1) (hne : z₀ ≠ z₁) :
    ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧ discMoebius a c z₀ = 1 ∧ discMoebius a c z₁ = -1 := by
  have hz₀ : z₀ ≠ 0 := fun h => by
    rw [h, norm_zero] at h₀
    exact zero_ne_one h₀
  obtain ⟨a, c, ha, hc, e₀, e₁⟩ := exists_discMoebius_one_neg_one (ζ := z₀⁻¹ * z₁)
    (by rw [norm_mul, norm_inv, h₀, h₁, inv_one, one_mul])
    (fun h => hne ((inv_mul_eq_one₀ hz₀).1 h))
  refine ⟨a, c * z₀⁻¹, ha, by rw [norm_mul, norm_inv, hc, h₀, inv_one, one_mul], ?_, ?_⟩
  · rw [discMoebius_mul_right, inv_mul_cancel₀ hz₀]
    exact e₀
  · rw [discMoebius_mul_right]
    exact e₁

end Complex
