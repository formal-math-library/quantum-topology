import Canon.Lemmas.Braid.Homological.PairOrder
import Canon.Lemmas.Braid.Homological.TorusTwist

/-!
# A torus in the cover of the Lawrence–Krammer representation

For the disc with the four standard punctures `-3 / 5`, `-1 / 5`, `1 / 5`, `3 / 5` this file
builds a torus in the cover `Braid.LKCover` and shows that its class in the second singular
homology of the cover is not zero and is moved by the half twist `σ_0` and by the covering
transformation `t`.

The curve `X a = -3 / 5 + (2 / 5) ā / (ā - 5 a + 49 / 10)`, `|a| = 1`, is a figure eight in the
left half of the disc: `X a + 3 / 5` is `a⁻¹` and `X a + 1 / 5` is `a` times a quotient of two
numbers in the right half plane, so `X` runs once clockwise around `-3 / 5` and once
counterclockwise around `-1 / 5`.  In the torus of configurations `(a, b) ↦ {X a, -X b}` the
two points stay in opposite half planes, and both functions of the cover have explicit
continuous logarithms along it, so it lifts to the cover.

## Main definitions and results

* `Braid.FigureEight.curve`: the figure-eight curve; `Braid.FigureEight.norm_curve_add_le`,
  `Braid.FigureEight.le_norm_neg_curve_add`: it lies in the closed disc of radius `1 / 4` about
  `-2 / 5`, and its mirror image stays at distance at least `1 / 2` from this point.
* `Braid.FigureEight.torus`: the torus in the cover, above `Braid.FigureEight.config`.
* `Braid.FigureEight.turns_curve_zero` and the seven lemmas after it: the numbers of turns of
  the curve and of its mirror image about the four punctures.
* `Braid.nontrivial_homologyTwo_standardPunctures_four`: the second homology of the cover is
  not zero.
* `Braid.exists_homologyTwo_map_ne_of_halfTwist_four`: every continuous self-map of the cover
  above the half twist `σ_0` moves a class of the second homology.
* `Braid.exists_homologyTwo_map_deck_t_ne_four`: the covering transformation `t` moves a class
  of the second homology.
-/

open CategoryTheory ComplexConjugate

namespace Braid

namespace FigureEight

/-- The denominator `ā - 5 a + 49 / 10` of the figure-eight curve; its real part is positive on
the unit circle. -/
noncomputable def den (a : Circle) : ℂ :=
  conj (a : ℂ) - 5 * (a : ℂ) + 49 / 10

/-- The figure-eight curve `a ↦ -3 / 5 + (2 / 5) ā / (ā - 5 a + 49 / 10)`, `|a| = 1`: a closed
curve in the left half of the unit disc that runs once clockwise around `-3 / 5` and once
counterclockwise around `-1 / 5`. -/
noncomputable def curve (a : Circle) : ℂ :=
  -3 / 5 + 2 / 5 * conj (a : ℂ) / den a

theorem sq_add_sq (a : Circle) : (a : ℂ).re * (a : ℂ).re + (a : ℂ).im * (a : ℂ).im = 1 := by
  have h := Circle.normSq_coe a
  rwa [Complex.normSq_apply] at h

theorem den_re (a : Circle) : (den a).re = 49 / 10 - 4 * (a : ℂ).re := by
  simp [den]
  ring

theorem den_im (a : Circle) : (den a).im = -6 * (a : ℂ).im := by
  simp [den]
  ring

theorem re_le_one (a : Circle) : (a : ℂ).re ≤ 1 := by
  nlinarith [sq_add_sq a, sq_nonneg ((a : ℂ).im)]

theorem den_re_pos (a : Circle) : 0 < (den a).re := by
  rw [den_re]
  linarith [re_le_one a]

theorem den_ne_zero (a : Circle) : den a ≠ 0 := fun h => by
  have := den_re_pos a
  rw [h] at this
  simp at this

theorem continuous_den : Continuous den := by
  unfold den
  fun_prop

theorem continuous_curve : Continuous curve := by
  unfold curve
  exact continuous_const.add ((continuous_const.mul
    (Complex.continuous_conj.comp continuous_subtype_val)).div continuous_den den_ne_zero)

/-- The square of the distance of the figure-eight curve to the point `-2 / 5` is at most
`3 / 50`. -/
theorem normSq_curve_add_le (a : Circle) : Complex.normSq (curve a + 2 / 5) ≤ 3 / 50 := by
  have hd := den_ne_zero a
  have h1 : (curve a + 2 / 5) * (5 * den a) = conj (a : ℂ) + 5 * (a : ℂ) - 49 / 10 := by
    unfold curve
    field_simp
    unfold den
    ring
  have h2 := congrArg Complex.normSq h1
  rw [map_mul, map_mul] at h2
  have h3 : Complex.normSq (conj (a : ℂ) + 5 * (a : ℂ) - 49 / 10) ≤
      3 / 2 * Complex.normSq (den a) := by
    rw [Complex.normSq_apply, Complex.normSq_apply, den_re, den_im]
    simp
    nlinarith [sq_add_sq a, sq_nonneg ((a : ℂ).im)]
  have h4 : 0 < Complex.normSq (den a) := Complex.normSq_pos.2 hd
  have h5 : Complex.normSq (5 : ℂ) = 25 := by
    rw [Complex.normSq_apply]
    norm_num
  rw [h5] at h2
  nlinarith

theorem curve_re_neg (a : Circle) : (curve a).re < 0 := by
  have h := normSq_curve_add_le a
  rw [Complex.normSq_apply] at h
  simp at h
  nlinarith [sq_nonneg ((curve a).im)]

theorem norm_curve_le (a : Circle) : ‖curve a‖ ≤ 1 := by
  have h := normSq_curve_add_le a
  rw [Complex.normSq_apply] at h
  simp at h
  have h1 : Complex.normSq (curve a) ≤ 1 := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg ((curve a).im), sq_nonneg ((curve a).re + 1)]
  rw [← Complex.sq_norm] at h1
  nlinarith [norm_nonneg (curve a)]

/-- The figure-eight curve lies in the closed disc of radius `1 / 4` about `-2 / 5`. -/
theorem norm_curve_add_le (a : Circle) : ‖curve a + 2 / 5‖ ≤ 1 / 4 := by
  have h := normSq_curve_add_le a
  rw [← Complex.sq_norm] at h
  nlinarith [norm_nonneg (curve a + 2 / 5)]

/-- The mirror image of the figure-eight curve stays at distance at least `1 / 2` from
`-2 / 5`. -/
theorem le_norm_neg_curve_add (a : Circle) : 1 / 2 ≤ ‖-curve a + 2 / 5‖ := by
  have h := normSq_curve_add_le a
  rw [Complex.normSq_apply] at h
  simp at h
  have h1 : (-curve a + 2 / 5).re ≤ ‖-curve a + 2 / 5‖ := Complex.re_le_norm _
  simp at h1
  nlinarith [sq_nonneg ((curve a).im), sq_nonneg ((curve a).re + 2 / 5 - 1 / 4)]

theorem coe_ne_zero' (a : Circle) : (a : ℂ) ≠ 0 := Circle.coe_ne_zero a

theorem coe_mul_conj (a : Circle) : (a : ℂ) * conj (a : ℂ) = 1 := by
  rw [Complex.mul_conj, Circle.normSq_coe]
  rfl

theorem conj_eq_inv (a : Circle) : conj (a : ℂ) = (a : ℂ)⁻¹ :=
  eq_inv_of_mul_eq_one_right (coe_mul_conj a)

/-- The difference of the curve and the point `-3 / 5`. -/
theorem curve_add_three_fifths (a : Circle) :
    curve a + 3 / 5 = (a : ℂ)⁻¹ * (2 / 5 / den a) := by
  rw [curve, conj_eq_inv]
  ring

/-- The difference of the curve and the point `-1 / 5`. -/
theorem curve_add_one_fifth (a : Circle) :
    curve a + 1 / 5 = (a : ℂ) * ((50 - 49 * conj (a : ℂ)) / (25 * den a)) := by
  have hd := den_ne_zero a
  have h := coe_mul_conj a
  unfold curve
  field_simp
  unfold den
  linear_combination 245 * h

theorem fifty_sub_re_pos (a : Circle) : 0 < (50 - 49 * conj (a : ℂ)).re := by
  simp
  linarith [re_le_one a]

theorem fifty_sub_ne_zero (a : Circle) : 50 - 49 * conj (a : ℂ) ≠ 0 := fun h => by
  have := fifty_sub_re_pos a
  rw [h] at this
  simp at this

theorem curve_ne_neg_three_fifths (a : Circle) : curve a ≠ -3 / 5 := fun h => by
  have h1 := curve_add_three_fifths a
  rw [h] at h1
  have h2 : (a : ℂ)⁻¹ * (2 / 5 / den a) ≠ 0 :=
    mul_ne_zero (inv_ne_zero (coe_ne_zero' a)) (div_ne_zero (by norm_num) (den_ne_zero a))
  exact h2 (by rw [← h1]; norm_num)

theorem curve_ne_neg_one_fifth (a : Circle) : curve a ≠ -1 / 5 := fun h => by
  have h1 := curve_add_one_fifth a
  rw [h] at h1
  have h2 : (a : ℂ) * ((50 - 49 * conj (a : ℂ)) / (25 * den a)) ≠ 0 :=
    mul_ne_zero (coe_ne_zero' a) (div_ne_zero (fifty_sub_ne_zero a)
      (mul_ne_zero (by norm_num) (den_ne_zero a)))
  exact h2 (by rw [← h1]; norm_num)

theorem curve_re_ne_of_pos {r : ℝ} (hr : 0 < r) (a : Circle) : curve a ≠ (r : ℂ) := fun h => by
  have h1 := curve_re_neg a
  rw [h, Complex.ofReal_re] at h1
  linarith

/-- The logarithm of the product of the differences of the curve and the four standard
punctures. -/
noncomputable def logQuartic (a : Circle) : ℂ :=
  Complex.log (2 / 125) + Complex.log (50 - 49 * conj (a : ℂ)) - 2 * Complex.log (den a) +
    Complex.log (1 / 5 - curve a) + Complex.log (3 / 5 - curve a)

theorem sub_curve_re_pos {r : ℝ} (hr : 0 < r) (a : Circle) : 0 < ((r : ℂ) - curve a).re := by
  rw [Complex.sub_re, Complex.ofReal_re]
  linarith [curve_re_neg a]

theorem one_fifth_sub_re_pos (a : Circle) : 0 < (1 / 5 - curve a).re := by
  have h := sub_curve_re_pos (r := 1 / 5) (by norm_num) a
  simpa using h

theorem three_fifths_sub_re_pos (a : Circle) : 0 < (3 / 5 - curve a).re := by
  have h := sub_curve_re_pos (r := 3 / 5) (by norm_num) a
  simpa using h

theorem one_fifth_sub_ne_zero (a : Circle) : 1 / 5 - curve a ≠ 0 := fun h => by
  have := one_fifth_sub_re_pos a
  rw [h] at this
  simp at this

theorem three_fifths_sub_ne_zero (a : Circle) : 3 / 5 - curve a ≠ 0 := fun h => by
  have := three_fifths_sub_re_pos a
  rw [h] at this
  simp at this

theorem continuous_logQuartic : Continuous logQuartic := by
  unfold logQuartic
  have h1 : Continuous fun a : Circle => Complex.log (50 - 49 * conj (a : ℂ)) :=
    Continuous.clog (by fun_prop)
      fun a => Complex.mem_slitPlane_iff.2 (Or.inl (fifty_sub_re_pos a))
  have h2 : Continuous fun a : Circle => Complex.log (den a) :=
    Continuous.clog continuous_den fun a => Complex.mem_slitPlane_iff.2 (Or.inl (den_re_pos a))
  have h3 : Continuous fun a : Circle => Complex.log (1 / 5 - curve a) :=
    Continuous.clog (continuous_const.sub continuous_curve)
      fun a => Complex.mem_slitPlane_iff.2 (Or.inl (one_fifth_sub_re_pos a))
  have h4 : Continuous fun a : Circle => Complex.log (3 / 5 - curve a) :=
    Continuous.clog (continuous_const.sub continuous_curve)
      fun a => Complex.mem_slitPlane_iff.2 (Or.inl (three_fifths_sub_re_pos a))
  exact (((continuous_const.add h1).sub (continuous_const.mul h2)).add h3).add h4

/-- The exponential of `logQuartic` is the product of the differences of the curve and the four
standard punctures. -/
theorem exp_logQuartic (a : Circle) :
    Complex.exp (logQuartic a) =
      (curve a - -3 / 5) * (curve a - -1 / 5) * (curve a - 1 / 5) * (curve a - 3 / 5) := by
  have hd := den_ne_zero a
  have ha := coe_ne_zero' a
  have h2 : Complex.exp (2 * Complex.log (den a)) = den a ^ 2 := by
    rw [two_mul, Complex.exp_add, Complex.exp_log hd]
    ring
  have e1 : curve a - -3 / 5 = (a : ℂ)⁻¹ * (2 / 5 / den a) := by
    rw [← curve_add_three_fifths]
    ring
  have e2 : curve a - -1 / 5 = (a : ℂ) * ((50 - 49 * conj (a : ℂ)) / (25 * den a)) := by
    rw [← curve_add_one_fifth]
    ring
  rw [logQuartic, Complex.exp_add, Complex.exp_add, Complex.exp_sub, Complex.exp_add, h2,
    Complex.exp_log (by norm_num), Complex.exp_log (fifty_sub_ne_zero a),
    Complex.exp_log (one_fifth_sub_ne_zero a), Complex.exp_log (three_fifths_sub_ne_zero a),
    e1, e2]
  field_simp
  ring

end FigureEight

/-- A product over the standard punctures is a product over their indices. -/
theorem prod_standardPunctures {M : Type*} [CommMonoid M] (n : ℕ) (g : ℂ → M) :
    ∏ p ∈ standardPunctures n, g (p : ℂ) = ∏ j : Fin n, g (standardCoord n j) := by
  symm
  have hmem : ∀ j : Fin n, (standardCoord n j : ℂ) ∈ Metric.ball (0 : ℂ) 1 := fun j => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_standardCoord_lt j.isLt
  refine Finset.prod_bij (fun j _ => (⟨(standardCoord n j : ℂ), hmem j⟩ : Metric.ball (0 : ℂ) 1))
    ?_ ?_ ?_ ?_
  · intro j _
    rw [standardPunctures, Set.Finite.mem_toFinset]
    exact ⟨j, rfl⟩
  · intro j _ j' _ h
    have h1 : standardCoord n j = standardCoord n j' :=
      Complex.ofReal_injective (congrArg Subtype.val h)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    unfold standardCoord at h1
    have h2 : (2 * ((j : ℕ) : ℝ) + 1 - n) = (2 * ((j' : ℕ) : ℝ) + 1 - n) :=
      (div_left_inj' hn.ne').1 h1
    have h3 : ((j : ℕ) : ℝ) = ((j' : ℕ) : ℝ) := by linarith
    exact Fin.ext (by exact_mod_cast h3)
  · intro p hp
    rw [standardPunctures, Set.Finite.mem_toFinset] at hp
    obtain ⟨j, hj⟩ := hp
    exact ⟨j, Finset.mem_univ _, Subtype.ext hj⟩
  · intro j _
    rfl

/-- A sum over the standard punctures is a sum over their indices. -/
theorem sum_standardPunctures {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℂ → M) :
    ∑ p ∈ standardPunctures n, g (p : ℂ) = ∑ j : Fin n, g (standardCoord n j) := by
  have h := congrArg Multiplicative.toAdd
    (prod_standardPunctures (M := Multiplicative M) n fun w => Multiplicative.ofAdd (g w))
  rwa [toAdd_prod, toAdd_prod] at h

/-- A product over the four standard punctures `-3 / 5`, `-1 / 5`, `1 / 5`, `3 / 5`. -/
theorem prod_standardPunctures_four (g : ℂ → ℂ) :
    ∏ p ∈ standardPunctures 4, g (p : ℂ) = g (-3 / 5) * g (-1 / 5) * g (1 / 5) * g (3 / 5) := by
  rw [prod_standardPunctures, Fin.prod_univ_four]
  have e0 : ((standardCoord 4 ((0 : Fin 4) : ℕ) : ℝ) : ℂ) = -3 / 5 := by
    simp [standardCoord]; norm_num
  have e1 : ((standardCoord 4 ((1 : Fin 4) : ℕ) : ℝ) : ℂ) = -1 / 5 := by
    simp [standardCoord]; norm_num
  have e2 : ((standardCoord 4 ((2 : Fin 4) : ℕ) : ℝ) : ℂ) = 1 / 5 := by
    simp [standardCoord]; norm_num
  have e3 : ((standardCoord 4 ((3 : Fin 4) : ℕ) : ℝ) : ℂ) = 3 / 5 := by
    simp [standardCoord]; norm_num
  rw [e0, e1, e2, e3]

/-- The four standard punctures are the points `-3 / 5`, `-1 / 5`, `1 / 5`, `3 / 5`. -/
theorem mem_punctures_standardPunctures_four {w : ℂ} :
    w ∈ punctures (standardPunctures 4) ↔
      w = -3 / 5 ∨ w = -1 / 5 ∨ w = 1 / 5 ∨ w = 3 / 5 := by
  rw [mem_punctures_standardPunctures]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j <;> simp [standardCoord] <;> norm_num
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp [standardCoord]; norm_num⟩
    · exact ⟨1, by simp [standardCoord]; norm_num⟩
    · exact ⟨2, by simp [standardCoord]; norm_num⟩
    · exact ⟨3, by simp [standardCoord]; norm_num⟩

namespace FigureEight

theorem curve_ne_one_fifth (a : Circle) : curve a ≠ 1 / 5 := by
  have h := curve_re_ne_of_pos (r := 1 / 5) (by norm_num) a
  simpa using h

theorem curve_ne_three_fifths (a : Circle) : curve a ≠ 3 / 5 := by
  have h := curve_re_ne_of_pos (r := 3 / 5) (by norm_num) a
  simpa using h

/-- The figure-eight curve avoids the four standard punctures. -/
theorem curve_not_mem (a : Circle) : curve a ∉ punctures (standardPunctures 4) := by
  rw [mem_punctures_standardPunctures_four]
  rintro (h | h | h | h)
  · exact curve_ne_neg_three_fifths a h
  · exact curve_ne_neg_one_fifth a h
  · exact curve_ne_one_fifth a h
  · exact curve_ne_three_fifths a h

/-- The mirror image of the figure-eight curve avoids the four standard punctures. -/
theorem neg_curve_not_mem (a : Circle) : -curve a ∉ punctures (standardPunctures 4) := by
  rw [mem_punctures_standardPunctures_four]
  rintro (h | h | h | h)
  · exact curve_ne_three_fifths a (by linear_combination -h)
  · exact curve_ne_one_fifth a (by linear_combination -h)
  · exact curve_ne_neg_one_fifth a (by linear_combination -h)
  · exact curve_ne_neg_three_fifths a (by linear_combination -h)

/-- The figure-eight curve and its mirror image are disjoint. -/
theorem curve_ne_neg_curve (a b : Circle) : curve a ≠ -curve b := fun h => by
  have h1 := curve_re_neg a
  have h2 := curve_re_neg b
  rw [h, Complex.neg_re] at h1
  linarith

theorem neg_sub_re_pos (a b : Circle) : 0 < (-curve b - curve a).re := by
  rw [Complex.sub_re, Complex.neg_re]
  linarith [curve_re_neg a, curve_re_neg b]

theorem neg_sub_ne_zero (a b : Circle) : -curve b - curve a ≠ 0 := fun h => by
  have := neg_sub_re_pos a b
  rw [h] at this
  simp at this

/-- The configuration `{X a, -X b}` of a point of the figure-eight curve `X` and a point of
its mirror image. -/
noncomputable def config (x : Circle × Circle) : PairConfig (standardPunctures 4) :=
  PairConfig.mk (standardPunctures 4)
    ⟨curve x.1, mem_closedBall_zero_iff.2 (norm_curve_le x.1)⟩
    ⟨-curve x.2, mem_closedBall_zero_iff.2 (by rw [norm_neg]; exact norm_curve_le x.2)⟩
    (curve_not_mem x.1) (neg_curve_not_mem x.2)
    (fun h => curve_ne_neg_curve x.1 x.2 (congrArg Subtype.val h))

theorem continuous_config : Continuous config := by
  unfold config PairConfig.mk
  exact continuous_quotient_mk'.comp
    (Continuous.subtype_mk
      (((continuous_curve.comp continuous_fst).subtype_mk _).prodMk
        ((continuous_curve.comp continuous_snd).neg.subtype_mk _)) _)

/-- The torus of configurations `{X a, -X b}` lifted to the cover: the two logarithms are
`logQuartic a + logQuartic b` and `2 log (-X b - X a)`. -/
noncomputable def torus : C(Circle × Circle, LKCover (standardPunctures 4)) where
  toFun x := ⟨(config x, logQuartic x.1 + logQuartic x.2,
      2 * Complex.log (-curve x.2 - curve x.1)), by
    constructor
    · show Complex.exp (logQuartic x.1 + logQuartic x.2) =
        ∏ p ∈ standardPunctures 4, ((curve x.1 - (p : ℂ)) * (-curve x.2 - (p : ℂ)))
      rw [prod_standardPunctures_four (fun p => (curve x.1 - p) * (-curve x.2 - p)),
        Complex.exp_add, exp_logQuartic, exp_logQuartic]
      ring
    · show Complex.exp (2 * Complex.log (-curve x.2 - curve x.1)) =
        (curve x.1 - -curve x.2) ^ 2
      rw [two_mul, Complex.exp_add, Complex.exp_log (neg_sub_ne_zero x.1 x.2)]
      ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_config.prodMk
      (((continuous_logQuartic.comp continuous_fst).add
        (continuous_logQuartic.comp continuous_snd)).prodMk (continuous_const.mul ?_))) _
    exact Continuous.clog ((continuous_curve.comp continuous_snd).neg.sub
      (continuous_curve.comp continuous_fst))
      fun x => Complex.mem_slitPlane_iff.2 (Or.inl (neg_sub_re_pos x.1 x.2))

/-- The torus lies above the torus of configurations. -/
theorem proj_torus (x : Circle × Circle) :
    LKCover.proj (standardPunctures 4) (torus x) = config x :=
  rfl

end FigureEight

/-! ### The turns of the figure-eight curve about the four punctures -/

theorem standardCoord_four_zero : ((standardCoord 4 0 : ℝ) : ℂ) = -3 / 5 := by
  simp [standardCoord]; norm_num

theorem standardCoord_four_one : ((standardCoord 4 1 : ℝ) : ℂ) = -1 / 5 := by
  simp [standardCoord]; norm_num

theorem standardCoord_four_two : ((standardCoord 4 2 : ℝ) : ℂ) = 1 / 5 := by
  simp [standardCoord]; norm_num

theorem standardCoord_four_three : ((standardCoord 4 3 : ℝ) : ℂ) = 3 / 5 := by
  simp [standardCoord]; norm_num

namespace FigureEight

/-- The figure-eight curve runs once clockwise around `-3 / 5`. -/
theorem turns_curve_neg_three_fifths (h : ∀ a, curve a ≠ -3 / 5) :
    Circle.turns continuous_curve h = -1 :=
  Circle.turns_eq_of_eq_zpow_mul_div continuous_curve h (-1) (N := fun _ => 2 / 5) (D := den)
    continuous_const continuous_den (fun _ => by norm_num) den_re_pos fun a => by
      rw [zpow_neg_one, ← curve_add_three_fifths]
      ring

/-- The figure-eight curve runs once counterclockwise around `-1 / 5`. -/
theorem turns_curve_neg_one_fifth (h : ∀ a, curve a ≠ -1 / 5) :
    Circle.turns continuous_curve h = 1 :=
  Circle.turns_eq_of_eq_zpow_mul_div continuous_curve h 1
    (N := fun a => 50 - 49 * conj (a : ℂ)) (D := fun a => 25 * den a) (by fun_prop)
    (continuous_const.mul continuous_den) fifty_sub_re_pos
    (fun a => by
      have h := den_re_pos a
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
      linarith)
    fun a => by
      rw [zpow_one, ← curve_add_one_fifth]
      ring

/-- The turns of the figure-eight curve about the four standard punctures: `-1`, `1`, `0`,
`0`. -/
theorem turns_curve_zero (h : ∀ a, curve a ≠ (standardCoord 4 0 : ℂ)) :
    Circle.turns continuous_curve h = -1 :=
  (Circle.turns_congr _ standardCoord_four_zero h (standardCoord_four_zero ▸ h)).trans
    (turns_curve_neg_three_fifths _)

theorem turns_curve_one (h : ∀ a, curve a ≠ (standardCoord 4 1 : ℂ)) :
    Circle.turns continuous_curve h = 1 :=
  (Circle.turns_congr _ standardCoord_four_one h (standardCoord_four_one ▸ h)).trans
    (turns_curve_neg_one_fifth _)

theorem turns_curve_two (h : ∀ a, curve a ≠ (standardCoord 4 2 : ℂ)) :
    Circle.turns continuous_curve h = 0 :=
  Circle.turns_eq_zero_of_re_lt continuous_curve h fun a => by
    rw [standardCoord_four_two]
    have := curve_re_neg a
    norm_num
    linarith

theorem turns_curve_three (h : ∀ a, curve a ≠ (standardCoord 4 3 : ℂ)) :
    Circle.turns continuous_curve h = 0 :=
  Circle.turns_eq_zero_of_re_lt continuous_curve h fun a => by
    rw [standardCoord_four_three]
    have := curve_re_neg a
    norm_num
    linarith

/-- The turns of the mirror image of the figure-eight curve about the four standard punctures:
`0`, `0`, `1`, `-1`. -/
theorem turns_neg_curve_zero (h : ∀ a, -curve a ≠ (standardCoord 4 0 : ℂ)) :
    Circle.turns (X := fun a => -curve a) continuous_curve.neg h = 0 :=
  Circle.turns_eq_zero_of_re_gt (X := fun a => -curve a) continuous_curve.neg h fun a => by
    rw [standardCoord_four_zero]
    have := curve_re_neg a
    simp only [Complex.neg_re]
    norm_num
    linarith

theorem turns_neg_curve_one (h : ∀ a, -curve a ≠ (standardCoord 4 1 : ℂ)) :
    Circle.turns (X := fun a => -curve a) continuous_curve.neg h = 0 :=
  Circle.turns_eq_zero_of_re_gt (X := fun a => -curve a) continuous_curve.neg h fun a => by
    rw [standardCoord_four_one]
    have := curve_re_neg a
    simp only [Complex.neg_re]
    norm_num
    linarith

theorem turns_neg_curve_two (h : ∀ a, -curve a ≠ (standardCoord 4 2 : ℂ)) :
    Circle.turns (X := fun a => -curve a) continuous_curve.neg h = 1 := by
  have e : ((standardCoord 4 2 : ℝ) : ℂ) = -(-1 / 5) := by
    rw [standardCoord_four_two]
    ring
  rw [Circle.turns_congr _ e h (e ▸ h),
    Circle.turns_neg continuous_curve curve_ne_neg_one_fifth]
  exact turns_curve_neg_one_fifth _

theorem turns_neg_curve_three (h : ∀ a, -curve a ≠ (standardCoord 4 3 : ℂ)) :
    Circle.turns (X := fun a => -curve a) continuous_curve.neg h = -1 := by
  have e : ((standardCoord 4 3 : ℝ) : ℂ) = -(-3 / 5) := by
    rw [standardCoord_four_three]
    ring
  rw [Circle.turns_congr _ e h (e ▸ h),
    Circle.turns_neg continuous_curve curve_ne_neg_three_fifths]
  exact turns_curve_neg_three_fifths _

end FigureEight

open FigureEight in
/-- **The second homology of the cover for four punctures is not zero.**  The second singular
homology of the cover `LKCover (standardPunctures 4)` is not zero.  In the proof the torus of
configurations in which one point runs on a figure-eight curve around the punctures `-3 / 5` and
`-1 / 5` and the other on the mirror image of this curve around `1 / 5` and `3 / 5` lifts to the
cover, and its class is not zero. -/
theorem nontrivial_homologyTwo_standardPunctures_four :
    Nontrivial (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of (LKCover (standardPunctures 4)))) := by
  refine nontrivial_homologyTwo_of_pairTorus torus continuous_curve
    (Y := fun b => -curve b) continuous_curve.neg
    norm_curve_le (fun t => by rw [norm_neg]; exact norm_curve_le t) curve_not_mem
    neg_curve_not_mem curve_ne_neg_curve (fun s t => rfl)
    (standardCoord_mem_punctures (n := 4) (j := 0) (by norm_num))
    (standardCoord_mem_punctures (n := 4) (j := 3) (by norm_num)) ?_
  rw [turns_curve_zero, turns_neg_curve_three, turns_neg_curve_zero, turns_curve_three]
  norm_num

open FigureEight in
/-- **The half twist `σ_0` moves a class of the second homology for four punctures.**  Every
continuous self-map of the cover `LKCover (standardPunctures 4)` that lies above the action of
the half twist `σ_0` moves a class of the second singular homology of the cover.  The proof
takes the class of the torus above the configurations in which one point runs on a figure-eight
curve around the punctures `-3 / 5` and `-1 / 5`, which `σ_0` exchanges, and the other on the
mirror image of this curve around `1 / 5` and `3 / 5`. -/
theorem exists_homologyTwo_map_ne_of_halfTwist_four
    (F : C(LKCover (standardPunctures 4), LKCover (standardPunctures 4)))
    (hF : ∀ e, LKCover.proj (standardPunctures 4) (F e) =
      PairConfig.map (standardPunctures 4) (halfTwist 4 0)
        (LKCover.proj (standardPunctures 4) e)) :
    ∃ v : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (LKCover (standardPunctures 4))),
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom F)).hom v ≠ v := by
  refine exists_homologyTwo_map_ne_of_halfTwist_of_pairTorus 4 0 (j := 3) (by norm_num)
    (by decide) (by decide) torus continuous_curve
    (Y := fun b => -curve b) continuous_curve.neg
    norm_curve_le (fun t => by rw [norm_neg]; exact norm_curve_le t) curve_not_mem
    neg_curve_not_mem curve_ne_neg_curve (fun s t => rfl) (by decide) (by decide) ?_ F hF
  have h0 := turns_curve_zero
    (ne_of_mem_punctures curve_not_mem
      (standardCoord_mem_punctures (n := 4) (j := 0) (by norm_num)))
  have h1 := turns_curve_one
    (ne_of_mem_punctures curve_not_mem
      (standardCoord_mem_punctures (n := 4) (j := 1) (by norm_num)))
  have h3 := turns_curve_three
    (ne_of_mem_punctures curve_not_mem
      (standardCoord_mem_punctures (n := 4) (j := 3) (by norm_num)))
  have k0 := turns_neg_curve_zero
    (ne_of_mem_punctures neg_curve_not_mem
      (standardCoord_mem_punctures (n := 4) (j := 0) (by norm_num)))
  have k1 := turns_neg_curve_one
    (ne_of_mem_punctures neg_curve_not_mem
      (standardCoord_mem_punctures (n := 4) (j := 1) (by norm_num)))
  have k3 := turns_neg_curve_three
    (ne_of_mem_punctures neg_curve_not_mem
      (standardCoord_mem_punctures (n := 4) (j := 3) (by norm_num)))
  intro hz
  rw [h0, h1, h3, k0, k1, k3] at hz
  norm_num at hz

namespace FigureEight

/-- The first point of the ordered pair under a point of the torus is the point of the mirror
image of the figure-eight curve. -/
theorem firstPt_torus (x : Circle × Circle) :
    LKCover.firstPt (standardPunctures 4) (torus x) = -curve x.2 := by
  show (curve x.1 + -curve x.2 +
    Complex.exp (2 * Complex.log (-curve x.2 - curve x.1) / 2)) / 2 = -curve x.2
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℂ), Complex.exp_log (neg_sub_ne_zero x.1 x.2)]
  ring

/-- The second point of the ordered pair under a point of the torus is the point of the
figure-eight curve. -/
theorem secondPt_torus (x : Circle × Circle) :
    LKCover.secondPt (standardPunctures 4) (torus x) = curve x.1 := by
  show (curve x.1 + -curve x.2 -
    Complex.exp (2 * Complex.log (-curve x.2 - curve x.1) / 2)) / 2 = curve x.1
  rw [mul_div_cancel_left₀ _ (two_ne_zero' ℂ), Complex.exp_log (neg_sub_ne_zero x.1 x.2)]
  ring

end FigureEight

open FigureEight in
/-- **The covering transformation `t` moves a class of the second homology for four
punctures.**  The covering transformation `t` of the cover `LKCover (standardPunctures 4)` moves
a class of the second singular homology of the cover.  The proof takes the class of the torus
above the configurations in which one point runs on a figure-eight curve around the punctures
`-3 / 5` and `-1 / 5` and the other on the mirror image of this curve around `1 / 5` and
`3 / 5`: the transformation `t` exchanges the two points of the ordered pair under a point of
the cover. -/
theorem exists_homologyTwo_map_deck_t_ne_four :
    ∃ v : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (LKCover (standardPunctures 4))),
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 2).obj (ModuleCat.of ℤ ℤ)).map
        (TopCat.ofHom ((LKCover.deck (standardPunctures 4) (Multiplicative.ofAdd (0, 1)) :
          LKCover (standardPunctures 4) ≃ₜ LKCover (standardPunctures 4)) :
          C(LKCover (standardPunctures 4), LKCover (standardPunctures 4))))).hom v ≠ v := by
  refine exists_homologyTwo_map_deck_ne_of_pairTorus torus continuous_curve
    (Y := fun b => -curve b) continuous_curve.neg curve_not_mem neg_curve_not_mem
    (fun s t => firstPt_torus (s, t)) (fun s t => secondPt_torus (s, t))
    (standardCoord_mem_punctures (n := 4) (j := 2) (by norm_num))
    (standardCoord_mem_punctures (n := 4) (j := 1) (by norm_num)) ?_
  rw [turns_neg_curve_two, turns_curve_one, turns_curve_two, turns_neg_curve_one]
  norm_num

end Braid
