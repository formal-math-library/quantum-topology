/-
A pair of pants capped at its waist is an annulus.
-/
import Canon.Bordism.Glue
import Canon.Bordism.Reverse
import Canon.Bordism.TwoDim

/-!
# A pair of pants capped at its waist is an annulus

In the standard models the gluing of a pair of pants and a disc at the waist is the sphere minus
two round discs, which a Möbius transformation carries onto a round annulus.

## Main results

* `BordismPresentation.Model.Ribbon.nonempty_homeomorph_glue_cap_annulus`: the gluing is
  homeomorphic to `Circle × [0, 1]`.
-/

open Set BordismB Complex
open scoped ComplexConjugate

noncomputable section

namespace BordismPresentation.Model.Ribbon

/-- The common pole of the Möbius transformation which makes the two leg circles concentric:
`√(1/16 - 1/144)`. -/
def pole : ℝ := Real.sqrt (1 / 18)

/-- The square of the pole. -/
theorem pole_sq : pole ^ 2 = 1 / 18 := Real.sq_sqrt (by norm_num)

/-- The pole is positive. -/
theorem pole_pos : 0 < pole := Real.sqrt_pos.2 (by norm_num)

/-- The pole is less than `1/4`. -/
theorem pole_lt : pole < 1 / 4 := by nlinarith [pole_sq, pole_pos]

/-- The square of the inner radius of the round annulus. -/
def innerSq : ℝ := (1 / 4 - pole) / (1 / 4 + pole)

/-- The squared inner radius is positive. -/
theorem innerSq_pos : 0 < innerSq :=
  div_pos (by linarith [pole_lt]) (by linarith [pole_pos])

/-- The squared inner radius is less than `1`. -/
theorem innerSq_lt_one : innerSq < 1 := by
  rw [innerSq, div_lt_one (by linarith [pole_pos])]
  linarith [pole_pos]

/-- The comparison of the distances to the two poles, in the plane. -/
theorem normSq_sub_pole (z : ℂ) :
    normSq (z - pole) - innerSq * normSq (z + pole) =
      2 * pole / (1 / 4 + pole) * (normSq (z - 1 / 4) - 1 / 144) := by
  have h : (1 : ℝ) / 4 + pole ≠ 0 := by linarith [pole_pos]
  rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by push_cast; ring]
  have key : (1 / 4 + pole) * normSq (z - pole) - (1 / 4 - pole) * normSq (z + pole) =
      2 * pole * (normSq (z - ((1 / 4 : ℝ) : ℂ)) - 1 / 144) := by
    simp only [normSq_apply, sub_re, sub_im, add_re, add_im, ofReal_re, ofReal_im]
    linear_combination (2 * pole) * pole_sq
  rw [innerSq, div_mul_eq_mul_div, sub_div' h, mul_comm (normSq _) (1 / 4 + pole), key]
  exact mul_div_right_comm _ _ _

/-- The comparison of the distances to the two poles, mirrored. -/
theorem normSq_add_pole (z : ℂ) :
    normSq (z + pole) - innerSq * normSq (z - pole) =
      2 * pole / (1 / 4 + pole) * (normSq (z + 1 / 4) - 1 / 144) := by
  have h := normSq_sub_pole (-z)
  rwa [show -z - (pole : ℂ) = -(z + pole) by ring, show -z + (pole : ℂ) = -(z - pole) by ring,
    show -z - 1 / 4 = -(z + 1 / 4) by ring, normSq_neg, normSq_neg, normSq_neg] at h

/-- Outside the right disc in the round coordinate. -/
theorem le_normSq_iff (z : ℂ) :
    innerSq * normSq (z + pole) ≤ normSq (z - pole) ↔ 1 / 12 ≤ ‖z - 1 / 4‖ := by
  have hpos : 0 < 2 * pole / (1 / 4 + pole) :=
    div_pos (by linarith [pole_pos]) (by linarith [pole_pos])
  rw [← sub_nonneg, normSq_sub_pole, mul_nonneg_iff_of_pos_left hpos, sub_nonneg,
    Complex.normSq_eq_norm_sq]
  constructor <;> intro h <;> nlinarith [norm_nonneg (z - 1 / 4)]

/-- Outside the left disc in the round coordinate. -/
theorem le_normSq_iff' (z : ℂ) :
    innerSq * normSq (z - pole) ≤ normSq (z + pole) ↔ 1 / 12 ≤ ‖z + 1 / 4‖ := by
  have hpos : 0 < 2 * pole / (1 / 4 + pole) :=
    div_pos (by linarith [pole_pos]) (by linarith [pole_pos])
  rw [← sub_nonneg, normSq_add_pole, mul_nonneg_iff_of_pos_left hpos, sub_nonneg,
    Complex.normSq_eq_norm_sq]
  constructor <;> intro h <;> nlinarith [norm_nonneg (z + 1 / 4)]

/-- The round annulus. -/
def roundAnnulus : Set ℂ := {w | innerSq ≤ normSq w ∧ innerSq * normSq w ≤ 1}

/-- A quotient lies in the round annulus when its numerator and denominator have comparable
norms. -/
theorem div_mem_roundAnnulus {p q : ℂ} (hq : q ≠ 0) (h1 : innerSq * normSq q ≤ normSq p)
    (h2 : innerSq * normSq p ≤ normSq q) : p / q ∈ roundAnnulus := by
  have := normSq_pos.2 hq
  constructor <;> rw [normSq_div]
  · rwa [le_div_iff₀ this]
  · rwa [← mul_div_assoc, div_le_one this]

/-- The round annulus is homeomorphic to the product of the circle and the interval. -/
theorem nonempty_homeomorph_roundAnnulus :
    Nonempty (roundAnnulus ≃ₜ Circle × unitInterval) := by
  have hK := innerSq_pos
  have hL : 0 < 1 / innerSq - innerSq := by
    rw [sub_pos, lt_div_iff₀ hK]
    nlinarith [innerSq_lt_one]
  have hmem : ∀ u : unitInterval, 0 < innerSq + (u : ℝ) * (1 / innerSq - innerSq) := fun u => by
    nlinarith [u.2.1]
  let f : Circle × unitInterval → roundAnnulus := fun p =>
    ⟨(Real.sqrt (innerSq + (p.2 : ℝ) * (1 / innerSq - innerSq)) : ℂ) * (p.1 : ℂ), by
      have e : normSq ((Real.sqrt (innerSq + (p.2 : ℝ) * (1 / innerSq - innerSq)) : ℂ) *
          (p.1 : ℂ)) = innerSq + (p.2 : ℝ) * (1 / innerSq - innerSq) := by
        rw [map_mul, Circle.normSq_coe, mul_one, normSq_ofReal, Real.mul_self_sqrt (hmem _).le]
      have e' : innerSq * (1 / innerSq) = 1 := by field_simp
      refine ⟨e.ge.trans' (by nlinarith [p.2.2.1]), ?_⟩
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left p.2.2.2 (mul_nonneg hK.le hL.le)]⟩
  have hn : ∀ p, ‖(f p : ℂ)‖ = Real.sqrt (innerSq + (p.2 : ℝ) * (1 / innerSq - innerSq)) :=
    fun p => by
      simp only [f, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hinj : Function.Injective f := fun p q e => by
    have h2 : p.2 = q.2 := by
      have := congrArg (fun w : roundAnnulus => ‖(w : ℂ)‖) e
      simp only [hn] at this
      rw [Real.sqrt_inj (hmem _).le (hmem _).le] at this
      exact Subtype.ext (mul_right_cancel₀ hL.ne' (by linarith))
    refine Prod.ext (Circle.ext ?_) h2
    have := congrArg Subtype.val e
    simp only [f, h2] at this
    exact mul_left_cancel₀ (ofReal_ne_zero.2 (Real.sqrt_pos.2 (hmem _)).ne') this
  have hsurj : Function.Surjective f := fun w => by
    have hu : (normSq (w : ℂ) - innerSq) / (1 / innerSq - innerSq) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (by linarith [w.2.1]) hL.le, ?_⟩
      rw [div_le_one hL]
      have h2 : normSq (w : ℂ) ≤ 1 / innerSq := by
        rw [le_div_iff₀ hK]; linarith [w.2.2]
      linarith
    refine ⟨(Circle.exp (w : ℂ).arg, ⟨_, hu⟩), Subtype.ext ?_⟩
    simp only [f, div_mul_cancel₀ _ hL.ne', add_sub_cancel, ← Complex.norm_def]
    rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  have hc : Continuous f := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  exact ⟨(hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm⟩

/-- **A pair of pants capped at its waist is an annulus.** -/
theorem nonempty_homeomorph_glue_cap_annulus {m : BordismB (circle.sum circle) circle}
    {ι : m.carrier → ℂ} (hm : IsStandardPants m ι)
    {e : BordismB circle (ClosedOrientedManifold.empty 1)} {κ : e.carrier → ℂ}
    (he : IsStandardDisc e.reverse κ) :
    Nonempty ((glue m e).carrier ≃ₜ Circle × unitInterval) := by
  have hι : ∀ x, ‖ι x‖ ≤ 1 ∧ 1 / 12 ≤ ‖ι x + 1 / 4‖ ∧ 1 / 12 ≤ ‖ι x - 1 / 4‖ :=
    fun x => hm.2.1.le (mem_range_self x)
  have hκ : ∀ x, ‖conj (κ x)‖ ≤ 1 := fun x => by
    rw [RCLike.norm_conj]
    simpa using he.2.1.le (mem_range_self x)
  have hιd : ∀ x, ι x + (pole : ℂ) ≠ 0 := fun x h => by
    have h1 := (hι x).2.1
    rw [eq_neg_of_add_eq_zero_left h, show -(pole : ℂ) + 1 / 4 = ((1 / 4 - pole : ℝ) : ℂ) by
      push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by linarith [pole_lt])] at h1
    nlinarith [pole_sq, pole_pos]
  have hκd : ∀ x, 1 + (pole : ℂ) * conj (κ x) ≠ 0 := fun x h => by
    have h1 : ‖(pole : ℂ) * conj (κ x)‖ = 1 := by
      rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg pole_pos.le] at h1
    nlinarith [hκ x, pole_pos, pole_lt]
  -- the Möbius transformation on the two pieces
  let F₁ : m.carrier → ℂ := fun x => (ι x - pole) / (ι x + pole)
  let F₂ : e.carrier → ℂ := fun x => (1 - pole * conj (κ x)) / (1 + pole * conj (κ x))
  have hout : ∀ y : Circle, ι (m.outCollar (Manifold.halfLineMk 0, y)) = (y : ℂ) := fun y => by
    refine (hm.2.2.2.2 (Manifold.halfLineMk 0, y)).trans ?_
    simp [Manifold.halfLineMk]
  have hin : ∀ y : Circle, κ (e.inCollar (Manifold.halfLineMk 0, y)) = (y : ℂ) := fun y => by
    refine (he.2.2 (Manifold.halfLineMk 0, y)).trans ?_
    simp [Manifold.halfLineMk]
  have hseam : ∀ y : Circle, F₁ (m.outCollar (Manifold.halfLineMk 0, y)) =
      F₂ (e.inCollar (Manifold.halfLineMk 0, y)) := fun y => by
    simp only [F₁, F₂, hout, hin]
    have hy : (y : ℂ) * conj (y : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe, ofReal_one]
    have h1 := hιd (m.outCollar (Manifold.halfLineMk 0, y))
    have h2 := hκd (e.inCollar (Manifold.halfLineMk 0, y))
    rw [hout] at h1
    rw [hin] at h2
    rw [div_eq_div_iff h1 h2]
    linear_combination (2 * (pole : ℂ)) * hy
  let F : (glue m e).carrier → ℂ := Quot.lift (Sum.elim F₁ F₂) fun p q h => by
    obtain ⟨y, rfl, rfl⟩ := h
    exact hseam y
  have hc₁ : Continuous F₁ := (hm.1.2.1.continuous.sub continuous_const).div
    (hm.1.2.1.continuous.add continuous_const) hιd
  have hc₂ : Continuous F₂ := by
    have hκc : Continuous fun x : e.carrier => conj (κ x) :=
      Complex.continuous_conj.comp he.1.2.1.continuous
    exact (continuous_const.sub (continuous_const.mul hκc)).div
      (continuous_const.add (continuous_const.mul hκc)) hκd
  have hF : Continuous F := continuous_quot_lift _ (hc₁.sumElim hc₂)
  have hmem₁ : ∀ x, F₁ x ∈ roundAnnulus := fun x =>
    div_mem_roundAnnulus (hιd x) ((le_normSq_iff _).2 (hι x).2.2)
      ((le_normSq_iff' _).2 (hι x).2.1)
  have hmem₂ : ∀ x, F₂ x ∈ roundAnnulus := fun x => by
    refine div_mem_roundAnnulus (hκd x) ?_ ?_
    all_goals
      have h1 := hκ x
      have hre : |(conj (κ x)).re| ≤ 1 := (abs_re_le_norm _).trans h1
      have hsq : normSq (conj (κ x)) = (conj (κ x)).re ^ 2 + (conj (κ x)).im ^ 2 := by
        rw [normSq_apply]; ring
      simp only [innerSq, normSq_apply, sub_re, sub_im, add_re, add_im, one_re, one_im, mul_re,
        mul_im, ofReal_re, ofReal_im]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [pole_pos] : (0 : ℝ) < 1 / 4 + pole)]
      nlinarith [abs_le.1 hre, pole_pos, pole_lt, sq_nonneg (pole * (conj (κ x)).re),
        sq_nonneg (pole * (conj (κ x)).im)]
  have hinj₁ : ∀ x x', F₁ x = F₁ x' → x = x' := fun x x' h => by
    refine hm.1.1 ?_
    rw [div_eq_div_iff (hιd x) (hιd x')] at h
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pole_pos.ne')) ?_
    linear_combination h
  have hinj₂ : ∀ x x', F₂ x = F₂ x' → x = x' := fun x x' h => by
    refine he.1.1 ((starRingEnd ℂ).injective ?_)
    rw [div_eq_div_iff (hκd x) (hκd x')] at h
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pole_pos.ne')) ?_
    linear_combination (-1 : ℂ) * h
  have hmix : ∀ x x', F₁ x = F₂ x' → glueInl m e x = glueInr m e x' := fun x x' h => by
    rw [div_eq_div_iff (hιd x) (hκd x')] at h
    have hp : ι x * conj (κ x') = 1 := by
      refine mul_left_cancel₀ (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pole_pos.ne')) ?_
      linear_combination h
    have hn : ‖ι x‖ = 1 := by
      have := congrArg norm hp
      rw [norm_mul, norm_one] at this
      nlinarith [(hι x).1, hκ x', norm_nonneg (ι x), norm_nonneg (conj (κ x'))]
    let y : Circle := ⟨ι x, mem_sphere_zero_iff_norm.2 hn⟩
    refine (glueInl_eq_glueInr_iff m e x x').2 ⟨y, hm.1.1 (hout y).symm, he.1.1 ?_⟩
    refine Eq.trans ?_ (hin y).symm
    have hy : (y : ℂ) * conj (y : ℂ) = 1 := by
      rw [Complex.mul_conj, Circle.normSq_coe, ofReal_one]
    exact (starRingEnd ℂ).injective (mul_left_cancel₀ (Circle.coe_ne_zero y) (hp.trans hy.symm))
  have hinj : Function.Injective F := by
    rintro ⟨p | p⟩ ⟨q | q⟩ h
    · exact congrArg (glueInl m e) (hinj₁ p q h)
    · exact hmix p q h
    · exact (hmix q p h.symm).symm
    · exact congrArg (glueInr m e) (hinj₂ p q h)
  have hrange : range F = roundAnnulus := by
    refine subset_antisymm ?_ fun w hw => ?_
    · rintro w ⟨⟨p | p⟩, rfl⟩
      exacts [hmem₁ p, hmem₂ p]
    · by_cases hw1 : w = 1
      · obtain ⟨x, hx⟩ : (0 : ℂ) ∈ range κ := he.2.1.ge (by simp)
        exact ⟨glueInr m e x, (show F₂ x = 1 by simp [F₂, hx]).trans hw1.symm⟩
      have hd : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw1)
      let z : ℂ := pole * (1 + w) / (1 - w)
      have hden : z + pole ≠ 0 := by
        simp only [z]
        rw [div_add' _ _ _ hd]
        refine div_ne_zero ?_ hd
        rw [show (pole : ℂ) * (1 + w) + pole * (1 - w) = 2 * pole by ring]
        exact mul_ne_zero two_ne_zero (ofReal_ne_zero.2 pole_pos.ne')
      have hz : (z - pole) / (z + pole) = w := by
        rw [div_eq_iff hden]
        simp only [z]
        field_simp
        ring
      by_cases hz1 : ‖z‖ ≤ 1
      · have hw' : innerSq ≤ normSq ((z - pole) / (z + pole)) ∧
            innerSq * normSq ((z - pole) / (z + pole)) ≤ 1 := by rw [hz]; exact hw
        rw [normSq_div, le_div_iff₀ (normSq_pos.2 hden), ← mul_div_assoc,
          div_le_one (normSq_pos.2 hden)] at hw'
        obtain ⟨x, hx⟩ : z ∈ range ι := hm.2.1.ge
          ⟨hz1, (le_normSq_iff' z).1 hw'.2, (le_normSq_iff z).1 hw'.1⟩
        exact ⟨glueInl m e x, (show F₁ x = _ by simp only [F₁, hx]).trans hz⟩
      · have hz0 : z ≠ 0 := fun h => hz1 (by simp [h])
        obtain ⟨x, hx⟩ : conj z⁻¹ ∈ range κ := he.2.1.ge (by
          rw [mem_closedBall_zero_iff, RCLike.norm_conj, norm_inv]
          exact inv_le_one_of_one_le₀ (not_le.1 hz1).le)
        refine ⟨glueInr m e x, Eq.trans ?_ hz⟩
        change F₂ x = _
        simp only [F₂, hx, conj_conj]
        field_simp
  obtain ⟨Φ⟩ := nonempty_homeomorph_roundAnnulus
  exact ⟨(((hF.isClosedEmbedding hinj).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr hrange)).trans Φ⟩

end BordismPresentation.Model.Ribbon
