import Canon.Lemmas.Teichmuller.Fuchsian

/-!
# Segments of the hyperbolic plane, equivariantly

A point `x + i y` of the upper half-plane is a positive binary form of determinant one, with
coefficients `(x² + y²) / y`, `x / y`, `1 / y`, on which `SL(2, ℝ)` acts linearly.  Between two
points one moves along the straight line of forms, scaled to determinant one.  This is continuous
and equivariant.

## Main definitions

* `Checks.MarkedStructure.segment t z w`: the point at time `t` between `z` and `w`.

## Main results

* `Checks.MarkedStructure.segment_smul`: Möbius maps carry segments to segments.
* `Checks.MarkedStructure.continuous_segment`
-/

open UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace Checks.MarkedStructure

/-- The coefficients of the positive form of a point of the half-plane. -/
def coeff (z : ℍ) : ℝ × ℝ × ℝ :=
  ((z.re ^ 2 + z.im ^ 2) / z.im, z.re / z.im, 1 / z.im)

/-- A point is determined by its form. -/
theorem coeff_injective : Function.Injective coeff := fun z w h => by
  have hc : 1 / z.im = 1 / w.im := congrArg (fun p => p.2.2) h
  have hb : z.re / z.im = w.re / w.im := congrArg (fun p => p.2.1) h
  have him : z.im = w.im := by
    rwa [one_div, one_div, inv_inj] at hc
  have hre : z.re = w.re := by
    rwa [him, div_left_inj' w.im_ne_zero] at hb
  exact UpperHalfPlane.ext (Complex.ext hre him)

/-- The action of a matrix on forms. -/
def act (g : SL(2, ℝ)) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (g 0 0 ^ 2 * p.1 + 2 * g 0 0 * g 0 1 * p.2.1 + g 0 1 ^ 2 * p.2.2,
    g 0 0 * g 1 0 * p.1 + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * p.2.1 + g 0 1 * g 1 1 * p.2.2,
    g 1 0 ^ 2 * p.1 + 2 * g 1 0 * g 1 1 * p.2.1 + g 1 1 ^ 2 * p.2.2)

/-- The form of the image of a point under a Möbius map. -/
theorem coeff_smul (g : SL(2, ℝ)) (z : ℍ) : coeff (g • z) = act g (coeff z) := by
  have hdet := Teichmuller.sl2_det g
  have hN := Teichmuller.sl2_denom_ne_zero g z
  have hco := Teichmuller.sl2_smul_coe g z
  rw [eq_div_iff hN] at hco
  have h1 := congrArg Complex.re hco
  have h2 := congrArg Complex.im hco
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, sub_zero, coe_re, coe_im] at h1 h2
  have hy := z.im_pos
  have hw := (g • z).im_pos
  set w := g • z
  have h3 : w.im * ((g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2) = z.im := by
    linear_combination (g 1 0 * z.re + g 1 1) * h2 - g 1 0 * z.im * h1 + z.im * hdet
  have h4 : w.re * ((g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2) =
      (g 1 0 * z.re + g 1 1) * (g 0 0 * z.re + g 0 1) + g 1 0 * g 0 0 * z.im ^ 2 := by
    linear_combination (g 1 0 * z.re + g 1 1) * h1 + g 1 0 * z.im * h2
  have h5 : (w.re ^ 2 + w.im ^ 2) * ((g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2) =
      (g 0 0 * z.re + g 0 1) ^ 2 + (g 0 0 * z.im) ^ 2 := by
    linear_combination (w.re * (g 1 0 * z.re + g 1 1) - w.im * (g 1 0 * z.im) +
      (g 0 0 * z.re + g 0 1)) * h1 +
      (w.im * (g 1 0 * z.re + g 1 1) + w.re * (g 1 0 * z.im) + g 0 0 * z.im) * h2
  have hN : (g 1 0 * z.re + g 1 1) ^ 2 + (g 1 0 * z.im) ^ 2 ≠ 0 := fun h => by
    rw [h, mul_zero] at h3
    exact hy.ne h3
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (w.re ^ 2 + w.im ^ 2) / w.im = _
    rw [← mul_div_mul_right _ _ hN, h5, h3]
    simp only [act, coeff]
    field_simp
    ring
  · show w.re / w.im = _
    rw [← mul_div_mul_right _ _ hN, h4, h3]
    simp only [act, coeff]
    field_simp
    ring
  · show 1 / w.im = _
    rw [← mul_div_mul_right _ _ hN, one_mul, h3]
    simp only [act, coeff]
    field_simp
    ring

/-- The determinant of a form. -/
def disc (p : ℝ × ℝ × ℝ) : ℝ :=
  p.1 * p.2.2 - p.2.1 ^ 2

/-- The action keeps the determinant. -/
theorem disc_act (g : SL(2, ℝ)) (p : ℝ × ℝ × ℝ) : disc (act g p) = disc p := by
  have hdet := Teichmuller.sl2_det g
  simp only [disc, act]
  linear_combination (p.1 * p.2.2 - p.2.1 ^ 2) * (g 0 0 * g 1 1 - g 0 1 * g 1 0 + 1) * hdet

/-- The action is linear. -/
theorem act_add_smul (g : SL(2, ℝ)) (a b : ℝ) (p q : ℝ × ℝ × ℝ) :
    act g (a • p + b • q) = a • act g p + b • act g q := by
  simp only [act, Prod.smul_mk, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, Prod.mk_add_mk]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- The form at time `t` on the line from the form of `z` to that of `w`. -/
def between (t : unitInterval) (z w : ℍ) : ℝ × ℝ × ℝ :=
  (1 - t : ℝ) • coeff z + (t : ℝ) • coeff w

/-- The form of a point has determinant one. -/
theorem disc_coeff (z : ℍ) : disc (coeff z) = 1 := by
  have hy := z.im_ne_zero
  simp only [disc, coeff]
  field_simp
  ring

/-- The forms between those of two points are positive. -/
theorem between_pos (t : unitInterval) (z w : ℍ) :
    0 < (between t z w).2.2 ∧ 0 < disc (between t z w) := by
  have hz := z.im_pos
  have hw := w.im_pos
  have ht := t.2.1
  have ht' := t.2.2
  have ht₁ : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 ht'
  have hsum : 0 < (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 := by nlinarith [sq_nonneg (1 - 2 * (t : ℝ))]
  refine ⟨?_, ?_⟩
  · show 0 < (1 - (t : ℝ)) * (1 / z.im) + t * (1 / w.im)
    rcases ht.eq_or_lt with h | h
    · rw [← h]
      simpa using hz
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
  · have h : disc (between t z w) = (1 - (t : ℝ)) ^ 2 + (t : ℝ) ^ 2 +
        t * (1 - t) * (((z.re - w.re) ^ 2 + z.im ^ 2 + w.im ^ 2) / (z.im * w.im)) := by
      simp only [disc, between, coeff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      field_simp
      ring
    rw [h]
    positivity

/-- The point at time `t` between `z` and `w`: that of the form between theirs, scaled to
determinant one. -/
def segment (t : unitInterval) (z w : ℍ) : ℍ :=
  ⟨⟨(between t z w).2.1 / (between t z w).2.2,
    √(disc (between t z w)) / (between t z w).2.2⟩,
    div_pos (Real.sqrt_pos.2 (between_pos t z w).2) (between_pos t z w).1⟩

/-- The form of a point between two others. -/
theorem coeff_segment (t : unitInterval) (z w : ℍ) :
    coeff (segment t z w) = (√(disc (between t z w)))⁻¹ • between t z w := by
  obtain ⟨hC, hD⟩ := between_pos t z w
  have hs := Real.sqrt_pos.2 hD
  have hss := Real.sq_sqrt hD.le
  have hre : (segment t z w).re = (between t z w).2.1 / (between t z w).2.2 := rfl
  have him : (segment t z w).im = √(disc (between t z w)) / (between t z w).2.2 := rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [coeff, hre, him, div_pow, hss, Prod.smul_fst, smul_eq_mul]
    simp only [disc]
    field_simp
    ring
  · simp only [coeff, hre, him, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
  · simp only [coeff, him, Prod.smul_snd, smul_eq_mul]
    field_simp

/-- **Möbius maps carry segments to segments.** -/
theorem segment_smul (g : SL(2, ℝ)) (t : unitInterval) (z w : ℍ) :
    segment t (g • z) (g • w) = g • segment t z w := by
  have h : between t (g • z) (g • w) = act g (between t z w) := by
    rw [between, between, coeff_smul, coeff_smul, act_add_smul]
  refine coeff_injective ?_
  rw [coeff_segment, coeff_smul, coeff_segment, h, disc_act]
  have := act_add_smul g (√(disc (between t z w)))⁻¹ 0 (between t z w) 0
  rwa [zero_smul, zero_smul, add_zero, add_zero, eq_comm] at this

/-- A segment starts at its first point. -/
theorem segment_zero (z w : ℍ) : segment 0 z w = z := by
  have h : between 0 z w = coeff z := by simp [between]
  refine coeff_injective ?_
  rw [coeff_segment, h, disc_coeff, Real.sqrt_one, inv_one, one_smul]

/-- A segment ends at its second point. -/
theorem segment_one (z w : ℍ) : segment 1 z w = w := by
  have h : between 1 z w = coeff w := by simp [between]
  refine coeff_injective ?_
  rw [coeff_segment, h, disc_coeff, Real.sqrt_one, inv_one, one_smul]

/-- The form depends continuously on the point. -/
theorem continuous_coeff : Continuous coeff :=
  have h := continuous_re
  have h' := continuous_im
  (((h.pow 2).add (h'.pow 2)).div h' im_ne_zero).prodMk
    ((h.div h' im_ne_zero).prodMk (continuous_const.div h' im_ne_zero))

/-- The points of a segment depend continuously on the time and on the two ends. -/
theorem continuous_segment :
    Continuous fun p : unitInterval × ℍ × ℍ => segment p.1 p.2.1 p.2.2 := by
  have hb : Continuous fun p : unitInterval × ℍ × ℍ => between p.1 p.2.1 p.2.2 := by
    have h := continuous_coeff
    unfold between
    fun_prop
  have hC : ∀ p : unitInterval × ℍ × ℍ, (between p.1 p.2.1 p.2.2).2.2 ≠ 0 := fun p =>
    (between_pos _ _ _).1.ne'
  have hd : Continuous fun p : unitInterval × ℍ × ℍ => disc (between p.1 p.2.1 p.2.2) :=
    (hb.fst.mul hb.snd.snd).sub (hb.snd.fst.pow 2)
  refine isEmbedding_coe.continuous_iff.2 ?_
  have h1 := (hb.snd.fst).div hb.snd.snd hC
  have h2 := (hd.sqrt).div hb.snd.snd hC
  exact (Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)).congr fun p =>
    Complex.ext (by simp; rfl) (by simp; rfl)

end Checks.MarkedStructure
