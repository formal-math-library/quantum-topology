/-
Lemmas only: fields across an axis as complex numbers.
-/
import Canon.Lemmas.BareCurves.FieldTurns
import Canon.Lemmas.EmbeddedContact.Ends.Strands

/-!
# Fields across an axis

## Main results

* `BareCurves.exists_normalCoord_eq`: the number of a vector in the frame across the axis.
* `BareCurves.HasTurns.hasWinding`: the number of a field winds round zero as often as the field
  turns.
-/

open Knot
open scoped InnerProductSpace

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A vector across an axis. -/
theorem cross_ne_zero_iff {a v : R3} : cross a v ≠ 0 ↔ a ≠ 0 ∧ normalPart a v ≠ 0 := by
  rw [← not_iff_not, not_not, not_and_or, not_not, not_not]
  by_cases ha : a = 0
  · simp only [ha, true_or, iff_true]
    ext i
    fin_cases i <;> simp [cross]
  have h1 := inner_cross_cross a (normalPart a v)
  rw [cross_normalPart, real_inner_comm (normalPart a v) a, inner_normalPart ha,
    zero_pow two_ne_zero, sub_zero] at h1
  rw [← inner_self_eq_zero (𝕜 := ℝ), h1, mul_eq_zero, inner_self_eq_zero, inner_self_eq_zero]

/-- The cross product is linear in the first vector. -/
theorem smul_cross (y : ℝ) (a v : R3) : cross (y • a) v = y • cross a v := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- Only the direction of the axis matters. -/
theorem normalCoord_smul {y : ℝ} (hy : 0 < y) (a v x : R3) :
    normalCoord (y • a) v x = normalCoord a v x := by
  have h1 : normalPart (y • a) v = normalPart a v := by
    rw [normalPart, normalPart, inner_smul_right, inner_smul_left, inner_smul_right, smul_smul]
    congr 2
    rw [RCLike.conj_to_real, mul_div_mul_left _ _ hy.ne', div_mul_eq_mul_div, mul_comm y,
      mul_div_mul_right _ _ hy.ne']
  have h2 : ∀ v, normalQuarter (y • a) v = normalQuarter a v := fun v => by
    rw [normalQuarter, normalQuarter, smul_cross, norm_smul, Real.norm_of_nonneg hy.le, smul_smul,
      mul_inv, mul_right_comm, inv_mul_cancel₀ hy.ne', one_mul]
  rw [normalCoord, normalCoord, h1, h2]

/-- The number of the first vector is positive. -/
theorem normalCoord_self {a : R3} (ha : a ≠ 0) (v : R3) :
    normalCoord a v v = (‖normalPart a v‖ ^ 2 : ℝ) := by
  have h1 := normalCoord_eq ha (f := v) (g := v) (θ := 0) (r := 1) (b := ⟪v, a⟫_ℝ / ⟪a, a⟫_ℝ) (by
    rw [normalRot_zero, one_smul, normalPart, sub_add_cancel])
  rwa [one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h1

/-- The number depends continuously on the vectors. -/
theorem continuousAt_normalCoord {q : R3 × R3 × R3} (h : q.1 ≠ 0) :
    ContinuousAt (fun q : R3 × R3 × R3 => normalCoord q.1 q.2.1 q.2.2) q := by
  have h2 : ContinuousAt (fun q : R3 × R3 × R3 => normalPart q.1 q.2.1) q := by
    unfold normalPart
    fun_prop (disch := simpa using h)
  have h3 : Continuous fun q : R3 × R3 × R3 => cross q.1 q.2.1 :=
    (contDiff_cross (m := 0) contDiff_fst contDiff_snd.fst).continuous
  have h4 : ContinuousAt (fun q : R3 × R3 × R3 => normalQuarter q.1 (normalPart q.1 q.2.1)) q := by
    simp only [normalQuarter, cross_normalPart]
    exact (continuous_fst.norm.continuousAt.inv₀ (norm_ne_zero_iff.2 h)).smul h3.continuousAt
  have h5 : ContinuousAt (fun q : R3 × R3 × R3 => q.2.2) q := by fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
    ((h5.inner h2).prodMk (h5.inner h4))

/-- The number and the frame across the axis. -/
theorem exists_normalCoord_eq {a v : R3} (h : cross a v ≠ 0) (x : R3) : ∃ c₁ > 0, ∃ c₂ > 0,
    (!₂[(normalCoord a v x / normalCoord a v v).re, (normalCoord a v x / normalCoord a v v).im] :
      EuclideanSpace ℝ (Fin 2)) =
      !₂[c₁ * ⟪x, cross (cross a v) a⟫_ℝ, c₂ * ⟪x, cross a v⟫_ℝ] := by
  obtain ⟨ha, h1⟩ := cross_ne_zero_iff.1 h
  have h3 : 0 < ⟪a, a⟫_ℝ := real_inner_self_pos.2 ha
  have h4 : normalPart a v = (⟪a, a⟫_ℝ)⁻¹ • cross (cross a v) a := by
    have h5 : cross (cross a v) a = -cross a (cross a v) := by
      ext i
      fin_cases i <;> simp [cross] <;> ring
    rw [h5, cross_cross_self, normalPart, neg_sub, smul_sub, smul_smul, inv_mul_cancel₀ h3.ne',
      one_smul, smul_smul, inv_mul_eq_div, real_inner_comm]
  refine ⟨(⟪a, a⟫_ℝ)⁻¹ / ‖normalPart a v‖ ^ 2, by positivity, ‖a‖⁻¹ / ‖normalPart a v‖ ^ 2,
    by positivity, ?_⟩
  rw [normalCoord_self ha, Complex.div_ofReal_re, Complex.div_ofReal_im]
  have h5 : (normalCoord a v x).re = (⟪a, a⟫_ℝ)⁻¹ * ⟪x, cross (cross a v) a⟫_ℝ := by
    rw [← inner_smul_right, ← h4, normalCoord]
  have h6 : (normalCoord a v x).im = ‖a‖⁻¹ * ⟪x, cross a v⟫_ℝ := by
    rw [← inner_smul_right, ← cross_normalPart]
    rfl
  rw [h5, h6, div_mul_eq_mul_div, div_mul_eq_mul_div]

/-- The number of a field winds round zero as often as the field turns. -/
theorem HasTurns.hasWinding {T f g : ℝ → R3} {k : ℤ} (h : HasTurns T f g k) :
    EmbeddedContact.Ends.HasWinding
      (fun t => normalCoord (T t) (f t) (g t) / normalCoord (T t) (f t) (f t)) 1 k := by
  obtain ⟨θ, hθ, hk, h⟩ := h
  choose h r hr b hg using h
  have h1 : ∀ t, normalCoord (T t) (f t) (g t) / normalCoord (T t) (f t) (f t) =
      r t * Complex.exp (θ t * Complex.I) := fun t => by
    obtain ⟨h2, h3⟩ := normalPart_ne_zero_of_indep (h t)
    rw [normalCoord_self h2, normalCoord_eq h2 (hg t), Complex.ofReal_mul, mul_right_comm,
      mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 (pow_ne_zero 2 (norm_ne_zero_iff.2 h3)))]
  rw [funext h1]
  refine ⟨fun t => ?_, fun t => θ t / (2 * Real.pi), hθ.div_const _, fun t => ?_, ?_⟩
  · exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hr t).ne') (Complex.exp_ne_zero _)
  · have h2 : (2 : ℂ) * Real.pi * (θ t / (2 * Real.pi) : ℝ) = θ t := by
      push_cast
      field_simp
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (hr t).le, h2]
  · have h2 := hk 0
    rw [zero_add] at h2
    rw [← sub_div, h2, add_sub_cancel_left, mul_div_cancel_right₀ _ Real.two_pi_pos.ne']

end BareCurves
