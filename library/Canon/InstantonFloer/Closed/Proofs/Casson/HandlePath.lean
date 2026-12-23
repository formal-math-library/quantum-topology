/-
Paths in the maximal tori of SU(2) and their twists.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.PadTwo
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Tuples on two axes

Rotations about a fixed axis give commuting elements of `SU(2)`; the one-parameter subgroup of
such a rotation is that of the axis.  Two new handles carrying rotations about two different axes
are moved from the form of the first handlebody to that of the second by four twists whose times
depend continuously on the angle.

## Main definitions

* `FarTopology.InstantonClosed.Casson.axisRotation`: the rotation by an angle about an axis.
* `FarTopology.InstantonClosed.Casson.handleTwists`: the four curves.
* `FarTopology.InstantonClosed.Casson.handleTimes`: their times.
* `FarTopology.InstantonClosed.Casson.handlePath`: the two handles along the twists.

## Main statements

* `FarTopology.InstantonClosed.Casson.layerWord_handleTwists`
* `FarTopology.InstantonClosed.Casson.isIrreducibleTuple_handlePath`
-/

noncomputable section

open Matrix SU2Rep Canon.CassonHeegaard
open scoped ContDiff

namespace FarTopology.InstantonClosed.Casson

variable {g : ℕ}

/-- The rotation by the angle `α` about the axis carried by `k` to the diagonal one. -/
def axisRotation (k : SUTwoGroup) (α : ℝ) : SUTwoGroup :=
  k⁻¹ * su2Diag (Complex.exp ((α : ℂ) * Complex.I))
    (by rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]) * k

/-- Rotations about one axis add. -/
theorem axisRotation_mul (k : SUTwoGroup) (α β : ℝ) :
    axisRotation k α * axisRotation k β = axisRotation k (α + β) := by
  have e : ∀ A B : SUTwoGroup, k⁻¹ * A * k * (k⁻¹ * B * k) = k⁻¹ * (A * B) * k := fun A B => by
    group
  rw [axisRotation, axisRotation, axisRotation, e, su2Diag_mul]
  congr 2
  refine su2Diag_congr ?_
  rw [← Complex.exp_add, ← add_mul, Complex.ofReal_add]

/-- The rotation by the angle zero. -/
@[simp]
theorem axisRotation_zero (k : SUTwoGroup) : axisRotation k 0 = 1 := by
  rw [axisRotation, su2Diag_congr (w := 1) (hw := by simp) (by simp), su2Diag_one]
  group

/-- The inverse rotation. -/
theorem inv_axisRotation (k : SUTwoGroup) (α : ℝ) :
    (axisRotation k α)⁻¹ = axisRotation k (-α) :=
  inv_eq_of_mul_eq_one_right (by rw [axisRotation_mul, add_neg_cancel, axisRotation_zero])

/-- Rotations about one axis commute. -/
theorem commute_axisRotation (k : SUTwoGroup) (α β : ℝ) :
    Commute (axisRotation k α) (axisRotation k β) := by
  rw [Commute, SemiconjBy, axisRotation_mul, axisRotation_mul, add_comm]

/-- The one-parameter subgroup of a rotation. -/
theorem twistPower_axisRotation (k : SUTwoGroup) (t α : ℝ) :
    twistPower t (axisRotation k α) = axisRotation k (t * Real.sin α) := by
  have hk : k * axisRotation k α * k⁻¹ = su2Diag (Complex.exp ((α : ℂ) * Complex.I))
      (by rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]) := by
    rw [axisRotation]; group
  rw [twistPower_eq _ hk, axisRotation]
  congr 2
  exact su2Diag_congr (by rw [Complex.exp_ofReal_mul_I_im])

/-- Every element is a rotation about some axis. -/
theorem exists_axisRotation_eq (A : SUTwoGroup) : ∃ k α, axisRotation k α = A := by
  obtain ⟨k, hk⟩ := exists_conj_eq_su2Diag A
  refine ⟨k, (upperEigenvalue A).arg, ?_⟩
  have hnorm : ‖upperEigenvalue A‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq,
      normSq_upperEigenvalue]
  rw [axisRotation, su2Diag_congr (w := upperEigenvalue A) (hw := normSq_upperEigenvalue A)
    (by simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I (upperEigenvalue A)), ← hk]
  group

/-- The entries of a rotation are smooth in the angle. -/
theorem contDiff_axisRotation (k : SUTwoGroup) {n : WithTop ℕ∞} (i j : Fin 2) :
    ContDiff ℝ n fun α => (axisRotation k α : Matrix (Fin 2) (Fin 2) ℂ) i j := by
  have he : ContDiff ℝ n fun α : ℝ => Complex.exp ((α : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hd : ∀ a b : Fin 2, ContDiff ℝ n fun α : ℝ =>
      Matrix.diagonal ![Complex.exp ((α : ℂ) * Complex.I),
        (starRingEnd ℂ) (Complex.exp ((α : ℂ) * Complex.I))] a b := fun a b => by
    fin_cases a <;> fin_cases b
    · simpa using he
    · simpa using contDiff_const
    · simpa using contDiff_const
    · exact Complex.conjCLE.contDiff.comp he
  simp only [axisRotation, Submonoid.coe_mul, coe_su2Diag, Matrix.mul_apply, Fin.sum_univ_two]
  exact (((contDiff_const.mul (hd 0 0)).add (contDiff_const.mul (hd 1 0))).mul
    contDiff_const).add (((contDiff_const.mul (hd 0 1)).add (contDiff_const.mul (hd 1 1))).mul
    contDiff_const)

/-- Rotations about one axis depend continuously on the angle. -/
theorem continuous_axisRotation (k : SUTwoGroup) : Continuous (axisRotation k) :=
  continuous_induced_rng.2 (continuous_pi fun i => continuous_pi fun j =>
    (contDiff_axisRotation k (n := 0) i j).continuous)

/-- An axis away from the diagonal one. -/
def tiltedAxis : SUTwoGroup :=
  su2Mk ((3 / 5 : ℝ) : ℂ) ((4 / 5 : ℝ) : ℂ)
    (by rw [Complex.normSq_ofReal, Complex.normSq_ofReal]; norm_num)

/-- Rotations about the two axes by angles which are no multiples of a half turn do not
commute. -/
theorem not_commute_axisRotation {α β : ℝ} (hα : Real.sin α ≠ 0) (hβ : Real.sin β ≠ 0) :
    ¬Commute (axisRotation 1 α) (axisRotation tiltedAxis β) := by
  intro h
  have key : ∀ (p q : ℝ) (hpq : (Complex.normSq (p : ℂ) : ℂ) + Complex.normSq (q : ℂ) = 1),
      Commute (axisRotation 1 α) (axisRotation (su2Mk (p : ℂ) (q : ℂ) hpq) β) →
        p * q * (Real.sin α * Real.sin β) = 0 := by
    intro p q hpq hc
    have h' := congrFun (congrFun (congrArg Subtype.val hc.eq) 0) 1
    simp [axisRotation, su2Diag, su2Mk, coe_inv_su2, Matrix.mul_apply, Matrix.star_apply,
      Complex.ext_iff, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h'
    linarith [h'.1, h'.2]
  exact mul_ne_zero hα hβ (by linarith [key _ _ _ h])

/-- The axis of each of the two new handles. -/
def handleAxis : Fin 2 → SUTwoGroup :=
  ![1, tiltedAxis]

/-- The twists along the two curves of each of the two new handles. -/
def handleTwists (g : ℕ) : Fin 4 → TwistCurve (g + 1 + 1) :=
  ![.first (Fin.last g).castSucc, .second (Fin.last g).castSucc, .first (Fin.last (g + 1)),
    .second (Fin.last (g + 1))]

/-- Their times for the angle `α`. -/
def handleTimes (α : ℝ) : Fin 4 → ℝ :=
  ![-(Real.sinc α)⁻¹, (Real.sinc α)⁻¹, -(Real.sinc α)⁻¹, (Real.sinc α)⁻¹]

/-- The two handles with rotations by `α` after the fraction `τ` of the twists. -/
def handlePath (α τ : ℝ) : SUTwoTuple (Fin 2 × Fin 2) := fun j =>
  ![axisRotation (handleAxis j.1) (α - τ * (Real.sinc α)⁻¹ * Real.sin (τ * α)),
    axisRotation (handleAxis j.1) (τ * α)] j.2

/-- **The twists move the handles along their path.** -/
theorem layerWord_handleTwists {α : ℝ} (hα : Real.sinc α ≠ 0) (τ : ℝ)
    (x : SUTwoTuple (Fin g × Fin 2)) :
    layerWord (handleTwists g) (τ • handleTimes α) (padTwo x (handlePath α 0)) =
      padTwo x (handlePath α τ) := by
  have hs : (Real.sinc α)⁻¹ * Real.sin α = α := by
    by_cases h : α = 0
    · simp [h]
    · rw [Real.sinc_of_ne_zero h] at hα ⊢
      field_simp
      have : Real.sin α ≠ 0 := fun h0 => hα (by simp [h0])
      field_simp
  have hne : (Fin.last g).castSucc ≠ Fin.last (g + 1) := Fin.castSucc_ne_last _
  funext ⟨i, l⟩
  simp only [handleTwists, handleTimes, layerWord_succ, layerWord_nil, twistFlow, twistMove,
    curveValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.smul_apply, smul_eq_mul,
    Function.update_apply, Prod.mk.injEq, hne.symm, and_false, if_false,
    and_self, if_true, zero_ne_one, one_ne_zero, padTwo_castSucc_last, padTwo_last, handlePath,
    Matrix.cons_val_one, twistPower_axisRotation, inv_axisRotation, axisRotation_mul,
    axisRotation_zero, zero_mul, sub_zero, neg_mul, mul_neg, neg_neg, one_mul, mul_assoc, hs,
    and_true]
  induction i using Fin.lastCases with
  | last => fin_cases l <;> simp [handlePath, sub_eq_add_neg, mul_assoc]
  | cast i =>
    induction i using Fin.lastCases with
    | last => fin_cases l <;> simp [hne, handlePath, sub_eq_add_neg, mul_assoc]
    | cast i => simp [Fin.castSucc_ne_last]

/-- Both handles of the path are abelian, so their relation holds. -/
theorem relatorValue_handlePath (α τ : ℝ) : relatorValue (handlePath α τ) = 1 := by
  rw [← relator_eq_relatorValue]
  have h : ∀ k a b, axisRotation k a * axisRotation k b * (axisRotation k a)⁻¹ *
      (axisRotation k b)⁻¹ = 1 := fun k a b => by
    rw [(commute_axisRotation k a b).eq]; group
  simp [WittenVolume.relator, WittenVolume.handle, List.ofFn_succ, handlePath, h]

/-- Along the twists of a quarter turn the two handles do not commute. -/
theorem isIrreducibleTuple_handlePath {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    IsIrreducibleTuple (handlePath (Real.pi / 2) τ) := by
  refine (Canon.CassonHeegaard.isIrreducibleTuple_iff _).2 ?_
  rcases hτ.1.eq_or_lt with rfl | hpos
  · exact ⟨(0, 0), (1, 0), fun h => not_commute_axisRotation (α := Real.pi / 2)
      (β := Real.pi / 2) (by simp) (by simp) (by simpa [handlePath, handleAxis, Commute,
        SemiconjBy] using h)⟩
  · have hs : Real.sin (τ * (Real.pi / 2)) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos, hτ.2])).ne'
    exact ⟨(0, 1), (1, 1), fun h => not_commute_axisRotation hs hs
      (by simpa [handlePath, handleAxis, Commute, SemiconjBy] using h)⟩

end FarTopology.InstantonClosed.Casson

end
