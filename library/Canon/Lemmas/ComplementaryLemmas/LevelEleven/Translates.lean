import Canon.Lemmas.ComplementaryLemmas.LevelEleven.QExpansion
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.TraceTranslate
import Canon.NumberTheory.ModularForms.AdelicLevel
import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule

/-!
# Translates of the cusp form of level eleven

Let `f` be the cusp form of weight two and level `11`. The Atkin–Lehner matrices of level `11`
multiply it by `-1`. At level `22`, those at the prime `2` carry `2 f(2τ)` to `f(τ)`.

## Main results

* `ComplementaryLemmas.LevelEleven.form_slash_eleven`
* `ComplementaryLemmas.LevelEleven.doubled_slash_two`
-/

noncomputable section

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace ComplementaryLemmas.LevelEleven

/-- A cusp form for a group as a cusp form for a subgroup. -/
def restrict {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (h : Γ' ≤ Γ) (f : CuspForm Γ k) :
    CuspForm Γ' k where
  toFun := f
  slash_action_eq' γ hγ := f.slash_action_eq' γ (h hγ)
  holo' := f.holo'
  zero_at_cusps' hc := f.zero_at_cusps' (hc.mono h)

/-- The matrix with rows `(a, b)` and `(c, d)`. -/
def matrixOf (a b c d : ℤ) (h : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of, h]⟩

theorem val_mapGL_matrixOf (a b c d : ℤ) (h : a * d - b * c = 1) :
    (mapGL ℝ (matrixOf a b c d h)).val = !![(a : ℝ), b; c, d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem form_slash_matrixOf {a b c d : ℤ} (h : a * d - b * c = 1) (hc : 11 ∣ c) :
    ⇑form ∣[(2 : ℤ)] mapGL ℝ (matrixOf a b c d h) = ⇑form :=
  form.slash_action_eq' _ ⟨_, Gamma0_mem.2 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hc), rfl⟩

/-- The Atkin–Lehner matrices of level `11` multiply the form by `-1`. -/
theorem form_slash_eleven {W : GL (Fin 2) ℝ} {x y z w : ℤ} (h : 11 * x * w - y * z = 1)
    (hW : W.val = !![11 * (x : ℝ), y; 11 * z, 11 * w]) : ⇑form ∣[(2 : ℤ)] W = -⇑form := by
  have h' : z * -y - w * (-(11 * x)) = 1 := by linear_combination h
  have hα := WeightTwoPeriods.map_atkinLehnerMatrix 11
  set α := (ModularForm.atkinLehnerMatrix 11).map (Rat.castHom ℝ)
  have hW' : W = α * mapGL ℝ (matrixOf z w (-(11 * x)) (-y) h') := by
    refine Units.ext ?_
    rw [hW, Units.val_mul, hα, val_mapGL_matrixOf]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  rw [hW', SlashAction.slash_mul, form_slash_fricke (by simpa using hα), SlashAction.neg_slash,
    form_slash_matrixOf h' (dvd_neg.2 (dvd_mul_right _ _))]

/-- The matrix `(2 0; 0 1)`. -/
def double : GL (Fin 2) ℝ := (ModularForm.degeneracyMatrix 2).map (Rat.castHom ℝ)

theorem val_double : double.val = !![2, 0; 0, 1] := by
  simpa using! WeightTwoPeriods.map_degeneracyMatrix 2

/-- At level `22` the Atkin–Lehner matrices at `2` carry `2 f(2τ)` to `f(τ)`. -/
theorem doubled_slash_two {W : GL (Fin 2) ℝ} {x y z w : ℤ} (h : 2 * x * w - 11 * y * z = 1)
    (hW : W.val = !![2 * (x : ℝ), y; 22 * z, 2 * w]) :
    (⇑form ∣[(2 : ℤ)] double) ∣[(2 : ℤ)] W = ⇑form := by
  have h' : 2 * x * w - y * (11 * z) = 1 := by linear_combination h
  have hW' : (double * W).val = (2 : ℝ) • (mapGL ℝ (matrixOf (2 * x) y (11 * z) w h')).val := by
    rw [Units.val_mul, val_double, hW, val_mapGL_matrixOf]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]; ring
  rw [← SlashAction.slash_mul, WeightTwoPeriods.slash_eq_of_smul hW',
    form_slash_matrixOf h' (dvd_mul_right _ _)]

/-- The value of the translate of the form is `2 f(2τ)`. -/
theorem doubled_apply (τ : ℍ) : (⇑form ∣[(2 : ℤ)] double) τ = 2 * form (double • τ) := by
  have h : 0 < double.det.val := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, val_double, Matrix.det_fin_two_of]
    norm_num
  rw [ModularForm.slash_apply, σ, if_pos h, ContinuousAlgEquiv.refl_apply, abs_of_pos h,
    Matrix.GeneralLinearGroup.val_det_apply]
  simp [val_double, denom, mul_comm]

end ComplementaryLemmas.LevelEleven
