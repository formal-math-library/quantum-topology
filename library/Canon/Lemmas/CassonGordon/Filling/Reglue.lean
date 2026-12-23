/-
Changes of coordinates of the punctured tubes about the cores by integral matrices.
-/
import Canon.Lemmas.CassonGordon.Filling.Coordinates
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Regluing the tubes about the cores

An integral matrix `P` acts on a punctured tube about a core through the two angles; invertible
matrices act by diffeomorphisms.  Changing the sign of the second row composes with the
reflection of the height, so that the Jacobian can be made positive without moving the first row.

## Main definitions and results

* `Knot.CassonGordon.Filling.reglue`: the action.
* `Knot.CassonGordon.Filling.exists_reglue_det_pos`: a positive choice with a given first row.
-/

open Metric Set Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot.CassonGordon.Filling

variable {g : ℕ}

/-- The angle along a core. -/
def angle (i : Fin g) (q : E3) : Circle := circleArg (toAxis i q)

/-- The angle about a core. -/
def meridian (i : Fin g) (q : E3) : Circle := circleArg (toCore i q)

/-- The change of angles by an integral matrix, keeping the distance from the core. -/
def reglue (i : Fin g) (P : Matrix (Fin 2) (Fin 2) ℤ) (q : E3) : E3 :=
  torusPoint i (angle i q ^ P 0 0 * meridian i q ^ P 0 1 : Circle)
    (‖toCore i q‖ * (angle i q ^ P 1 0 * meridian i q ^ P 1 1 : Circle))

/-- The punctured tube of radius `ε` about a core. -/
def punctured (i : Fin g) (ε : ℝ) : Set E3 := {q | 0 < ‖toCore i q‖ ∧ ‖toCore i q‖ < ε}

/-- A punctured tube is open. -/
theorem isOpen_punctured (i : Fin g) (ε : ℝ) : IsOpen (punctured i ε) :=
  (isOpen_lt continuous_const (continuous_toCore i).norm).inter
    (isOpen_lt (continuous_toCore i).norm continuous_const)

variable {i : Fin g} {ε : ℝ} {q : E3}

/-- The meridian coordinate does not vanish on a punctured tube. -/
theorem toCore_ne_zero (h : q ∈ punctured i ε) : toCore i q ≠ 0 := norm_pos_iff.1 h.1

/-- The axis is avoided by a thin punctured tube. -/
theorem toAxis_ne_zero (hε : ε ≤ coreRadius g) (h : q ∈ punctured i ε) : toAxis i q ≠ 0 :=
  toAxis_ne_zero_of_norm_toCore_lt (h.2.trans_le hε)

/-- The meridian coordinate of a reglued point. -/
theorem toCore_reglue (hε : ε ≤ coreRadius g) (P : Matrix (Fin 2) (Fin 2) ℤ)
    (h : q ∈ punctured i ε) : toCore i (reglue i P q) =
      ‖toCore i q‖ * (angle i q ^ P 1 0 * meridian i q ^ P 1 1 : Circle) := by
  refine toCore_torusPoint i (Circle.norm_coe _) ?_
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
  exact h.2.trans_le hε

/-- Regluing keeps the distance from the core. -/
theorem norm_toCore_reglue (hε : ε ≤ coreRadius g) (P : Matrix (Fin 2) (Fin 2) ℤ)
    (h : q ∈ punctured i ε) : ‖toCore i (reglue i P q)‖ = ‖toCore i q‖ := by
  rw [toCore_reglue hε P h, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]

/-- Regluing maps a punctured tube to itself. -/
theorem reglue_mem (hε : ε ≤ coreRadius g) (P : Matrix (Fin 2) (Fin 2) ℤ)
    (h : q ∈ punctured i ε) : reglue i P q ∈ punctured i ε := by
  show 0 < _ ∧ _
  rw [norm_toCore_reglue hε P h]
  exact h

/-- The new angle about the core. -/
theorem meridian_reglue (hε : ε ≤ coreRadius g) (P : Matrix (Fin 2) (Fin 2) ℤ)
    (h : q ∈ punctured i ε) :
    meridian i (reglue i P q) = angle i q ^ P 1 0 * meridian i q ^ P 1 1 := by
  rw [meridian, toCore_reglue hε P h, circleArg_ofReal_mul_coe h.1]

/-- The new angle along the core. -/
theorem angle_reglue (hε : ε ≤ coreRadius g) (P : Matrix (Fin 2) (Fin 2) ℤ)
    (h : q ∈ punctured i ε) :
    angle i (reglue i P q) = angle i q ^ P 0 0 * meridian i q ^ P 0 1 := by
  rw [angle, reglue, toAxis_torusPoint]
  refine circleArg_ofReal_mul_coe ?_ _
  have h1 : |((‖toCore i q‖ : ℂ) *
      (angle i q ^ P 1 0 * meridian i q ^ P 1 1 : Circle)).re| < coreRadius g := by
    refine (abs_re_le_norm _).trans_lt ?_
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
    exact h.2.trans_le hε
  linarith [neg_abs_le ((‖toCore i q‖ : ℂ) *
    (angle i q ^ P 1 0 * meridian i q ^ P 1 1 : Circle)).re]

/-- Regluing is an action of matrices. -/
theorem reglue_reglue (hε : ε ≤ coreRadius g) (P Q : Matrix (Fin 2) (Fin 2) ℤ)
    (h : q ∈ punctured i ε) : reglue i P (reglue i Q q) = reglue i (P * Q) q := by
  conv_lhs => rw [reglue]
  rw [norm_toCore_reglue hε Q h, angle_reglue hε Q h, meridian_reglue hε Q h]
  simp only [reglue, Matrix.mul_apply, Fin.sum_univ_two, mul_zpow, ← zpow_mul, zpow_add]
  simp only [mul_comm (Q _ _) (P _ _), mul_mul_mul_comm]

/-- The unit matrix changes nothing. -/
theorem reglue_one (i : Fin g) (q : E3) : reglue i 1 q = q := by
  have h := torusPoint_toCore i q
  rw [← norm_mul_circleArg (toCore i q)] at h
  simpa [reglue, angle, meridian, Matrix.one_apply] using h

/-- An invertible matrix acts bijectively on a punctured tube. -/
theorem reglue_inv_reglue (hε : ε ≤ coreRadius g) {P : Matrix (Fin 2) (Fin 2) ℤ}
    (hP : IsUnit P.det) (h : q ∈ punctured i ε) : reglue i P⁻¹ (reglue i P q) = q := by
  rw [reglue_reglue hε _ _ h, Matrix.nonsing_inv_mul P hP, reglue_one]

/-- The other composite. -/
theorem reglue_reglue_inv (hε : ε ≤ coreRadius g) {P : Matrix (Fin 2) (Fin 2) ℤ}
    (hP : IsUnit P.det) (h : q ∈ punctured i ε) : reglue i P (reglue i P⁻¹ q) = q := by
  rw [reglue_reglue hε _ _ h, Matrix.mul_nonsing_inv P hP, reglue_one]

/-- An integral power is smooth off zero. -/
theorem contDiffAt_zpow {z : ℂ} (hz : z ≠ 0) (n : ℤ) :
    ContDiffAt ℝ ∞ (fun w : ℂ => w ^ n) z := by
  rcases n with k | k
  · simpa using (contDiffAt_id (x := z)).pow k
  · simpa [Pi.inv_def] using ((contDiffAt_id (x := z)).pow (k + 1)).inv (pow_ne_zero _ hz)

/-- The direction, as a complex number, is smooth off zero. -/
theorem contDiffAt_coe_circleArg {z : ℂ} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (fun w : ℂ => (circleArg w : ℂ)) z := by
  have hn : ContDiffAt ℝ ∞ (fun w : ℂ => (‖w‖ : ℂ)) z :=
    ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_norm ℝ hz)
  have h : ContDiffAt ℝ ∞ (fun w : ℂ => w / (‖w‖ : ℂ)) z := by
    simpa only [div_eq_mul_inv, id, Pi.inv_def, Pi.mul_def] using
      (contDiffAt_id (𝕜 := ℝ) (x := z)).mul
        (hn.inv (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with w hw using coe_circleArg hw

/-- Regluing is smooth on a punctured tube. -/
theorem contDiffAt_reglue (hε : ε ≤ coreRadius g) (P : Matrix (Fin 2) (Fin 2) ℤ)
    (h : q ∈ punctured i ε) : ContDiffAt ℝ ∞ (reglue i P) q := by
  have hax := toAxis_ne_zero hε h
  have hco := toCore_ne_zero h
  have hA : ContDiffAt ℝ ∞ (fun p => (angle i p : ℂ)) q :=
    (contDiffAt_coe_circleArg hax).comp q (contDiff_toAxis i).contDiffAt
  have hM : ContDiffAt ℝ ∞ (fun p => (meridian i p : ℂ)) q :=
    (contDiffAt_coe_circleArg hco).comp q (contDiffAt_toCore i hax)
  have hpow : ∀ a b : ℤ, ContDiffAt ℝ ∞
      (fun p => ((angle i p ^ a * meridian i p ^ b : Circle) : ℂ)) q := fun a b => by
    simpa only [Circle.coe_mul, Circle.coe_zpow, Function.comp_def] using
      ((contDiffAt_zpow (Circle.coe_ne_zero _) a).comp q hA).mul
        ((contDiffAt_zpow (Circle.coe_ne_zero _) b).comp q hM)
  have hw : ContDiffAt ℝ ∞ (fun p => (‖toCore i p‖ : ℂ) *
      (angle i p ^ P 1 0 * meridian i p ^ P 1 1 : Circle)) q :=
    (ofRealCLM.contDiff.contDiffAt.comp q ((contDiffAt_toCore i hax).norm ℝ hco)).mul (hpow _ _)
  exact ((contDiff_torusPoint i).contDiffAt.comp q ((hpow (P 0 0) (P 0 1)).prodMk hw) :)

/-- A punctured tube is connected. -/
theorem isPreconnected_punctured (i : Fin g) (hε : ε ≤ coreRadius g) :
    IsPreconnected (punctured i ε) := by
  have h : punctured i ε = (fun x : (ℝ × ℝ) × ℝ => torusPoint i (Circle.exp x.1.1)
      ((x.2 : ℂ) * Circle.exp x.1.2)) '' (univ ×ˢ Ioo 0 ε) := by
    ext q
    constructor
    · intro hq
      refine ⟨(((toAxis i q).arg, (toCore i q).arg), ‖toCore i q‖), ⟨mem_univ _, hq⟩, ?_⟩
      change torusPoint i (circleArg (toAxis i q)) ((‖toCore i q‖ : ℂ) * circleArg (toCore i q)) = q
      rw [norm_mul_circleArg, torusPoint_toCore]
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      have hn : ‖(x.2 : ℂ) * Circle.exp x.1.2‖ = x.2 := by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
      show 0 < _ ∧ _
      rw [toCore_torusPoint i (Circle.norm_coe _) (by rw [hn]; exact hx.2.trans_le hε), hn]
      exact hx
  rw [h]
  refine (isPreconnected_univ.prod isPreconnected_Ioo).image _ (Continuous.continuousOn ?_)
  exact (contDiff_torusPoint (n := 0) i).continuous.comp
    ((by fun_prop : Continuous fun x : (ℝ × ℝ) × ℝ =>
      (((Circle.exp x.1.1 : Circle) : ℂ), (x.2 : ℂ) * (Circle.exp x.1.2 : Circle))))

/-- The reflection of the height. -/
def flipHeight : E3 →L[ℝ] E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => (![1, 1, -1] k : ℝ) • EuclideanSpace.proj k)

/-- The reflection of the height reverses orientation. -/
theorem det_flipHeight : flipHeight.det = -1 := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis (flipHeight : E3 →ₗ[ℝ] E3) =
      Matrix.diagonal ![1, 1, -1] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [LinearMap.toMatrix_apply, flipHeight, Matrix.diagonal]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, h, Matrix.det_diagonal, Fin.prod_univ_three]
  simp

/-- The reflection of the height conjugates the position in the meridian half-plane. -/
theorem flipHeight_torusPoint (i : Fin g) (a w : ℂ) :
    flipHeight (torusPoint i a w) = torusPoint i a ((starRingEnd ℂ) w) := by
  ext k
  fin_cases k <;> simp [flipHeight, torusPoint]

/-- The Jacobian of an invertible regluing is non-zero. -/
theorem det_fderiv_reglue_ne_zero (hε : ε ≤ coreRadius g) {P : Matrix (Fin 2) (Fin 2) ℤ}
    (hP : IsUnit P.det) (h : q ∈ punctured i ε) : (fderiv ℝ (reglue i P) q).det ≠ 0 := by
  have h1 := (contDiffAt_reglue hε P h).differentiableAt (by simp)
  have h2 := (contDiffAt_reglue hε P⁻¹ (reglue_mem hε P h)).differentiableAt (by simp)
  have heq : reglue i P⁻¹ ∘ reglue i P =ᶠ[𝓝 q] id := by
    filter_upwards [(isOpen_punctured i ε).mem_nhds h] with p hp using reglue_inv_reglue hε hP hp
  have h3 := heq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp q h2 h1, fderiv_id] at h3
  intro h0
  have h4 := congrArg ContinuousLinearMap.det h3
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    ContinuousLinearMap.coe_id, LinearMap.det_id] at h4 h0
  rw [h0, mul_zero] at h4
  exact zero_ne_one h4

/-- **A positive regluing with a given first row.** -/
theorem exists_reglue_det_pos (i : Fin g) (hε : ε ≤ coreRadius g)
    {P : Matrix (Fin 2) (Fin 2) ℤ} (hP : IsUnit P.det) :
    ∃ P' : Matrix (Fin 2) (Fin 2) ℤ, P' 0 = P 0 ∧ IsUnit P'.det ∧
      ∀ q ∈ punctured i ε, 0 < (fderiv ℝ (reglue i P') q).det := by
  have hcont : ContinuousOn (fun q => (fderiv ℝ (reglue i P) q).det) (punctured i ε) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (ContDiffOn.continuousOn_fderiv_of_isOpen (fun q hq =>
        (contDiffAt_reglue hε P hq).contDiffWithinAt) (isOpen_punctured i ε) (by simp))
  by_cases hneg : ∀ q ∈ punctured i ε, 0 < (fderiv ℝ (reglue i P) q).det
  · exact ⟨P, rfl, hP, hneg⟩
  push Not at hneg
  obtain ⟨q₀, hq₀, hle⟩ := hneg
  have hall : ∀ q ∈ punctured i ε, (fderiv ℝ (reglue i P) q).det < 0 := fun q hq => by
    by_contra hge
    obtain ⟨r, hr, hr0⟩ := (isPreconnected_punctured i hε).intermediate_value hq₀ hq hcont
      ⟨hle, not_lt.1 hge⟩
    exact det_fderiv_reglue_ne_zero hε hP hr hr0
  set D : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![1, -1]
  refine ⟨D * P, ?_, ?_, fun q hq => ?_⟩
  · funext k
    simp [D, Matrix.diagonal_mul]
  · rw [Matrix.det_mul]
    exact IsUnit.mul (by simp [D, Matrix.det_diagonal]) hP
  have heq : reglue i (D * P) =ᶠ[𝓝 q] flipHeight ∘ reglue i P := by
    filter_upwards [(isOpen_punctured i ε).mem_nhds hq] with p hp
    simp only [Function.comp_apply, reglue, flipHeight_torusPoint, map_mul, conj_ofReal,
      ← Circle.coe_inv_eq_conj, D, Matrix.diagonal_mul]
    simp [mul_comm]
  rw [heq.fderiv_eq, fderiv_comp q flipHeight.differentiableAt
    ((contDiffAt_reglue hε P hq).differentiableAt (by simp)), ContinuousLinearMap.fderiv]
  show 0 < LinearMap.det ((flipHeight : E3 →ₗ[ℝ] E3).comp (fderiv ℝ (reglue i P) q : E3 →ₗ[ℝ] E3))
  rw [LinearMap.det_comp, show LinearMap.det (flipHeight : E3 →ₗ[ℝ] E3) = -1 from det_flipHeight]
  linarith [show LinearMap.det (fderiv ℝ (reglue i P) q : E3 →ₗ[ℝ] E3) < 0 from hall q hq]

end Knot.CassonGordon.Filling
