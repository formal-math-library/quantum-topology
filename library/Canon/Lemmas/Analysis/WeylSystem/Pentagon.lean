import Canon.Lemmas.Analysis.WeylSystem.Basic
import Canon.Lemmas.StateIntegral.OperatorPentagon

/-!
# The pentagon relation of the quantum dilogarithm in a Weyl system

For vectors with `ω(u, v) = -1/2π` the functions `Φ_b(· + a)` of the generators satisfy
`Φ(x(u) + a) Φ(x(v) + c) = Φ(x(v) + c) Φ(x(u + v) + a + c) Φ(x(u) + a)`. The inversion relation
turns `Φ(x(-u))` into a Gaussian times the inverse of `Φ(x(u))`.

## Main results

* `WeylSystem.pentagon_shift`
* `WeylSystem.pentagon`
* `WeylSystem.pentagon_fg`
* `WeylSystem.inversion`
-/

open MeasureTheory Filter Topology Complex
open scoped Real BoundedContinuousFunction

noncomputable section

namespace StateIntegral

/-- A translate of Faddeev's function on the real line. -/
def phiShift {b : ℝ} (hb : 0 < b) (a : ℝ) : ℝ →ᵇ ℂ :=
  (phiReal hb).compContinuous ⟨fun x => x + a, by fun_prop⟩

/-- The value of a translate. -/
theorem phiShift_apply {b : ℝ} (hb : 0 < b) (a x : ℝ) :
    phiShift hb a x = faddeevPhi b ((x + a : ℝ) : ℂ) := rfl

/-- The trivial translate. -/
theorem phiShift_zero {b : ℝ} (hb : 0 < b) : phiShift hb 0 = phiReal hb := by
  ext x
  simp [phiShift_apply, phiReal_apply]

/-- The function `x ↦ 1 / Φ_b(x / 2πb)`, Fock and Goncharov's `Φ^ħ` for `ħ = b²`. -/
def fgPhi {b : ℝ} (hb : 0 < b) : ℝ →ᵇ ℂ :=
  star ((phiReal hb).compContinuous ⟨fun x => (2 * π * b)⁻¹ * x, by fun_prop⟩)

/-- The unimodular Gaussian `x ↦ exp (iπx²)`. -/
def phiGaussian : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => exp ((π * x ^ 2 : ℝ) * I))
    (by fun_prop) 1 fun _ => (norm_exp_ofReal_mul_I _).le

/-- The value of the Gaussian. -/
theorem phiGaussian_apply (x : ℝ) : phiGaussian x = exp ((π * x ^ 2 : ℝ) * I) := rfl

/-- The inversion relation of Faddeev's function as bounded continuous functions. -/
theorem phiReal_mul_reflect {b : ℝ} (hb : 0 < b) :
    phiReal hb * (phiReal hb).compContinuous ⟨fun x => (-1) * x, by fun_prop⟩ =
      faddeevPhi b 0 ^ 2 • phiGaussian := by
  ext x
  simp only [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.compContinuous_apply,
    BoundedContinuousFunction.coe_smul, phiReal_apply, ContinuousMap.coe_mk, phiGaussian_apply,
    smul_eq_mul]
  rw [show (((-1) * x : ℝ) : ℂ) = -(x : ℂ) by simp,
    faddeevPhi_mul_neg' hb (by simpa [phiHalfWidth] using phiHalfWidth_pos hb)]
  congr 2
  push_cast
  ring

end StateIntegral

namespace WeylSystem

open StateIntegral

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {ω : LinearMap.BilinForm ℝ E} {W : E → H →L[ℂ] H}
  (hW : WeylSystem ω W) {b : ℝ}

/-- The operator `Φ_b(x(u) + a)`. -/
def phiOp (hb : 0 < b) (u : E) (a : ℝ) : H →L[ℂ] H :=
  (hW.group u).calculus (phiShift hb a)

include hW

/-- `Φ_b(x(u))` without translation. -/
theorem phiOp_zero (hb : 0 < b) (u : E) :
    hW.phiOp hb u 0 = (hW.group u).calculus (phiReal hb) := by
  rw [phiOp, phiShift_zero]

/-- **The pentagon relation with translations.** -/
theorem pentagon_shift (hb : 0 < b) {u v : E} (h : ω u v = -(2 * π)⁻¹) (a c : ℝ) :
    hW.phiOp hb u a * hW.phiOp hb v c =
      hW.phiOp hb v c * hW.phiOp hb (u + v) (a + c) * hW.phiOp hb u a := by
  set hU := (hW.group u).affine 1 a
  set hV := (hW.group v).affine 1 c
  have hU' : hU.calculus (phiReal hb) = hW.phiOp hb u a := by
    rw [phiOp, (hW.group u).calculus_affine]
    congr 1; ext x; simp [phiShift_apply, phiReal_apply]
  have hV' : hV.calculus (phiReal hb) = hW.phiOp hb v c := by
    rw [phiOp, (hW.group v).calculus_affine]
    congr 1; ext x; simp [phiShift_apply, phiReal_apply]
  have hweyl : ∀ (s t : ℝ) (w : H),
      (exp ((a * s : ℝ) * I) • W ((1 * s) • u)) ((exp ((c * t : ℝ) * I) • W ((1 * t) • v)) w) =
        exp (I * s * t / (2 * π)) •
          (exp ((c * t : ℝ) * I) • W ((1 * t) • v)) ((exp ((a * s : ℝ) * I) • W ((1 * s) • u)) w) := by
    intro s t w
    have hk := DFunLike.congr_fun (hW.mul_comm_smul (s • u) (t • v)) w
    simp only [mul_apply_eq_comp, smul_apply] at hk
    simp only [one_mul, smul_apply, map_smul, hk, smul_smul]
    congr 1
    rw [← exp_add, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    simp only [LinearMap.smul_apply, smul_eq_mul, h]
    push_cast
    field_simp
    ring
  have key := operator_pentagon hb hU hV hweyl
  have hS : (weylSum_unitaryGroup hU hV hweyl).calculus (phiReal hb) =
      hW.phiOp hb (u + v) (a + c) := by
    refine ContinuousLinearMap.ext fun w => ?_
    have hi := (weylSum_unitaryGroup hU hV hweyl).intertwine_calculus
      ((hW.group (u + v)).affine 1 (a + c)) (1 : H →L[ℂ] H) (fun t y => ?_) (phiReal hb) w
    · rw [(hW.group (u + v)).calculus_affine] at hi
      rw [phiOp]
      have e : (phiReal hb).compContinuous ⟨fun x => 1 * x + (a + c), by fun_prop⟩ =
          phiShift hb (a + c) := by ext x; simp [phiShift_apply, phiReal_apply]
      rw [e] at hi
      simpa using hi
    · have hk := DFunLike.congr_fun (hW.map_mul (t • v) (t • u)) y
      simp only [mul_apply_eq_comp, smul_apply] at hk
      simp only [one_apply_eq_self, weylSum, one_mul, smul_apply, ContinuousLinearMap.comp_apply,
        map_smul, hk, smul_smul, add_comm (t • v), ← smul_add]
      congr 1
      rw [← exp_add, ← exp_add, ← exp_add]
      congr 1
      simp only [LinearMap.smul_apply, smul_eq_mul, hW.form_swap u v, h]
      push_cast
      field_simp
      ring
  rw [hU', hV', hS] at key
  exact key

/-- **The pentagon relation** of Faddeev's function in a Weyl system. -/
theorem pentagon (hb : 0 < b) {u v : E} (h : ω u v = -(2 * π)⁻¹) :
    (hW.group u).calculus (phiReal hb) * (hW.group v).calculus (phiReal hb) =
      (hW.group v).calculus (phiReal hb) * (hW.group (u + v)).calculus (phiReal hb) *
        (hW.group u).calculus (phiReal hb) := by
  simpa only [hW.phiOp_zero, add_zero] using hW.pentagon_shift hb h 0 0

/-- The operator of `fgPhi` is the adjoint of Faddeev's at the rescaled vector. -/
theorem calculus_fgPhi (hb : 0 < b) (u : E) :
    (hW.group u).calculus (fgPhi hb) =
      star ((hW.group ((2 * π * b)⁻¹ • u)).calculus (phiReal hb)) := by
  rw [hW.calculus_smul_vector, fgPhi, map_star]

/-- **The pentagon relation in Fock and Goncharov's normalisation**, for `ω(u, v) = -2πħ`,
`ħ = b²`. -/
theorem pentagon_fg (hb : 0 < b) {u v : E} (h : ω u v = -(2 * π * b ^ 2)) :
    (hW.group v).calculus (fgPhi hb) * (hW.group u).calculus (fgPhi hb) =
      (hW.group u).calculus (fgPhi hb) * (hW.group (u + v)).calculus (fgPhi hb) *
        (hW.group v).calculus (fgPhi hb) := by
  set k := (2 * π * b)⁻¹ with hk
  have hk' : ω (k • u) (k • v) = -(2 * π)⁻¹ := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h, hk]
    field_simp
  have hp := congrArg star (hW.pentagon hb hk')
  rw [← smul_add, star_mul, star_mul, star_mul, ← mul_assoc] at hp
  simpa only [hW.calculus_fgPhi, ← hk] using hp

/-- **Inversion**: `Φ_b(x(u)) Φ_b(-x(u))` is a multiple of `exp (iπ x(u)²)`. -/
theorem inversion (hb : 0 < b) (u : E) :
    (hW.group u).calculus (phiReal hb) * (hW.group (-u)).calculus (phiReal hb) =
      faddeevPhi b 0 ^ 2 • (hW.group u).calculus phiGaussian := by
  rw [← neg_one_smul ℝ u, hW.calculus_smul_vector, ← _root_.map_mul, phiReal_mul_reflect,
    _root_.map_smul]

end WeylSystem
