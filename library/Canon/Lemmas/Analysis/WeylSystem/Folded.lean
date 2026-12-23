import Canon.Lemmas.Analysis.WeylSystem.Pentagon
import Canon.Lemmas.StateIntegral.PairShift
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Folded pentagon relations of the quantum dilogarithm

For `ω(u, v) = -1/2π` repeated pentagons give relations between `Φ(x(u))` and symmetric products of
real translates of `Φ(x(v))`. They continue holomorphically to imaginary translations, where the
products are `Φ_{b/√2}(√2 x(v))` and `Φ_{b/√3}(√3 x(v))`: these are the hexagon and the octagon
relations of the doubly and triply laced rank two mutation periods.

## Main results

* `WeylSystem.folded_two`, `WeylSystem.folded_two'`
* `WeylSystem.folded_three`, `WeylSystem.folded_three'`
* `WeylSystem.folded_two_fg`, `WeylSystem.folded_two_fg'`
* `WeylSystem.folded_three_fg`, `WeylSystem.folded_three_fg'`
-/

open Filter Topology Complex
open scoped Real BoundedContinuousFunction

noncomputable section

namespace StateIntegral

section Fold

variable {M : Type*} [Monoid M]

/-- Two pentagons moving one element past a pair. -/
theorem fold_two {p x₁ x₂ a₁ a₂ a₁₂ : M} (h₁ : p * x₁ = x₁ * a₁ * p) (h₂ : p * x₂ = x₂ * a₂ * p)
    (h : a₁ * x₂ = x₂ * a₁₂ * a₁) : p * (x₁ * x₂) = x₁ * x₂ * a₁₂ * (a₁ * a₂) * p := by
  rw [← mul_assoc, h₁, mul_assoc (x₁ * a₁), h₂]
  simp only [← mul_assoc]
  rw [mul_assoc x₁ a₁ x₂, h]
  simp only [← mul_assoc]

/-- Two pentagons moving a pair past one element. -/
theorem fold_two' {p₁ p₂ x q₁ q₂ m : M} (h₁ : p₁ * x = x * q₁ * p₁) (h₂ : p₂ * x = x * q₂ * p₂)
    (h : p₁ * q₂ = q₂ * m * p₁) : p₁ * p₂ * x = x * (q₁ * q₂) * m * (p₁ * p₂) := by
  rw [mul_assoc, h₂]
  simp only [← mul_assoc]
  rw [h₁, mul_assoc (x * q₁) p₁ q₂, h]
  simp only [← mul_assoc]

/-- Moving one element past a triple. -/
theorem fold_three {p x₁ x₂₃ a₁ a₂ a₃ A₂₃ A a₁₂ a₁₃ m : M} (h₁ : p * x₁ = x₁ * a₁ * p)
    (h₂₃ : p * x₂₃ = x₂₃ * A₂₃ * (a₂ * a₃) * p) (h : a₁ * x₂₃ = x₂₃ * A * (a₁₂ * a₁₃) * a₁)
    (hm : a₁ * A₂₃ = A₂₃ * m * a₁) :
    p * (x₁ * x₂₃) = x₁ * x₂₃ * A * (a₁₂ * a₁₃ * A₂₃) * m * (a₁ * (a₂ * a₃)) * p := by
  rw [← mul_assoc, h₁, mul_assoc (x₁ * a₁), h₂₃]
  simp only [← mul_assoc]
  rw [mul_assoc x₁ a₁ x₂₃, h]
  simp only [← mul_assoc]
  rw [mul_assoc (x₁ * x₂₃ * A * a₁₂ * a₁₃) a₁ A₂₃, hm]
  simp only [← mul_assoc]

/-- Moving a triple past one element. -/
theorem fold_three' {p₁ p₂₃ x q₁ q₂₃ m₂₃ r m₁₂ m₁₃ m : M} (h₁ : p₁ * x = x * q₁ * p₁)
    (h₂₃ : p₂₃ * x = x * q₂₃ * m₂₃ * p₂₃) (h : p₁ * q₂₃ = q₂₃ * r * (m₁₂ * m₁₃) * p₁)
    (hm : p₁ * m₂₃ = m₂₃ * m * p₁) :
    p₁ * p₂₃ * x = x * (q₁ * q₂₃) * r * (m₁₂ * m₁₃ * m₂₃) * m * (p₁ * p₂₃) := by
  rw [mul_assoc, h₂₃]
  simp only [← mul_assoc]
  rw [h₁, mul_assoc (x * q₁) p₁ q₂₃, h]
  simp only [← mul_assoc]
  rw [mul_assoc (x * q₁ * q₂₃ * r * m₁₂ * m₁₃) p₁ m₂₃, hm]
  simp only [← mul_assoc]

end Fold

/-- Two holomorphic functions on a symmetric strip which agree on the real line agree. -/
theorem eqOn_strip_of_eq_real {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {h : ℝ} (hh : 0 < h) {f g : ℂ → X}
    (hf : DifferentiableOn ℂ f {z | |z.im| < h}) (hg : DifferentiableOn ℂ g {z | |z.im| < h})
    (heq : ∀ t : ℝ, f t = g t) : Set.EqOn f g {z | |z.im| < h} := by
  have ho : IsOpen {z : ℂ | |z.im| < h} :=
    isOpen_lt (continuous_abs.comp continuous_im) continuous_const
  have hc : Convex ℝ {z : ℂ | |z.im| < h} := by
    have : {z : ℂ | |z.im| < h} = imLm ⁻¹' Set.Ioo (-h) h := by ext; simp [abs_lt]
    rw [this]
    exact (convex_Ioo _ _).linear_preimage _
  refine (hf.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd ho)
    hc.isPreconnected (z₀ := 0) (by simpa using hh) ?_
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht => by
        simpa using ht⟩
  exact ht.frequently (Frequently.of_forall heq)

/-- At a real shift a pair is the product of two translates. -/
theorem pairShift_ofReal {b : ℝ} (hb : 0 < b) (t : ℝ) :
    pairShift hb t = phiShift hb t * phiShift hb (-t) := by
  ext x
  rw [pairShift_apply hb (by simpa using phiHalfWidth_pos hb),
    BoundedContinuousFunction.mul_apply, phiShift_apply, phiShift_apply]
  push_cast
  rw [← sub_eq_add_neg]

end StateIntegral

namespace WeylSystem

open StateIntegral

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {ω : LinearMap.BilinForm ℝ E} {W : E → H →L[ℂ] H}
  (hW : WeylSystem ω W) {b : ℝ}

/-- The operator `Φ_b(x(u) + α) Φ_b(x(u) - α)`, also for complex `α` in the strip. -/
def pairOp (hb : 0 < b) (u : E) (α : ℂ) : H →L[ℂ] H :=
  (hW.group u).calculus (pairShift hb α)

include hW

/-- At a real shift the pair operator is a product. -/
theorem pairOp_ofReal (hb : 0 < b) (u : E) (t : ℝ) :
    hW.pairOp hb u t = hW.phiOp hb u t * hW.phiOp hb u (-t) := by
  rw [pairOp, pairShift_ofReal, _root_.map_mul]
  rfl

/-- The pair operator is holomorphic in the shift. -/
theorem differentiableOn_pairOp (hb : 0 < b) (u : E) :
    DifferentiableOn ℂ (hW.pairOp hb u) {α : ℂ | |α.im| < phiHalfWidth b} := by
  let L : (ℝ →ᵇ ℂ) →L[ℂ] (H →L[ℂ] H) :=
    (hW.group u).calculus.toAlgHom.toLinearMap.mkContinuous 1 fun f => by
      rw [one_mul]
      exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v =>
        (hW.group u).norm_calculus_apply_le f v
  exact L.differentiable.comp_differentiableOn (differentiableOn_pairShift hb)

/-- The pentagon with the sum named. -/
theorem pentagon_shift' (hb : 0 < b) {u v w : E} (hw : u + v = w) (h : ω u v = -(2 * π)⁻¹)
    {a c d : ℝ} (hd : a + c = d) :
    hW.phiOp hb u a * hW.phiOp hb v c =
      hW.phiOp hb v c * hW.phiOp hb w d * hW.phiOp hb u a := by
  subst hw hd
  exact hW.pentagon_shift hb h a c

/-- A translate moved past two. -/
theorem folded_two_real (hb : 0 < b) {u v : E} (h : ω u v = -(2 * π)⁻¹) (a t : ℝ) :
    hW.phiOp hb u a * (hW.phiOp hb v t * hW.phiOp hb v (-t)) =
      hW.phiOp hb v t * hW.phiOp hb v (-t) * hW.phiOp hb (u + (2 : ℝ) • v) a *
        (hW.phiOp hb (u + v) (a + t) * hW.phiOp hb (u + v) (a + -t)) * hW.phiOp hb u a :=
  fold_two (hW.pentagon_shift hb h a t) (hW.pentagon_shift hb h a (-t))
    (hW.pentagon_shift' hb (by rw [two_smul, add_assoc]) (by simp [hW.alt, h]) (by ring))

/-- Two translates moved past one. -/
theorem folded_two_real' (hb : 0 < b) {u v : E} (h : ω u v = -(2 * π)⁻¹) (t c : ℝ) :
    hW.phiOp hb u t * hW.phiOp hb u (-t) * hW.phiOp hb v c =
      hW.phiOp hb v c * (hW.phiOp hb (u + v) (t + c) * hW.phiOp hb (u + v) (-t + c)) *
        hW.phiOp hb ((2 : ℝ) • u + v) c * (hW.phiOp hb u t * hW.phiOp hb u (-t)) :=
  fold_two' (hW.pentagon_shift hb h t c) (hW.pentagon_shift hb h (-t) c)
    (hW.pentagon_shift' hb (by rw [two_smul, add_assoc]) (by simp [hW.alt, h]) (by ring))

/-- Scaling a vector by `√p` and the parameter by `1/√p`. -/
theorem calculus_scaled (w : E) (b' : ℝ) (hb' : 0 < b') (r : ℝ) :
    (hW.group w).calculus ((phiReal hb').compContinuous ⟨fun x => r * x, by fun_prop⟩) =
      (hW.group (r • w)).calculus (phiReal hb') :=
  (hW.calculus_smul_vector r w _).symm

/-- The pair operator at `ib/4`. -/
theorem pairOp_quarter (hb : 0 < b) (w : E) :
    hW.pairOp hb w ((b / 4 : ℝ) * I) =
      (hW.group (Real.sqrt 2 • w)).calculus
        (phiReal (div_pos hb (Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2)))) := by
  rw [← hW.calculus_scaled, pairOp]
  congr 1
  ext x
  rw [pairShift_quarter hb]
  rfl

/-- The pair operator at `ib/3` times the middle factor. -/
theorem pairOp_third (hb : 0 < b) (w : E) :
    hW.phiOp hb w 0 * hW.pairOp hb w ((b / 3 : ℝ) * I) =
      (hW.group (Real.sqrt 3 • w)).calculus
        (phiReal (div_pos hb (Real.sqrt_pos.2 (three_pos : (0 : ℝ) < 3)))) := by
  rw [← hW.calculus_scaled, pairOp, phiOp, ← _root_.map_mul]
  congr 1
  ext x
  rw [BoundedContinuousFunction.mul_apply, phiShift_apply, add_zero, mul_comm,
    pairShift_third hb]
  rfl

/-- **The hexagon relation**, one long root past a short one: for `ω(u, v) = -1/2π`,
`Φ_b(u) Φ'(v) = Φ'(v) Φ_b(u + 2v) Φ'(u + v) Φ_b(u)`, `Φ'(w) = Φ_{b/√2}(√2 x(w))`. -/
theorem folded_two (hb : 0 < b) {u v : E} (h : ω u v = -(2 * π)⁻¹) :
    let F : E → H →L[ℂ] H := fun w => (hW.group (Real.sqrt 2 • w)).calculus
      (phiReal (div_pos hb (Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2))))
    let P : E → H →L[ℂ] H := fun w => (hW.group w).calculus (phiReal hb)
    P u * F v = F v * P (u + (2 : ℝ) • v) * F (u + v) * P u := by
  intro F P
  have hi : |(((b / 4 : ℝ) : ℂ) * I).im| < phiHalfWidth b := by
    rw [mul_I_im, ofReal_re, abs_of_pos (by positivity)]
    exact div_lt_phiHalfWidth hb (by norm_num)
  have e := eqOn_strip_of_eq_real (phiHalfWidth_pos hb)
    (f := fun α => hW.phiOp hb u 0 * hW.pairOp hb v α)
    (g := fun α => hW.pairOp hb v α * hW.phiOp hb (u + (2 : ℝ) • v) 0 *
      hW.pairOp hb (u + v) α * hW.phiOp hb u 0)
    ((hW.differentiableOn_pairOp hb v).const_mul _)
    ((((hW.differentiableOn_pairOp hb v).mul_const _).mul
      (hW.differentiableOn_pairOp hb (u + v))).mul_const _)
    (fun t => by simpa only [hW.pairOp_ofReal, zero_add] using hW.folded_two_real hb h 0 t) hi
  simpa only [hW.pairOp_quarter, hW.phiOp_zero] using! e

/-- **The hexagon relation** in the other orientation: for `ω(u, v) = -1/2π`,
`Φ'(u) Φ_b(v) = Φ_b(v) Φ'(u + v) Φ_b(2u + v) Φ'(u)`. -/
theorem folded_two' (hb : 0 < b) {u v : E} (h : ω u v = -(2 * π)⁻¹) :
    let F : E → H →L[ℂ] H := fun w => (hW.group (Real.sqrt 2 • w)).calculus
      (phiReal (div_pos hb (Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2))))
    let P : E → H →L[ℂ] H := fun w => (hW.group w).calculus (phiReal hb)
    F u * P v = P v * F (u + v) * P ((2 : ℝ) • u + v) * F u := by
  intro F P
  have hi : |(((b / 4 : ℝ) : ℂ) * I).im| < phiHalfWidth b := by
    rw [mul_I_im, ofReal_re, abs_of_pos (by positivity)]
    exact div_lt_phiHalfWidth hb (by norm_num)
  have e := eqOn_strip_of_eq_real (phiHalfWidth_pos hb)
    (f := fun α => hW.pairOp hb u α * hW.phiOp hb v 0)
    (g := fun α => hW.phiOp hb v 0 * hW.pairOp hb (u + v) α *
      hW.phiOp hb ((2 : ℝ) • u + v) 0 * hW.pairOp hb u α)
    ((hW.differentiableOn_pairOp hb u).mul_const _)
    ((((hW.differentiableOn_pairOp hb (u + v)).const_mul _).mul_const _).mul
      (hW.differentiableOn_pairOp hb u))
    (fun t => by simpa only [hW.pairOp_ofReal, add_zero] using hW.folded_two_real' hb h t 0) hi
  simpa only [hW.pairOp_quarter, hW.phiOp_zero] using! e

/-- **The octagon relation**: for `ω(u, v) = -1/2π` and `Φ''(w) = Φ_{b/√3}(√3 x(w))`,
`Φ_b(u) Φ''(v) = Φ''(v) Φ_b(u + 3v) Φ''(u + 2v) Φ_b(2u + 3v) Φ''(u + v) Φ_b(u)`. -/
theorem folded_three (hb : 0 < b) {u v : E} (h : ω u v = -(2 * π)⁻¹) :
    let F : E → H →L[ℂ] H := fun w => (hW.group (Real.sqrt 3 • w)).calculus
      (phiReal (div_pos hb (Real.sqrt_pos.2 (three_pos : (0 : ℝ) < 3))))
    let P : E → H →L[ℂ] H := fun w => (hW.group w).calculus (phiReal hb)
    P u * F v = F v * P (u + (3 : ℝ) • v) * F (u + (2 : ℝ) • v) *
      P ((2 : ℝ) • u + (3 : ℝ) • v) * F (u + v) * P u := by
  intro F P
  have hi : |(((b / 3 : ℝ) : ℂ) * I).im| < phiHalfWidth b := by
    rw [mul_I_im, ofReal_re, abs_of_pos (by positivity)]
    exact div_lt_phiHalfWidth hb (by norm_num)
  set w₂ := u + (2 : ℝ) • v with hw₂
  set w₃ := u + (3 : ℝ) • v with hw₃
  set w₅ := (2 : ℝ) • u + (3 : ℝ) • v with hw₅
  have huv' : ω (u + v) v = -(2 * π)⁻¹ := by simp [hW.alt, h]
  have hm : ω (u + v) w₂ = -(2 * π)⁻¹ := by
    simp [hw₂, hW.alt, hW.form_swap u v, h]; ring
  have real : ∀ t : ℝ, hW.phiOp hb u 0 * (hW.phiOp hb v 0 * hW.pairOp hb v t) =
      hW.phiOp hb v 0 * hW.pairOp hb v t * hW.phiOp hb w₃ 0 *
        (hW.pairOp hb w₂ t * hW.phiOp hb w₂ 0) * hW.phiOp hb w₅ 0 *
        (hW.phiOp hb (u + v) 0 * hW.pairOp hb (u + v) t) * hW.phiOp hb u 0 := fun t => by
    have h₂₃ := hW.folded_two_real hb h 0 t
    have hA := hW.folded_two_real hb huv' 0 t
    have e₃ : u + v + (2 : ℝ) • v = w₃ := by rw [hw₃]; module
    have e₂ : u + v + v = w₂ := by rw [hw₂]; module
    rw [e₃, e₂] at hA
    simp only [zero_add] at h₂₃ hA
    simp only [hW.pairOp_ofReal]
    exact fold_three (hW.pentagon_shift' hb rfl h (add_zero _)) h₂₃ hA
      (hW.pentagon_shift' hb (by rw [hw₂, hw₅]; module) hm (add_zero _))
  have e := eqOn_strip_of_eq_real (phiHalfWidth_pos hb)
    (f := fun α => hW.phiOp hb u 0 * (hW.phiOp hb v 0 * hW.pairOp hb v α))
    (g := fun α => hW.phiOp hb v 0 * hW.pairOp hb v α * hW.phiOp hb w₃ 0 *
        (hW.pairOp hb w₂ α * hW.phiOp hb w₂ 0) * hW.phiOp hb w₅ 0 *
        (hW.phiOp hb (u + v) 0 * hW.pairOp hb (u + v) α) * hW.phiOp hb u 0)
    (((hW.differentiableOn_pairOp hb v).const_mul _).const_mul _)
    (((((((hW.differentiableOn_pairOp hb v).const_mul _).mul_const _).mul
      ((hW.differentiableOn_pairOp hb w₂).mul_const _)).mul_const _).mul
      ((hW.differentiableOn_pairOp hb (u + v)).const_mul _)).mul_const _)
    real hi
  have hcomm : hW.pairOp hb w₂ ((b / 3 : ℝ) * I) * hW.phiOp hb w₂ 0 =
      hW.phiOp hb w₂ 0 * hW.pairOp hb w₂ ((b / 3 : ℝ) * I) := by
    rw [pairOp, phiOp, ← _root_.map_mul, mul_comm, _root_.map_mul]
  simp only [hcomm] at e
  simp only [hW.pairOp_third] at e
  simpa only [hW.phiOp_zero] using! e

/-- **The octagon relation** in the other orientation: for `ω(u, v) = -1/2π`,
`Φ''(u) Φ_b(v) = Φ_b(v) Φ''(u + v) Φ_b(3u + 2v) Φ''(2u + v) Φ_b(3u + v) Φ''(u)`. -/
theorem folded_three' (hb : 0 < b) {u v : E} (h : ω u v = -(2 * π)⁻¹) :
    let F : E → H →L[ℂ] H := fun w => (hW.group (Real.sqrt 3 • w)).calculus
      (phiReal (div_pos hb (Real.sqrt_pos.2 (three_pos : (0 : ℝ) < 3))))
    let P : E → H →L[ℂ] H := fun w => (hW.group w).calculus (phiReal hb)
    F u * P v = P v * F (u + v) * P ((3 : ℝ) • u + (2 : ℝ) • v) * F ((2 : ℝ) • u + v) *
      P ((3 : ℝ) • u + v) * F u := by
  intro F P
  have hi : |(((b / 3 : ℝ) : ℂ) * I).im| < phiHalfWidth b := by
    rw [mul_I_im, ofReal_re, abs_of_pos (by positivity)]
    exact div_lt_phiHalfWidth hb (by norm_num)
  set w₂ := (2 : ℝ) • u + v with hw₂
  set w₃ := (3 : ℝ) • u + v with hw₃
  set w₅ := (3 : ℝ) • u + (2 : ℝ) • v with hw₅
  have huv' : ω u (u + v) = -(2 * π)⁻¹ := by simp [hW.alt, h]
  have hm : ω u w₂ = -(2 * π)⁻¹ := by simp [hw₂, hW.alt, h]
  have real : ∀ t : ℝ, hW.phiOp hb u 0 * hW.pairOp hb u t * hW.phiOp hb v 0 =
      hW.phiOp hb v 0 * (hW.phiOp hb (u + v) 0 * hW.pairOp hb (u + v) t) * hW.phiOp hb w₅ 0 *
        (hW.pairOp hb w₂ t * hW.phiOp hb w₂ 0) * hW.phiOp hb w₃ 0 *
        (hW.phiOp hb u 0 * hW.pairOp hb u t) := fun t => by
    have h₂₃ := hW.folded_two_real' hb h t 0
    have hA := hW.folded_two_real hb huv' 0 t
    have e₅ : u + (2 : ℝ) • (u + v) = w₅ := by rw [hw₅]; module
    have e₂ : u + (u + v) = w₂ := by rw [hw₂]; module
    rw [e₅, e₂] at hA
    simp only [add_zero, zero_add] at h₂₃ hA
    rw [← hw₂] at h₂₃
    simp only [hW.pairOp_ofReal]
    exact fold_three' (hW.pentagon_shift' hb rfl h (add_zero _)) h₂₃ hA
      (hW.pentagon_shift' hb (by rw [hw₂, hw₃]; module) hm (add_zero _))
  have e := eqOn_strip_of_eq_real (phiHalfWidth_pos hb)
    (f := fun α => hW.phiOp hb u 0 * hW.pairOp hb u α * hW.phiOp hb v 0)
    (g := fun α => hW.phiOp hb v 0 * (hW.phiOp hb (u + v) 0 * hW.pairOp hb (u + v) α) *
        hW.phiOp hb w₅ 0 * (hW.pairOp hb w₂ α * hW.phiOp hb w₂ 0) * hW.phiOp hb w₃ 0 *
        (hW.phiOp hb u 0 * hW.pairOp hb u α))
    (((hW.differentiableOn_pairOp hb u).const_mul _).mul_const _)
    (((((((hW.differentiableOn_pairOp hb (u + v)).const_mul _).const_mul _).mul_const _).mul
      ((hW.differentiableOn_pairOp hb w₂).mul_const _)).mul_const _).mul
      ((hW.differentiableOn_pairOp hb u).const_mul _))
    real hi
  have hcomm : hW.pairOp hb w₂ ((b / 3 : ℝ) * I) * hW.phiOp hb w₂ 0 =
      hW.phiOp hb w₂ 0 * hW.pairOp hb w₂ ((b / 3 : ℝ) * I) := by
    rw [pairOp, phiOp, ← _root_.map_mul, mul_comm, _root_.map_mul]
  simp only [hcomm] at e
  simp only [hW.pairOp_third] at e
  simpa only [hW.phiOp_zero] using! e

/-- The operator of `fgPhi` at the parameter `b / r` is the adjoint of Faddeev's at `r` times the
rescaled vector. -/
theorem calculus_fgPhi_div (hb : 0 < b) {r : ℝ} (hr : 0 < r) (u : E) :
    (hW.group u).calculus (fgPhi (div_pos hb hr)) =
      star ((hW.group (r • (2 * π * b)⁻¹ • u)).calculus (phiReal (div_pos hb hr))) := by
  rw [hW.calculus_fgPhi, smul_smul]
  congr 4
  field_simp

/-- **The hexagon relation in Fock and Goncharov's normalisation**: `ω(u, v) = -2πħ`, `ħ = b²`;
`ψ` has parameter `ħ` and `ψ'` has `ħ/2`. -/
theorem folded_two_fg (hb : 0 < b) {u v : E} (h : ω u v = -(2 * π * b ^ 2)) :
    let F : E → H →L[ℂ] H := fun w => (hW.group w).calculus
      (fgPhi (div_pos hb (Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2))))
    let P : E → H →L[ℂ] H := fun w => (hW.group w).calculus (fgPhi hb)
    F v * P u = P u * F (u + v) * P (u + (2 : ℝ) • v) * F v := by
  intro F P
  set k := (2 * π * b)⁻¹ with hk
  have hk' : ω (k • u) (k • v) = -(2 * π)⁻¹ := by
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, h, hk]
    field_simp
  have hp := congrArg star (hW.folded_two hb hk')
  simp only [star_mul, ← mul_assoc, smul_comm (2 : ℝ) k, ← smul_add] at hp
  simpa only [F, P, hW.calculus_fgPhi hb, hW.calculus_fgPhi_div hb (Real.sqrt_pos.2
    (two_pos : (0 : ℝ) < 2)), ← hk] using hp

/-- **The hexagon relation in Fock and Goncharov's normalisation**, the other orientation. -/
theorem folded_two_fg' (hb : 0 < b) {u v : E} (h : ω u v = -(2 * π * b ^ 2)) :
    let F : E → H →L[ℂ] H := fun w => (hW.group w).calculus
      (fgPhi (div_pos hb (Real.sqrt_pos.2 (two_pos : (0 : ℝ) < 2))))
    let P : E → H →L[ℂ] H := fun w => (hW.group w).calculus (fgPhi hb)
    P v * F u = F u * P ((2 : ℝ) • u + v) * F (u + v) * P v := by
  intro F P
  set k := (2 * π * b)⁻¹ with hk
  have hk' : ω (k • u) (k • v) = -(2 * π)⁻¹ := by
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, h, hk]
    field_simp
  have hp := congrArg star (hW.folded_two' hb hk')
  simp only [star_mul, ← mul_assoc, smul_comm (2 : ℝ) k, ← smul_add] at hp
  simpa only [F, P, hW.calculus_fgPhi hb, hW.calculus_fgPhi_div hb (Real.sqrt_pos.2
    (two_pos : (0 : ℝ) < 2)), ← hk] using hp

/-- **The octagon relation in Fock and Goncharov's normalisation**: `ω(u, v) = -2πħ`, `ħ = b²`;
`ψ` has parameter `ħ` and `ψ''` has `ħ/3`. -/
theorem folded_three_fg (hb : 0 < b) {u v : E} (h : ω u v = -(2 * π * b ^ 2)) :
    let F : E → H →L[ℂ] H := fun w => (hW.group w).calculus
      (fgPhi (div_pos hb (Real.sqrt_pos.2 (three_pos : (0 : ℝ) < 3))))
    let P : E → H →L[ℂ] H := fun w => (hW.group w).calculus (fgPhi hb)
    F v * P u = P u * F (u + v) * P ((2 : ℝ) • u + (3 : ℝ) • v) * F (u + (2 : ℝ) • v) *
      P (u + (3 : ℝ) • v) * F v := by
  intro F P
  set k := (2 * π * b)⁻¹ with hk
  have hk' : ω (k • u) (k • v) = -(2 * π)⁻¹ := by
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, h, hk]
    field_simp
  have hp := congrArg star (hW.folded_three hb hk')
  simp only [star_mul, ← mul_assoc, smul_comm (2 : ℝ) k, smul_comm (3 : ℝ) k, ← smul_add] at hp
  simpa only [F, P, hW.calculus_fgPhi hb, hW.calculus_fgPhi_div hb (Real.sqrt_pos.2
    (three_pos : (0 : ℝ) < 3)), ← hk] using hp

/-- **The octagon relation in Fock and Goncharov's normalisation**, the other orientation. -/
theorem folded_three_fg' (hb : 0 < b) {u v : E} (h : ω u v = -(2 * π * b ^ 2)) :
    let F : E → H →L[ℂ] H := fun w => (hW.group w).calculus
      (fgPhi (div_pos hb (Real.sqrt_pos.2 (three_pos : (0 : ℝ) < 3))))
    let P : E → H →L[ℂ] H := fun w => (hW.group w).calculus (fgPhi hb)
    P v * F u = F u * P ((3 : ℝ) • u + v) * F ((2 : ℝ) • u + v) *
      P ((3 : ℝ) • u + (2 : ℝ) • v) * F (u + v) * P v := by
  intro F P
  set k := (2 * π * b)⁻¹ with hk
  have hk' : ω (k • u) (k • v) = -(2 * π)⁻¹ := by
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, h, hk]
    field_simp
  have hp := congrArg star (hW.folded_three' hb hk')
  simp only [star_mul, ← mul_assoc, smul_comm (2 : ℝ) k, smul_comm (3 : ℝ) k, ← smul_add] at hp
  simpa only [F, P, hW.calculus_fgPhi hb, hW.calculus_fgPhi_div hb (Real.sqrt_pos.2
    (three_pos : (0 : ℝ) < 3)), ← hk] using hp

end WeylSystem
