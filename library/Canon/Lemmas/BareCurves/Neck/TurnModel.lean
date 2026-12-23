/-
Rotations of the normal planes of thin curves, in holomorphic coordinates.
-/
import Canon.Lemmas.BareCurves.Neck.Model
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Conformal

/-!
# Rotations of normal planes

The planes normal to a thin curve have two coordinates: a form `F s` that depends holomorphically
on the point `s` of the curve, and the last coordinate of the space.  In these coordinates we write
down rotations of the planes that commute with the Cauchy-Riemann operator when a term of order zero
is added.  They depend on a holomorphic function `x` and a smooth function `θ`.

## Main definitions

* `BareCurves.turnField`, `BareCurves.termField`: the rotation and the term.
* `BareCurves.IsTurnData`: the coordinates and the two functions.

## Main results

* `BareCurves.IsTurnData.isTurnModel`: the rotation commutes with the Cauchy-Riemann operator.
* `BareCurves.IsTurnData.differentiableAt`: solutions with a multiple of the term.
-/

open Complex Filter Set Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- In the coordinates `F s v` and `v 2` of the normal planes this rotation has the matrix with the
rows `-θ, -x` and `(1 + θ ^ 2) / x, θ`. -/
def turnField (F : ℂ → (Fin 3 → ℂ) →L[ℂ] ℂ) (x θ : ℂ → ℂ) (ε : ℂ → Fin 3 → ℂ) (s : ℂ) :
    (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  let ζ : (Fin 3 → ℂ) →L[ℂ] ℂ := .proj 2
  (((1 + θ s ^ 2) / x s) • F s + θ s • ζ).smulRight ![0, 0, 1] -
    (θ s • F s + x s • ζ).smulRight (ε s)

/-- The term of order zero with which the Cauchy-Riemann operator commutes with `turnField`. -/
def termField (F : ℂ → (Fin 3 → ℂ) →L[ℂ] ℂ) (x θ : ℂ → ℂ) (s : ℂ) :
    (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) :=
  (((fderiv ℝ θ s 1 + I * fderiv ℝ θ s I) / x s) • F s).smulRight ![0, 0, 1]

/-- On the planes normal to `τ s` the numbers `F s v` and `v 2` are coordinates that depend
holomorphically on `s`, and `ε s` has the coordinates `1` and `0`.  Near the zeros of the
holomorphic function `x` the function `θ` is constant, with the values `i` or `-i`. -/
structure IsTurnData (Ω : Set ℂ) (τ : ℂ → Fin 3 → ℂ) (F : ℂ → (Fin 3 → ℂ) →L[ℂ] ℂ) (x θ : ℂ → ℂ)
    (ε : ℂ → Fin 3 → ℂ) : Prop where
  isOpen : IsOpen Ω
  differentiableOn : DifferentiableOn ℂ F Ω
  differentiableOn_factor : DifferentiableOn ℂ x Ω
  contDiffOn_angle : ContDiffOn ℝ ∞ θ Ω
  contDiffOn_radius : ContDiffOn ℝ ∞ ε Ω
  coord_eq_zero_iff : ∀ s ∈ Ω, ∀ v, F s v = 0 ∧ v 2 = 0 ↔ ∃ c : ℂ, v = c • τ s
  coord_radius : ∀ s ∈ Ω, F s (ε s) = 1 ∧ ε s 2 = 0
  coord_last : ∀ s ∈ Ω, F s ![0, 0, 1] = 0
  angle_sq : ∀ s ∈ Ω, x s = 0 → θ s ^ 2 = -1
  eventually_eq : ∀ s ∈ Ω, x s = 0 → ∀ᶠ a in 𝓝 s, θ a = θ s

variable {Ω : Set ℂ} {τ : ℂ → Fin 3 → ℂ} {F : ℂ → (Fin 3 → ℂ) →L[ℂ] ℂ} {x θ : ℂ → ℂ}
  {ε : ℂ → Fin 3 → ℂ} {s : ℂ}

/-- Twice the antilinear part of the derivative of a function, on the number `1`. -/
private def dbar (f : ℂ → ℂ) (s : ℂ) : ℂ := fderiv ℝ f s 1 + I * fderiv ℝ f s I

private theorem dbar_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 s] g) : dbar f s = dbar g s := by
  rw [dbar, dbar, h.fderiv_eq]

private theorem dbar_eq_zero {f : ℂ → ℂ} (h : DifferentiableAt ℂ f s) : dbar f s = 0 := by
  have h1 := (differentiableAt_complex_iff_differentiableAt_real.1 h).2
  rw [dbar, h1, smul_eq_mul, ← mul_assoc, I_mul_I]
  ring

private theorem differentiableAt_of_dbar {f : ℂ → ℂ} (h : DifferentiableAt ℝ f s)
    (h0 : dbar f s = 0) : DifferentiableAt ℂ f s := by
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h, ?_⟩
  rw [dbar] at h0
  rw [smul_eq_mul]
  linear_combination (-I) * h0 + fderiv ℝ f s I * I_mul_I

private theorem dbar_comp_div {f : ℂ → ℂ} {k : ℝ} (hf : DifferentiableAt ℝ f (s / k)) :
    DifferentiableAt ℝ (fun a => f (a / k)) s ∧
      dbar (fun a => f (a / k)) s = dbar f (s / k) / k := by
  have h1 : HasFDerivAt (fun a : ℂ => a / k) (k⁻¹ • ContinuousLinearMap.id ℝ ℂ) s := by
    have h2 : (fun a : ℂ => a / k) = fun a => (k⁻¹ • ContinuousLinearMap.id ℝ ℂ) a := by
      funext a
      simp [div_eq_inv_mul]
    exact h2 ▸ ContinuousLinearMap.hasFDerivAt _
  have h2 := hf.hasFDerivAt.comp s h1
  refine ⟨h2.differentiableAt, ?_⟩
  have h3 : fderiv ℝ (fun a => f (a / k)) s = _ := h2.fderiv
  rw [dbar, h3, dbar]
  simp
  ring

private theorem dbar_add {f g : ℂ → ℂ} (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) :
    dbar (fun a => f a + g a) s = dbar f s + dbar g s := by
  simp only [dbar, fderiv_fun_add hf hg, add_apply]
  ring

private theorem dbar_mul {f g : ℂ → ℂ} (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) :
    dbar (fun a => f a * g a) s = f s * dbar g s + g s * dbar f s := by
  simp only [dbar, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

private theorem dbar_neg (f : ℂ → ℂ) (s : ℂ) : dbar (fun a => -f a) s = -dbar f s := by
  simp only [dbar, fderiv_fun_neg, neg_apply]
  ring

/-- The coordinates of the derivative. -/
private theorem antiDeriv_apply {w : ℂ → Fin 3 → ℂ} (hw : DifferentiableAt ℝ w s) (k : Fin 3) :
    antiDeriv w s k = dbar (fun a => w a k) s := by
  have h1 : fderiv ℝ (fun a => w a k) s = (ContinuousLinearMap.proj k).comp (fderiv ℝ w s) :=
    fderiv_apply hw k
  simp [antiDeriv, dbar, h1]

/-- A coordinate that depends holomorphically on the point. -/
private theorem coord_antiDeriv (hF : DifferentiableAt ℂ F s) {w : ℂ → Fin 3 → ℂ}
    (hw : DifferentiableAt ℝ w s) : DifferentiableAt ℝ (fun a => F a (w a)) s ∧
      dbar (fun a => F a (w a)) s = F s (antiDeriv w s) := by
  let α (k : Fin 3) (a : ℂ) : ℂ := F a fun j => if k = j then 1 else 0
  have h1 (a : ℂ) (v : Fin 3 → ℂ) : F a v = v 0 * α 0 a + v 1 * α 1 a + v 2 * α 2 a := by
    have h2 := LinearMap.pi_apply_eq_sum_univ (F a).toLinearMap v
    simpa [Fin.sum_univ_three, α] using h2
  have h2 (k : Fin 3) : DifferentiableAt ℂ (α k) s := hF.clm_apply (differentiableAt_const _)
  have h3 (k : Fin 3) := (h2 k).restrictScalars ℝ
  have h4 (k : Fin 3) : DifferentiableAt ℝ (fun a => w a k) s := differentiableAt_pi.1 hw k
  have h5 (k : Fin 3) : DifferentiableAt ℝ (fun a => w a k * α k a) s := (h4 k).mul (h3 k)
  have h6 : DifferentiableAt ℝ (fun a => w a 0 * α 0 a + w a 1 * α 1 a) s := (h5 0).add (h5 1)
  rw [funext fun a => h1 a (w a), h1, dbar_add h6 (h5 2), dbar_add (h5 0) (h5 1)]
  refine ⟨h6.add (h5 2), ?_⟩
  simp only [dbar_mul (h4 _) (h3 _), dbar_eq_zero (h2 _), antiDeriv_apply hw]
  ring

/-- A coordinate that depends holomorphically on the point, and kills the antilinear part of the
derivative, is holomorphic. -/
theorem differentiableAt_coord (hF : DifferentiableAt ℂ F s) {w : ℂ → Fin 3 → ℂ}
    (hw : DifferentiableAt ℝ w s) (h : F s (antiDeriv w s) = 0) :
    DifferentiableAt ℂ (fun a => F a (w a)) s :=
  differentiableAt_of_dbar (coord_antiDeriv hF hw).1 ((coord_antiDeriv hF hw).2.trans h)

/-- The rotation in coordinates. -/
theorem turnField_apply (s : ℂ) (v : Fin 3 → ℂ) : turnField F x θ ε s v =
    ((1 + θ s ^ 2) / x s * F s v + θ s * v 2) • ![0, 0, 1] -
      (θ s * F s v + x s * v 2) • ε s := rfl

/-- The term in coordinates. -/
theorem termField_apply (s : ℂ) (v : Fin 3 → ℂ) : termField F x θ s v =
    ((fderiv ℝ θ s 1 + I * fderiv ℝ θ s I) / x s * F s v) • ![0, 0, 1] := rfl

namespace IsTurnData

/-- Quotients by `x` of functions that vanish near its zeros are smooth. -/
theorem contDiffOn_div {Ω : Set ℂ} (hΩ : IsOpen Ω) {x f : ℂ → ℂ}
    (hx : DifferentiableOn ℂ x Ω) (hf : ContDiffOn ℝ ∞ f Ω)
    (h : ∀ s ∈ Ω, x s = 0 → ∀ᶠ a in 𝓝 s, f a = 0) : ContDiffOn ℝ ∞ (fun s => f s / x s) Ω := by
  intro s hs
  by_cases h0 : x s = 0
  · refine (contDiffAt_const (c := (0 : ℂ))).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [nhdsWithin_le_nhds (h s hs h0)] with a ha
      simp [ha]
    · simp [h0]
  · have h1 : ContDiffOn ℝ ∞ x Ω := (hx.contDiffOn hΩ).restrict_scalars ℝ
    exact ((hf s hs).mul ((h1 s hs).inv h0)).congr (fun a _ => div_eq_mul_inv _ _)
      (div_eq_mul_inv _ _)

private theorem contDiff_smulRight : ContDiff ℝ ∞ fun p : ((Fin 3 → ℂ) →L[ℂ] ℂ) × (Fin 3 → ℂ) =>
    p.1.smulRight p.2 :=
  (isBoundedBilinearMap_smulRight (𝕜 := ℂ)).contDiff.restrict_scalars ℝ

variable (h : IsTurnData Ω τ F x θ ε)

include h

private theorem contDiffOn_coord : ContDiffOn ℝ ∞ F Ω :=
  (h.differentiableOn.contDiffOn h.isOpen).restrict_scalars ℝ

private theorem contDiffOn_factor : ContDiffOn ℝ ∞ x Ω :=
  (h.differentiableOn_factor.contDiffOn h.isOpen).restrict_scalars ℝ

private theorem contDiffOn_quotient : ContDiffOn ℝ ∞ (fun s => (1 + θ s ^ 2) / x s) Ω :=
  contDiffOn_div h.isOpen h.differentiableOn_factor
    (contDiffOn_const.add (h.contDiffOn_angle.pow 2)) fun s hs h0 => by
      filter_upwards [h.eventually_eq s hs h0] with a ha
      rw [ha, h.angle_sq s hs h0, add_neg_cancel]

/-- At the zeros of `x` the number `1 + θ ^ 2` is zero. -/
theorem mul_div (hs : s ∈ Ω) : x s * ((1 + θ s ^ 2) / x s) = 1 + θ s ^ 2 := by
  by_cases h0 : x s = 0
  · rw [h.angle_sq s hs h0, h0]
    simp
  · exact mul_div_cancel₀ _ h0

/-- The terms that come from the change of `θ`. -/
private theorem dbar_quotient (hs : s ∈ Ω) : x s * (dbar θ s / x s) = dbar θ s ∧
    dbar (fun s => (1 + θ s ^ 2) / x s) s = 2 * θ s * (dbar θ s / x s) := by
  have hΩ := h.isOpen.mem_nhds hs
  have hθ : DifferentiableAt ℝ θ s := (h.contDiffOn_angle.contDiffAt hΩ).differentiableAt (by simp)
  have hx := h.differentiableOn_factor.differentiableAt hΩ
  have hQ : DifferentiableAt ℝ (fun s => (1 + θ s ^ 2) / x s) s :=
    (h.contDiffOn_quotient.contDiffAt hΩ).differentiableAt (by simp)
  by_cases h0 : x s = 0
  · have h1 := h.eventually_eq s hs h0
    have h2 : dbar θ s = 0 := (dbar_congr h1).trans (dbar_eq_zero (differentiableAt_const _))
    have h3 : (fun s => (1 + θ s ^ 2) / x s) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [h1] with a ha
      rw [ha, h.angle_sq s hs h0, add_neg_cancel, zero_div]
    rw [h2, dbar_congr h3, dbar_eq_zero (differentiableAt_const _)]
    simp
  · refine ⟨mul_div_cancel₀ _ h0, mul_left_cancel₀ h0 ?_⟩
    have h1 := dbar_mul (hx.restrictScalars ℝ) hQ
    have h2 : (fun a => x a * ((1 + θ a ^ 2) / x a)) =ᶠ[𝓝 s] fun a => 1 + θ a * θ a := by
      filter_upwards [hΩ] with a ha
      rw [h.mul_div ha, sq]
    have h3 : DifferentiableAt ℝ (fun a => θ a * θ a) s := hθ.mul hθ
    rw [dbar_congr h2, dbar_add (differentiableAt_const _) h3, dbar_mul hθ hθ,
      dbar_eq_zero (differentiableAt_const _), dbar_eq_zero hx] at h1
    have h4 : x s * (dbar θ s / x s) = dbar θ s := mul_div_cancel₀ _ h0
    linear_combination -h1 - 2 * θ s * h4

/-- The coordinates of the rotated vector. -/
theorem coord_turn (hs : s ∈ Ω) (v : Fin 3 → ℂ) :
    F s (turnField F x θ ε s v) = -(θ s * F s v + x s * v 2) ∧
      turnField F x θ ε s v 2 = (1 + θ s ^ 2) / x s * F s v + θ s * v 2 := by
  obtain ⟨h1, h2⟩ := h.coord_radius s hs
  rw [turnField_apply]
  constructor
  · rw [map_sub, map_smul, map_smul, h1, h.coord_last s hs]
    simp
  · simp [h2]

/-- Vectors with the same coordinates are turned to the same vector. -/
theorem turn_turn (hs : s ∈ Ω) (v : Fin 3 → ℂ) :
    turnField F x θ ε s (turnField F x θ ε s v) = -(F s v • ε s + v 2 • ![0, 0, 1]) := by
  obtain ⟨h1, h2⟩ := h.coord_turn hs v
  have h3 := h.mul_div hs
  have h4 : (1 + θ s ^ 2) / x s * -(θ s * F s v + x s * v 2) +
      θ s * ((1 + θ s ^ 2) / x s * F s v + θ s * v 2) = -v 2 := by
    linear_combination (-v 2) * h3
  have h5 : θ s * -(θ s * F s v + x s * v 2) +
      x s * ((1 + θ s ^ 2) / x s * F s v + θ s * v 2) = F s v := by
    linear_combination F s v * h3
  rw [turnField_apply, h1, h2, h4, h5]
  module

/-- **Rotations in coordinates.** -/
theorem isTurnModel {p q : ℂ → ℂ} (hp : ContDiffOn ℝ ∞ p Ω) (hq : ContDiffOn ℝ ∞ q Ω)
    (hpq : ∀ s ∈ Ω, (p s ≠ 0 ∨ q s ≠ 0) ∧ x s * q s = (I + θ s) * p s ∧
      (1 + θ s ^ 2) / x s * p s = (θ s - I) * q s) :
    IsTurnModel Ω τ (turnField F x θ ε) (termField F x θ)
      fun s => p s • ε s - q s • ![0, 0, 1] where
  contDiffOn_turn := by
    have h1 := h.contDiffOn_coord
    refine (contDiff_smulRight.comp_contDiffOn (((h.contDiffOn_quotient.smul h1).add
      (h.contDiffOn_angle.smul contDiffOn_const)).prodMk contDiffOn_const)).sub
        (contDiff_smulRight.comp_contDiffOn (((h.contDiffOn_angle.smul h1).add
          (h.contDiffOn_factor.smul contDiffOn_const)).prodMk h.contDiffOn_radius))
  contDiffOn_term := by
    have h1 := h.contDiffOn_angle.fderiv_of_isOpen (m := ∞) h.isOpen (by simp)
    refine contDiff_smulRight.comp_contDiffOn (((contDiffOn_div h.isOpen h.differentiableOn_factor
      ((h1.clm_apply contDiffOn_const).add (contDiffOn_const.mul (h1.clm_apply contDiffOn_const)))
        fun s hs h0 => ?_).smul h.contDiffOn_coord).prodMk contDiffOn_const)
    filter_upwards [(h.eventually_eq s hs h0).eventually_nhds] with a ha
    rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => θ s) ha]
    simp
  contDiffOn_section := (hp.smul h.contDiffOn_radius).sub (hq.smul contDiffOn_const)
  turn_eq_zero_iff s hs v := by
    refine Iff.trans ⟨fun h0 => ?_, fun h0 => ?_⟩ (h.coord_eq_zero_iff s hs v)
    · have h1 := h.turn_turn hs v
      rw [h0, map_zero, eq_comm, neg_eq_zero] at h1
      obtain ⟨h2, h3⟩ := h.coord_radius s hs
      have h4 := congrArg (F s) h1
      have h5 := congrFun h1 2
      rw [map_add, map_smul, map_smul, h2, h.coord_last s hs] at h4
      exact ⟨by simpa using h4, by simpa [h3] using h5⟩
    · simp [turnField_apply, h0.1, h0.2]
  turn_cube s hs v := by
    rw [h.turn_turn hs, (h.coord_turn hs v).1, (h.coord_turn hs v).2, turnField_apply]
    module
  turn_term s hs v := by
    rw [h.turn_turn hs, termField_apply, map_smul, h.coord_last s hs]
    simp
  turn_section s hs := by
    obtain ⟨h1, h2⟩ := h.coord_radius s hs
    obtain ⟨h3, h4, h5⟩ := hpq s hs
    have h6 : F s (p s • ε s - q s • ![0, 0, 1]) = p s := by
      rw [map_sub, map_smul, map_smul, h1, h.coord_last s hs]
      simp
    have h7 : (p s • ε s - q s • ![0, 0, 1] : Fin 3 → ℂ) 2 = -q s := by simp [h2]
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [h0, map_zero] at h6
      rw [h0] at h7
      exact h3.elim (fun h => h h6.symm) fun h => h (neg_eq_zero.1 h7.symm)
    · have h8 : (1 + θ s ^ 2) / x s * p s + θ s * -q s = I * -q s := by
        linear_combination h5
      have h9 : θ s * p s + x s * -q s = -(I * p s) := by
        linear_combination -h4
      rw [turnField_apply, h6, h7, h8, h9]
      module
  commute s hs w hw := by
    have hΩ := h.isOpen.mem_nhds hs
    have hF := h.differentiableOn.differentiableAt hΩ
    have hx := h.differentiableOn_factor.differentiableAt hΩ
    have hθ : DifferentiableAt ℝ θ s :=
      (h.contDiffOn_angle.contDiffAt hΩ).differentiableAt (by simp)
    have hQ : DifferentiableAt ℝ (fun s => (1 + θ s ^ 2) / x s) s :=
      (h.contDiffOn_quotient.contDiffAt hΩ).differentiableAt (by simp)
    have hw2 : DifferentiableAt ℝ (fun a => w a 2) s := differentiableAt_pi.1 hw 2
    obtain ⟨hφ, h1⟩ := coord_antiDeriv hF hw
    obtain ⟨h2, h3⟩ := h.dbar_quotient hs
    set T := dbar θ s / x s with hT
    have hA : DifferentiableAt ℝ (fun a => (1 + θ a ^ 2) / x a * F a (w a)) s := hQ.mul hφ
    have hA' : DifferentiableAt ℝ (fun a => θ a * w a 2) s := hθ.mul hw2
    have hB : DifferentiableAt ℝ (fun a => θ a * F a (w a)) s := hθ.mul hφ
    have hB' : DifferentiableAt ℝ (fun a => x a * w a 2) s := (hx.restrictScalars ℝ).mul hw2
    have hN : DifferentiableAt ℝ (fun a => turnField F x θ ε a (w a)) s :=
      ((hA.add hA').smul_const _).sub ((hB.add hB').smul
        ((h.contDiffOn_radius.contDiffAt hΩ).differentiableAt (by simp)))
    have h4 : F s (antiDeriv (fun a => turnField F x θ ε a (w a)) s) =
        -(F s (w s) * dbar θ s + θ s * F s (antiDeriv w s) + x s * antiDeriv w s 2) := by
      have h5 : (fun a => F a (turnField F x θ ε a (w a))) =ᶠ[𝓝 s]
          fun a => -(θ a * F a (w a) + x a * w a 2) := by
        filter_upwards [hΩ] with a ha using (h.coord_turn ha (w a)).1
      rw [← (coord_antiDeriv hF hN).2, dbar_congr h5, dbar_neg, dbar_add hB hB', dbar_mul hθ hφ,
        dbar_mul (hx.restrictScalars ℝ) hw2, dbar_eq_zero hx, h1, antiDeriv_apply hw]
      ring
    have h5 : antiDeriv (fun a => turnField F x θ ε a (w a)) s 2 =
        F s (w s) * (2 * θ s * T) + (1 + θ s ^ 2) / x s * F s (antiDeriv w s) + w s 2 * dbar θ s +
          θ s * antiDeriv w s 2 := by
      have h5 : (fun a => turnField F x θ ε a (w a) 2) =ᶠ[𝓝 s]
          fun a => (1 + θ a ^ 2) / x a * F a (w a) + θ a * w a 2 := by
        filter_upwards [hΩ] with a ha using (h.coord_turn ha (w a)).2
      rw [antiDeriv_apply hN, dbar_congr h5, dbar_add hA hA', dbar_mul hQ hφ, dbar_mul hθ hw2, h1,
        h3, antiDeriv_apply hw]
      ring
    have h6 (v : Fin 3 → ℂ) :
        F s (termField F x θ s v) = 0 ∧ termField F x θ s v 2 = T * F s v := by
      rw [termField_apply, map_smul, h.coord_last s hs]
      exact ⟨smul_zero _, by simp [hT, dbar]⟩
    obtain ⟨c, hc⟩ := (h.coord_eq_zero_iff s hs (antiDeriv (fun a => turnField F x θ ε a (w a)) s +
      termField F x θ s (turnField F x θ ε s (w s)) -
        turnField F x θ ε s (antiDeriv w s + termField F x θ s (w s)))).1 (by
      constructor
      · rw [map_sub, map_add, h4, (h6 _).1, (h.coord_turn hs _).1, map_add, (h6 _).1, Pi.add_apply,
          (h6 _).2]
        linear_combination F s (w s) * h2
      · rw [Pi.sub_apply, Pi.add_apply, h5, (h6 _).2, (h.coord_turn hs _).1, (h.coord_turn hs _).2,
          map_add, (h6 _).1, Pi.add_apply, (h6 _).2]
        linear_combination (-w s 2) * h2)
    exact ⟨c, by rw [← hc]; abel⟩

variable {b : ℂ} (hb : ∀ s ∈ Ω, x s = 0 → θ s = b)

include hb

/-- This function has a smooth extension to the zeros of `x`. -/
theorem contDiffOn_sub_div : ContDiffOn ℝ ∞ (fun s => (θ s - b) / x s) Ω :=
  contDiffOn_div h.isOpen h.differentiableOn_factor (h.contDiffOn_angle.sub contDiffOn_const)
    fun s hs h0 => by
      filter_upwards [h.eventually_eq s hs h0] with a ha
      rw [ha, hb s hs h0, sub_self]

private theorem dbar_sub_div (hs : s ∈ Ω) :
    dbar (fun s => (θ s - b) / x s) s = dbar θ s / x s := by
  have hΩ := h.isOpen.mem_nhds hs
  by_cases h0 : x s = 0
  · have h1 : (fun s => (θ s - b) / x s) =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [h.eventually_eq s hs h0] with a ha
      rw [ha, hb s hs h0, sub_self, zero_div]
    rw [dbar_congr h1, dbar_eq_zero (differentiableAt_const _), h0, div_zero]
  · have hx := h.differentiableOn_factor.differentiableAt hΩ
    have h1 : DifferentiableAt ℝ (fun s => (θ s - b) / x s) s :=
      ((h.contDiffOn_sub_div hb).contDiffAt hΩ).differentiableAt (by simp)
    have h2 : θ =ᶠ[𝓝 s] fun a => x a * ((θ a - b) / x a) + b := by
      filter_upwards [hΩ] with a ha
      by_cases h0 : x a = 0
      · simp [h0, hb a ha h0]
      · rw [mul_div_cancel₀ _ h0, sub_add_cancel]
    have h3 : DifferentiableAt ℝ (fun a => x a * ((θ a - b) / x a)) s :=
      (hx.restrictScalars ℝ).mul h1
    rw [dbar_congr h2, dbar_add h3 (differentiableAt_const _), dbar_mul (hx.restrictScalars ℝ) h1,
      dbar_eq_zero hx, dbar_eq_zero (differentiableAt_const _)]
    field_simp
    ring

/-- **Solutions in holomorphic coordinates**: the first coordinate of a solution of the equation
with a multiple of the term is holomorphic, and the last one is so up to a multiple of the first. -/
theorem differentiableAt {k : ℝ} {t a : ℂ} (ha : a / k ∈ Ω) {m : ℂ → ℂ}
    (hm : DifferentiableAt ℂ m (a / k)) {w : ℂ → Fin 3 → ℂ} (hw : DifferentiableAt ℝ w a)
    (hwτ : ∃ c : ℂ, antiDeriv w a + (t / k) • termField F x θ (a / k) (w a) = c • τ (a / k)) :
    DifferentiableAt ℂ (fun a => F (a / k) (w a)) a ∧ DifferentiableAt ℂ
      (fun a => w a 2 + t * (((θ (a / k) - b) / x (a / k) + m (a / k)) * F (a / k) (w a))) a := by
  have hΩ := h.isOpen.mem_nhds ha
  have hk : DifferentiableAt ℂ (fun a : ℂ => a / k) a := differentiableAt_id.div_const _
  have hF : DifferentiableAt ℂ (fun a => F (a / k)) a :=
    (h.differentiableOn.differentiableAt hΩ).comp a hk
  have hx : DifferentiableAt ℂ (fun a => x (a / k)) a :=
    (h.differentiableOn_factor.differentiableAt hΩ).comp a hk
  obtain ⟨hφ, h1⟩ := coord_antiDeriv hF hw
  obtain ⟨c, hc⟩ := hwτ
  obtain ⟨h2, h3⟩ := (h.coord_eq_zero_iff _ ha _).2 ⟨c, hc⟩
  have hF0 : F (a / k) (termField F x θ (a / k) (w a)) = 0 := by
    rw [termField_apply, map_smul, h.coord_last _ ha, smul_zero]
  rw [map_add, map_smul, hF0, smul_zero, add_zero] at h2
  have hφ0 := h1.trans h2
  refine ⟨differentiableAt_of_dbar hφ hφ0, ?_⟩
  have hθ : DifferentiableAt ℝ (fun s => (θ s - b) / x s) (a / k) :=
    ((h.contDiffOn_sub_div hb).contDiffAt hΩ).differentiableAt (by simp)
  obtain ⟨h4, h5⟩ := dbar_comp_div hθ
  have h6 : DifferentiableAt ℂ (fun a : ℂ => m (a / k)) a := hm.comp a hk
  have h7 : DifferentiableAt ℝ (fun a => (θ (a / k) - b) / x (a / k) + m (a / k)) a :=
    h4.add (h6.restrictScalars ℝ)
  have h8 : DifferentiableAt ℝ
      (fun a => ((θ (a / k) - b) / x (a / k) + m (a / k)) * F (a / k) (w a)) a := h7.mul hφ
  have hw2 : DifferentiableAt ℝ (fun a => w a 2) a := differentiableAt_pi.1 hw 2
  refine differentiableAt_of_dbar (hw2.add (h8.const_mul t)) ?_
  rw [dbar_add hw2 (h8.const_mul t), dbar_mul (differentiableAt_const _) h8, dbar_mul h7 hφ, hφ0,
    dbar_add h4 (h6.restrictScalars ℝ), h5, dbar_eq_zero h6,
    dbar_eq_zero (differentiableAt_const _), h.dbar_sub_div hb ha, ← antiDeriv_apply hw]
  rw [termField_apply] at h3
  have h9 : antiDeriv w a 2 + t / k * (dbar θ (a / k) / x (a / k) * F (a / k) (w a)) = 0 := by
    simpa [dbar] using h3
  linear_combination h9

end IsTurnData

end BareCurves
