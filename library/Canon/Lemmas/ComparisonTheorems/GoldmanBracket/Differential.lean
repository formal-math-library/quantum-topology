/-
Differentials of regular functions on the representations of a group in `SL₂(ℂ)`.
-/
import Canon.CharacterVariety.GoldmanBracket.TangentSpace
import Canon.CharacterVariety.InvariantRing
import Canon.CharacterVariety.TraceAlgebra
import Canon.Lemmas.Gauge.SpecialLinearTwo
import Mathlib.Analysis.Matrix.Normed

/-!
# Differentials of regular functions

Along a curve of representations in `SL₂(ℂ)` with velocity `u` every regular function has a
derivative which is linear in `u`.  The derivatives along a curve form a tangent vector, and
coboundaries are the velocities of conjugations.

## Main results

* `ComparisonTheorems.GoldmanBracket.exists_differential`: the differential.
* `ComparisonTheorems.GoldmanBracket.exists_tangent_of_curve`: velocities are tangent vectors.
* `ComparisonTheorems.GoldmanBracket.exists_curve_coboundary`: coboundaries are velocities of
  conjugations.
-/

open Matrix CharacterVariety
open scoped Matrix.Norms.Operator Topology

noncomputable section

namespace ComparisonTheorems.GoldmanBracket

variable {π : Type*} [Group π]

/-- A regular function on the representations has a differential at every representation: its
derivative along a curve depends linearly on the velocity. -/
theorem exists_differential (φ : π →* SpecialLinearGroup (Fin 2) ℂ)
    {f : (π →* SpecialLinearGroup (Fin 2) ℂ) → ℂ} (hf : f ∈ coordinateRing π) :
    ∃ D : (π → Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℂ] ℂ,
      ∀ (c : ℂ → π →* SpecialLinearGroup (Fin 2) ℂ) (u : π → Matrix (Fin 2) (Fin 2) ℂ), c 0 = φ →
        (∀ γ, HasDerivAt (fun t => (c t γ).1) (u γ * (φ γ).1) 0) →
          HasDerivAt (fun t => f (c t)) (D u) 0 := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨⟨γ, i, j⟩, rfl⟩ := hf
    refine ⟨(entryLinearMap ℂ ℂ i j).comp
      ((LinearMap.mulRight ℂ (φ γ).1).comp (LinearMap.proj γ)), fun c u _ hc => ?_⟩
    exact ((entryLinearMap ℂ ℂ i j).toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt (0 : ℂ)
      (hc γ)
  | algebraMap r => exact ⟨0, fun c u _ _ => hasDerivAt_const (0 : ℂ) r⟩
  | add f f' _ _ h h' =>
    obtain ⟨D, hD⟩ := h
    obtain ⟨D', hD'⟩ := h'
    exact ⟨D + D', fun c u h0 hc => (hD c u h0 hc).add (hD' c u h0 hc)⟩
  | mul f f' _ _ h h' =>
    obtain ⟨D, hD⟩ := h
    obtain ⟨D', hD'⟩ := h'
    refine ⟨f' φ • D + f φ • D', fun c u h0 hc => ?_⟩
    refine ((hD c u h0 hc).mul (hD' c u h0 hc)).congr_deriv ?_
    rw [h0, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, mul_comm (D u)]

/-- **The velocity of a curve of representations** is a tangent vector: the derivative of regular
functions along the curve. -/
theorem exists_tangent_of_curve {ρ : π →* SpecialLinearGroup (Fin 2) ℂ}
    {σ : ℂ → π →* SpecialLinearGroup (Fin 2) ℂ} (h0 : σ 0 = ρ) {u : π → Matrix (Fin 2) (Fin 2) ℂ}
    (hσ : ∀ γ, HasDerivAt (fun t => (σ t γ).1) (u γ * (ρ γ).1) 0) :
    ∃ D : tangentSpace (coordinateRing π) Set.univ ρ,
      ∀ f, HasDerivAt (fun t => f.1 (σ t)) (D.1 f) 0 := by
  have hd : ∀ f : coordinateRing π, DifferentiableAt ℂ (fun t => f.1 (σ t)) 0 := fun f => by
    obtain ⟨D, hD⟩ := exists_differential ρ f.2
    exact (hD σ u h0 hσ).differentiableAt
  let D : Module.Dual ℂ (coordinateRing π) :=
    { toFun := fun f => deriv (fun t => f.1 (σ t)) 0
      map_add' := fun f f' => deriv_add (hd f) (hd f')
      map_smul' := fun r f => deriv_const_mul r (hd f) }
  have hD : ∀ f : coordinateRing π, HasDerivAt (fun t => f.1 (σ t)) (D f) 0 := fun f =>
    (hd f).hasDerivAt
  refine ⟨⟨D, fun f f' => ?_, fun f hf => ?_⟩, hD⟩
  · refine ((hD (f * f')).unique ((hD f).mul (hD f'))).trans ?_
    rw [h0]
    ring
  · have h : f = 0 := Subtype.ext (funext fun σ => hf σ (Set.mem_univ σ))
    rw [h, map_zero]

/-- The conjugations by a one-parameter group form a curve whose velocity is a coboundary. -/
theorem exists_curve_coboundary (φ : π →* SpecialLinearGroup (Fin 2) ℂ)
    {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.trace = 0) :
    ∃ A : ℂ → SpecialLinearGroup (Fin 2) ℂ, A 0 = 1 ∧ ∀ γ,
      HasDerivAt (fun t => (conjRep (A t) φ γ).1) ((X - (φ γ).1 * X * (φ γ)⁻¹.1) * (φ γ).1) 0 := by
  have hdet : ∀ t : ℂ, (NormedSpace.exp (t • X)).det = 1 := fun t => by
    rw [Gauge.det_exp_fin_two, trace_smul, hX, smul_zero, Complex.exp_zero]
  let A : ℂ → SpecialLinearGroup (Fin 2) ℂ := fun t => ⟨NormedSpace.exp (t • X), hdet t⟩
  have hinv : ∀ t, (A t)⁻¹.1 = NormedSpace.exp (t • -X) := fun t => by
    have h : A t * ⟨NormedSpace.exp (t • -X), by
        rw [Gauge.det_exp_fin_two, trace_smul, trace_neg, hX, neg_zero, smul_zero,
          Complex.exp_zero]⟩ = 1 := Subtype.ext <| by
      show NormedSpace.exp (t • X) * NormedSpace.exp (t • -X) = 1
      rw [← Matrix.exp_add_of_commute _ _ (by rw [smul_neg]; exact (Commute.refl _).neg_right),
        smul_neg, add_neg_cancel, NormedSpace.exp_zero]
    rw [inv_eq_of_mul_eq_one_right h]
  refine ⟨A, Subtype.ext (by simp [A]), fun γ => ?_⟩
  have hexp : ∀ Y : Matrix (Fin 2) (Fin 2) ℂ,
      HasDerivAt (fun t : ℂ => NormedSpace.exp (t • Y)) Y 0 := fun Y => by
    have h := hasDerivAt_exp_smul_const' (𝕂 := ℂ) Y (0 : ℂ)
    rw [zero_smul, NormedSpace.exp_zero, mul_one] at h
    exact h
  have h3 := ((hexp X).mul_const (φ γ).1).mul (hexp (-X))
  have hfun : (fun t => (conjRep (A t) φ γ).1) =
      fun t => NormedSpace.exp (t • X) * (φ γ).1 * NormedSpace.exp (t • -X) := funext fun t => by
    rw [← hinv]
    rfl
  rw [hfun]
  refine h3.congr_deriv ?_
  have h4 : (φ γ)⁻¹.1 * (φ γ).1 = 1 := congrArg Subtype.val (inv_mul_cancel (φ γ))
  rw [sub_mul, mul_assoc _ (φ γ)⁻¹.1, h4, zero_smul, zero_smul, NormedSpace.exp_zero]
  simp only [mul_one, one_mul, mul_neg, sub_eq_add_neg]

end ComparisonTheorems.GoldmanBracket

end
