/-
The value of the fibre integral of a glued state.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.FixedFrame
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Pushforward

/-!
# The value of the fibre integral of a glued state

A glued state is `c exp S` with `S` the glued exponent and `c` the half-density which is `T₁ T₂`
in product bases.  Its fibre integral is `K exp S'` with `S'` the fibre exponent of one frame
`e, f` of the fibre and `K` a half-density, on every basis `u` the normalisation times `c` on the
adapted basis.

## Main results

* `BVBFV.BoundaryGluing.exists_gluedConstant`
* `BVBFV.BoundaryGluing.exists_pushforward_glued_eq`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) {ħ : ℝ} (hħ : ħ ≠ 0)
  {T₁ : GradedBasis (ResidualFields P₁) → ℂ} {T₂ : GradedBasis (ResidualFields P₂) → ℂ}
  {Ψ : GradedBasis (PairResidual P₁ P₂) → List (gluedFields G).Point → ℂ}
  (hΨ : IsGluedState G ħ (perturbativeState G₁ ħ T₁) (perturbativeState G₂ ħ T₂) Ψ)

include hħ hΨ in
/-- **The number before the exponential of a glued state** is a half-density, the product of the
numbers of the pieces in product bases. -/
theorem exists_gluedConstant :
    ∃ c : GradedBasis (PairResidual P₁ P₂) → ℂ, IsHalfDensity c ∧
      (∀ e, Ψ e = c e • exp (G.gluedExponent G₁ G₂ hħ)) ∧
      ∀ e₁ e₂ e, (∀ g, Set.range (e g) =
          Set.range (fun i => ((e₁ g i, 0) : PairResidual P₁ P₂ g)) ∪
            Set.range (fun i => ((0, e₂ g i) : PairResidual P₁ P₂ g))) →
        c e = T₁ e₁ * T₂ e₂ := by
  obtain ⟨c, hc⟩ := G.exists_gluedState_eq_exp G₁ G₂ hħ hΨ
  have hnil : ∀ e, Ψ e [] = c e := fun e => by
    rw [hc e, Pi.smul_apply, exp_nil, smul_eq_mul, mul_one]
  refine ⟨c, fun e e' => ?_, hc, fun e₁ e₂ e he => ?_⟩
  · rw [← hnil e', ← hnil e, hΨ.1 e e', Pi.smul_apply]
  · rw [← hnil e, (G.isSeamPairing_iff G₁ G₂ hħ (T₁ e₁) (T₂ e₂) _).1 (hΨ.2 e₁ e₂ e he),
      Pi.smul_apply, exp_nil, smul_eq_mul, mul_one]

include hħ hΨ in
/-- **The fibre integral of a glued state** in closed form. -/
theorem exists_pushforward_glued_eq
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
    {L : ∀ g, Submodule ℝ (PairResidual P₁ P₂ g)}
    (hnd : ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G G₁ G₂ g h v w = 0) → v = 0)
    {Ψ₀ : GradedBasis (ResidualFields P) → List (stateFields P).Point → ℂ}
    (h : IsPushforward (pairForm b₁ b₂) Φ L (seamForm G G₁ G₂) ħ Ψ Ψ₀) :
    ∃ (c : GradedBasis (PairResidual P₁ P₂) → ℂ) (K : GradedBasis (ResidualFields P) → ℂ) (m : ℕ)
      (e f : Fin m → Σ g, PairResidual P₁ P₂ g),
      IsHalfDensity c ∧ IsHalfDensity K ∧
      (∀ e₁ e₂ e, (∀ g, Set.range (e g) =
          Set.range (fun i => ((e₁ g i, 0) : PairResidual P₁ P₂ g)) ∪
            Set.range (fun i => ((0, e₂ g i) : PairResidual P₁ P₂ g))) →
        c e = T₁ e₁ * T₂ e₂) ∧
      (∀ u, ∃ v, IsAdapted (pairForm b₁ b₂) Φ L u e f v) ∧
      (∀ u v, IsAdapted (pairForm b₁ b₂) Φ L u e f v →
        K u = gaussianNormalisation (fun r => (e r).1)
          (fun r s => G.seamBilin (e r).1 (e s).1 (e r).2 (e s).2) ħ * c v) ∧
      Ψ₀ = fun u => K u • exp (fibreExponent (G.gluedExponent G₁ G₂ hħ) Φ e
            (fun r s => G.seamBilin (e r).1 (e s).1 (e r).2 (e s).2) ħ) := by
  obtain ⟨c, hc, hcΨ, hprod⟩ := G.exists_gluedConstant G₁ G₂ hħ hΨ
  have hΨ₀ := h.isHalfDensity
  rw [G.seamForm_eq_seamBilin G₁ G₂] at h
  have hS := G.isQuadratic_gluedExponent G₁ G₂ hħ
  have hres : ∀ g k, ∀ x ∈ L g, ∀ y ∈ L k,
      G.gluedExponent G₁ G₂ hħ [leftPoint _ x, leftPoint _ y] =
        Complex.I / ħ * (G.seamBilin g k x y : ℂ) := fun g k x _ y _ => by
    rw [G.gluedExponent_residual, G.seamForm_eq]
  have hnd' : ∀ g, ∀ x ∈ L g, (∀ k, ∀ w ∈ L k, G.seamBilin g k x w = 0) → x = 0 :=
    fun g x hx h0 => hnd g x hx fun k w hw => by rw [G.seamForm_eq]; exact h0 k w hw
  obtain ⟨m, e, f, hef⟩ := h.exists_eq_smul_exp_fibreExponent hħ hS.1
    (G.hasDegree_gluedExponent G₁ G₂ hħ) hS.2.2 hres hnd' c hcΨ
  have hval : ∀ u v, IsAdapted (pairForm b₁ b₂) Φ L u e f v → Ψ₀ u =
      (gaussianNormalisation (fun r => (e r).1)
        (fun r s => G.seamBilin (e r).1 (e s).1 (e r).2 (e s).2) ħ * c v) •
          exp (fibreExponent (G.gluedExponent G₁ G₂ hħ) Φ e
            (fun r s => G.seamBilin (e r).1 (e s).1 (e r).2 (e s).2) ħ) := fun u v hv =>
    h.apply_exp_fibreExponent hħ hS.1 (G.hasDegree_gluedExponent G₁ G₂ hħ) hS.2.2 hres hnd' c hcΨ hv
  have hnil : ∀ u v, IsAdapted (pairForm b₁ b₂) Φ L u e f v → Ψ₀ u [] =
      gaussianNormalisation (fun r => (e r).1)
        (fun r s => G.seamBilin (e r).1 (e s).1 (e r).2 (e s).2) ħ * c v := fun u v hv => by
    rw [hval u v hv, Pi.smul_apply, exp_nil, smul_eq_mul, mul_one]
  refine ⟨c, fun u => Ψ₀ u [], m, e, f, hc, fun u u' => ?_, hprod,
    fun u => (hef u).imp fun v hv => hv.1, hnil, funext fun u => ?_⟩
  · show Ψ₀ u' [] = _
    rw [hΨ₀ u u', Pi.smul_apply]
  · obtain ⟨v, hv, -⟩ := hef u
    show Ψ₀ u = Ψ₀ u [] • _
    rw [hnil u v hv, hval u v hv]

end BVBFV.BoundaryGluing
