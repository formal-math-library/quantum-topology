/-
The fibre integral of the glued state of abelian BF theory starts with the torsion.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Value
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.Constant

/-!
# The fibre integral of a glued state and the torsion

For torsion half-densities on the pieces, the fibre integral of the glued state over any
Lagrangian with nondegenerate form of the seam is the torsion half-density of the glued manifold
times the exponential of the fibre exponent.

## Main results

* `BVBFV.BoundaryGluing.exists_pushforward_glued_eq_torsion`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.BoundaryGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂)
  {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
  {L : ∀ g, Submodule ℝ (PairResidual P₁ P₂ g)}

/-- **The fibre integral of a glued state is the torsion half-density times an exponential.** -/
theorem exists_pushforward_glued_eq_torsion {ħ : ℝ} (hħ : 0 < ħ) (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    {T₁ : GradedBasis (ResidualFields P₁) → ℂ} {T₂ : GradedBasis (ResidualFields P₂) → ℂ}
    {T : GradedBasis (ResidualFields P) → ℂ}
    (hT₁ : IsTorsionHalfDensity P₁ ħ T₁) (hT₂ : IsTorsionHalfDensity P₂ ħ T₂)
    (hT : IsTorsionHalfDensity P ħ T)
    {Ψ : GradedBasis (PairResidual P₁ P₂) → List (gluedFields G).Point → ℂ}
    (hΨ : IsGluedState G ħ (perturbativeState G₁ ħ T₁) (perturbativeState G₂ ħ T₂) Ψ)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (hnd : ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G G₁ G₂ g h v w = 0) → v = 0)
    {Ψ₀ : GradedBasis (ResidualFields P) → List (stateFields P).Point → ℂ}
    (h : IsPushforward (pairForm b₁ b₂) Φ L (seamForm G G₁ G₂) ħ Ψ Ψ₀) :
    ∃ (m : ℕ) (e f : Fin m → Σ g, PairResidual P₁ P₂ g),
      (∀ u, ∃ v, IsAdapted (pairForm b₁ b₂) Φ L u e f v) ∧
      Ψ₀ = fun u => T u • exp (fibreExponent (G.gluedExponent G₁ G₂ hħ.ne') Φ e
        (fun r s => G.seamBilin (e r).1 (e s).1 (e r).2 (e s).2) ħ) := by
  obtain ⟨c, K, m, e, f, hc, -, hprod, hex, hK, hΨ₀⟩ :=
    G.exists_pushforward_glued_eq G₁ G₂ hħ.ne' hΨ hnd h
  obtain ⟨D, hD, -⟩ := G.exists_unique_seamDifferential hb₁ hb₂ G₁ G₂
  refine ⟨m, e, f, hex, hΨ₀.trans (funext fun u => ?_)⟩
  obtain ⟨v, hv⟩ := hex u
  rw [hK u v hv,
    G.normalisation_mul_eq_torsion G₁ G₂ hb₁ hb₂ hb hD hΦ h.2.2.1 hnd hv hc hprod hħ hT₁ hT₂ hT]

end BVBFV.BoundaryGluing
