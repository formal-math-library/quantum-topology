/-
The constant of the fibre integral of a gluing is the torsion of the glued manifold.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Constant
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.Gluing
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.SequenceExistence

/-!
# The constant of a gluing

For the quadratic form of the seam the Gaussian normalisation times the product of the torsion
half-densities of the pieces, on a basis adapted to a lift of a basis `u` of the residual fields
of the glued manifold, is the torsion half-density of the glued manifold at `u`.

## Main results

* `BVBFV.BoundaryGluing.normalisation_mul_eq_torsion`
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
  {D : ∀ g k, PairResidual P₁ P₂ g →ₗ[ℝ] PairResidual P₁ P₂ k}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
  {L : ∀ g, Submodule ℝ (PairResidual P₁ P₂ g)}

/-- **The constant of the fibre integral of a gluing is the torsion half-density of the glued
manifold.** -/
theorem normalisation_mul_eq_torsion (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hD : IsFormDifferential (pairForm b₁ b₂) (seamForm G G₁ G₂) D)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (hL : IsLagrangianIn (pairForm b₁ b₂) L
      (orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)))
    (hnd : ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G G₁ G₂ g h v w = 0) → v = 0)
    {m : ℕ} {u : GradedBasis (ResidualFields P)} {e f : Fin m → Σ g, PairResidual P₁ P₂ g}
    {v : GradedBasis (PairResidual P₁ P₂)} (h : IsAdapted (pairForm b₁ b₂) Φ L u e f v)
    {c : GradedBasis (PairResidual P₁ P₂) → ℂ} (hc : IsHalfDensity c)
    {T₁ : GradedBasis (ResidualFields P₁) → ℂ} {T₂ : GradedBasis (ResidualFields P₂) → ℂ}
    {T : GradedBasis (ResidualFields P) → ℂ}
    (hprod : ∀ e₁ e₂ e, (∀ g, Set.range (e g) =
      Set.range (fun i => ((e₁ g i, 0) : PairResidual P₁ P₂ g)) ∪
        Set.range (fun i => ((0, e₂ g i) : PairResidual P₁ P₂ g))) →
      c e = T₁ e₁ * T₂ e₂)
    {ħ : ℝ} (hħ : 0 < ħ) (hT₁ : IsTorsionHalfDensity P₁ ħ T₁)
    (hT₂ : IsTorsionHalfDensity P₂ ħ T₂) (hT : IsTorsionHalfDensity P ħ T) :
    gaussianNormalisation (fun r => (e r).1)
        (fun r s => G.seamBilin (e r).1 (e s).1 (e r).2 (e s).2) ħ * c v = T u := by
  obtain ⟨w, hw, hval⟩ :=
    G.exists_normalisation_mul_eq G₁ G₂ hb₁ hb₂ hb hD hΦ hL hnd h hc hħ.ne'
  obtain ⟨a, b', δ, aR, bR, δR, hG⟩ := exists_isGluingSequence G
  have hcx := G.seam_complex G₁ G₂ hb₁ hb₂ hb hD hΦ
  have hQ := G.differential_apply G₁ G₂ hD
  have hdet : (Matrix.of fun r s => pairForm b₁ b₂ ((e r).1 - 1) (e s).1
      (D (e r).1 ((e r).1 - 1) (e r).2) (e s).2).det ≠ 0 := by
    simp only [hQ]
    exact h.det_ne_zero (Q := fun g k x y => G.seamBilin g k x y) hħ.ne'
      (G.isQuadratic_gluedExponent G₁ G₂ hħ.ne').1 (G.hasDegree_gluedExponent G₁ G₂ hħ.ne')
      (fun g k x _ y _ => by rw [G.gluedExponent_residual, G.seamForm_eq])
      (fun g x hx h0 => hnd g x hx fun k y hy => by rw [G.seamForm_eq]; exact h0 k y hy)
      fun _ _ => rfl
  rw [hval]
  exact hG.torsionHalfDensity_glue hb₁ hb₂ hb hΦ hQ (fun g => (hcx g).2.1) (fun g => (hcx g).2.2.1)
    (fun g => (hcx g).1) hħ hT₁ hT₂ hT hc hprod hw (eq_zero_of_det_ne_zero hdet)

end BVBFV.BoundaryGluing
