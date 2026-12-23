/-
The number in front of the fibre integral of a glued state.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Constant
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.Existence
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Pushforward
import Canon.Lemmas.FieldTheory.BVBFV.SeamComplex
import Canon.Lemmas.FieldTheory.BVBFV.SeamReversal

/-!
# The constant of the seam

For the quadratic form of the seam the Gaussian normalisation times a half-density on an adapted
basis is the half-density on the torsion basis `Φ u, e, D e` times powers of `2πħ` and `i/ħ`.

## Main results

* `BVBFV.BoundaryGluing.exists_normalisation_mul_eq`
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

/-- **The Gaussian normalisation of the seam** turns the half-density on an adapted basis into
that on the torsion basis, up to powers of `2πħ` and `i/ħ`. -/
theorem exists_normalisation_mul_eq (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hD : IsFormDifferential (pairForm b₁ b₂) (seamForm G G₁ G₂) D)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)
    (hL : IsLagrangianIn (pairForm b₁ b₂) L
      (orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)))
    (hnd : ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G G₁ G₂ g h v w = 0) → v = 0)
    {m : ℕ} {u : GradedBasis (ResidualFields P)} {e f : Fin m → Σ g, PairResidual P₁ P₂ g}
    {v : GradedBasis (PairResidual P₁ P₂)} (h : IsAdapted (pairForm b₁ b₂) Φ L u e f v)
    {c : GradedBasis (PairResidual P₁ P₂) → ℂ} (hc : IsHalfDensity c) {ħ : ℝ} (hħ : ħ ≠ 0) :
    ∃ w : GradedBasis (PairResidual P₁ P₂),
      (∀ k x, x ∈ Set.range (w k) ↔ (∃ i, x = Φ k (u k i)) ∨ (∃ r, e r = ⟨k, x⟩) ∨
        ∃ r, (⟨(e r).1 - 1, D (e r).1 ((e r).1 - 1) (e r).2⟩ :
          Σ g, PairResidual P₁ P₂ g) = ⟨k, x⟩) ∧
      gaussianNormalisation (fun r => (e r).1)
          (fun r s => G.seamBilin (e r).1 (e s).1 (e r).2 (e s).2) ħ * c v =
        ((2 * Real.pi * ħ : ℝ) : ℂ) ^ ((Fintype.card {r // Even (e r).1} : ℂ) / 2) *
          (Complex.I / ħ) ^ (Fintype.card {r // Odd (e r).1} / 2) * c w := by
  have hQ := G.differential_apply G₁ G₂ hD
  have hS := isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic
  have hinj := IsOddSymplectic.injective_of_preserves hb.isOddSymplectic hΦ.1
  have hW : ∀ g x, x ∈ orthogonal (pairForm b₁ b₂) (fun g => LinearMap.range (Φ g)) g ↔
      ∀ k y, pairForm b₁ b₂ g k x (Φ k y) = 0 := fun g x =>
    mem_orthogonal.trans ⟨fun H k y => H k _ ⟨y, rfl⟩, fun H k _ ⟨y, hy⟩ => hy ▸ H k y⟩
  have hnd' : ∀ g, ∀ x ∈ L g, (∀ k, ∀ y ∈ L k, G.seamBilin g k x y = 0) → x = 0 :=
    fun g x hx h0 => hnd g x hx fun k y hy => by rw [G.seamForm_eq]; exact h0 k y hy
  have hdet : (Matrix.of fun r s =>
      G.seamBilin (e r).1 (e s).1 (e r).2 (e s).2).det ≠ 0 :=
    h.det_ne_zero (Q := fun g k x y => G.seamBilin g k x y) hħ
      (G.isQuadratic_gluedExponent G₁ G₂ hħ).1 (G.hasDegree_gluedExponent G₁ G₂ hħ)
      (fun g k x _ y _ => by rw [G.gluedExponent_residual, G.seamForm_eq]) hnd' fun _ _ => rfl
  exact h.exists_normalisation_mul_eq (D := D) (J := pairReversal P₁ P₂) hS hinj hL hnd' hQ
    (G.seamDifferential_sq hb₁ hb₂ hD.1 hQ)
    (fun g x _ => (hW _ _).2 fun k y => by
      by_cases hk : pairForm b₁ b₂ (g - 1) k (D g (g - 1) x) (Φ k y) = 0
      · exact hk
      · refine absurd (G.differential_symm hQ k g (Φ k y) x ?_) hk
        rw [G.differential_identification hb₁ hb₂ hQ hΦ, map_zero]
        rfl)
    (fun g x hx => G.classReversal_mem_orthogonal hb₁ hb₂ hΦ hx)
    G.seamBilin_classReversal (fun g k x y => G.add_eq_zero_of_seamBilin_ne_zero)
    G.seamBilin_symm hdet hc ħ

end BVBFV.BoundaryGluing
