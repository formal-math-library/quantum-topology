/-
The states of abelian BF theory and their gluing in the space of functionals with smooth kernels.
-/
import Canon.FieldTheory.BVBFV.BVPushforward
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.BVPushforward
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Comparison
import Canon.Lemmas.FieldTheory.BVBFV.ReducedFields.Embedding
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.State

/-!
# The gluing of states with smooth kernels

A state of a BV-BFV theory has values in functionals of the boundary fields with distributional
kernels.  In abelian BF theory all kernels are smooth: those of the state of a gauge fixing, of a
glued state and of its fibre integral.  The fibre integral of the glued state and the state of the
glued manifold also differ by `(ħ²Δ + Ω) χ` for some `χ` with smooth kernels, without a change of
sign.

## Main results

* `BVBFV.IsAbelianState.isRegular`
* `BVBFV.BoundaryGluing.isRegular_gluedState`
* `BVBFV.BoundaryGluing.areCohomologous_pushforward`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {ħ : ℝ}

/-- **The state of abelian BF theory has smooth kernels.** -/
theorem IsAbelianState.isRegular {G : GaugeFixing P}
    {ψ : GradedBasis (ResidualFields P) → List (stateFields P).Point → ℂ}
    (h : IsAbelianState G ħ ψ) (e : GradedBasis (ResidualFields P)) : IsRegular (ψ e) := by
  obtain ⟨T, -, rfl⟩ := h
  rw [perturbativeState_eq]
  exact ((isRegular_complexAction G).smul _).exp.smul _

namespace BoundaryGluing

variable (G : BoundaryGluing P₁ P₂ P) {G₁ : GaugeFixing P₁} {G₂ : GaugeFixing P₂}
  {ψ₁ : GradedBasis (ResidualFields P₁) → List (stateFields P₁).Point → ℂ}
  {ψ₂ : GradedBasis (ResidualFields P₂) → List (stateFields P₂).Point → ℂ}
  {Ψ : GradedBasis (PairResidual P₁ P₂) → List (gluedFields G).Point → ℂ}

/-- **The glued state of abelian BF theory has smooth kernels.** -/
theorem isRegular_gluedState (hħ : ħ ≠ 0) (h₁ : IsAbelianState G₁ ħ ψ₁)
    (h₂ : IsAbelianState G₂ ħ ψ₂) (hΨ : IsGluedState G ħ ψ₁ ψ₂ Ψ)
    (e : GradedBasis (PairResidual P₁ P₂)) : IsRegular (Ψ e) := by
  obtain ⟨T₁, -, rfl⟩ := h₁
  obtain ⟨T₂, -, rfl⟩ := h₂
  obtain ⟨c, hc⟩ := G.exists_gluedState_eq_exp G₁ G₂ hħ hΨ
  exact hc e ▸ (G.isRegular_gluedExponent G₁ G₂ hħ).exp.smul _

/-- **The fibre integral of the glued state of abelian BF theory is cohomologous to the state of the
glued manifold**: the difference of the two is `(ħ²Δ + Ω) χ` for a half-density `χ` of degree `-1`,
and this `χ` as well as the fibre integral have smooth kernels. -/
theorem areCohomologous_pushforward (hħ : 0 < ħ)
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    (hb₁ : IsResidualPairing P₁ b₁) (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (h₁ : IsAbelianState G₁ ħ ψ₁) (h₂ : IsAbelianState G₂ ħ ψ₂) (hΨ : IsGluedState G ħ ψ₁ ψ₂ Ψ)
    {G₀ : GaugeFixing P} {ψ : GradedBasis (ResidualFields P) → List (stateFields P).Point → ℂ}
    (hψ : IsAbelianState G₀ ħ ψ) {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g}
    (hΦ : IsReducedEmbedding G Φ) {L : ∀ g, Submodule ℝ (PairResidual P₁ P₂ g)}
    (hL : IsLagrangianIn (pairForm b₁ b₂) L
      (orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)))
    (hnd : ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G G₁ G₂ g h v w = 0) → v = 0)
    {Ψ₀ : GradedBasis (ResidualFields P) → List (stateFields P).Point → ℂ}
    (h₀ : IsBVPushforward (pairForm b₁ b₂) Φ L (seamForm G G₁ G₂) (√ħ : ℂ) Ψ Ψ₀) :
    (∀ e, IsRegular (Ψ₀ e)) ∧ AreCohomologous b ħ ψ Ψ₀ := by
  obtain ⟨T₁, hT₁, rfl⟩ := h₁
  obtain ⟨T₂, hT₂, rfl⟩ := h₂
  obtain ⟨T, hT, rfl⟩ := hψ
  have hpf := isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic
  have hΦ' := hΦ.isCompatibleIdentification hb₁ hb₂ hb
  obtain ⟨Ψ', hΨ', -⟩ := G.existsUnique_isPushforward_glued G₁ G₂ hħ.ne' hpf hb.isOddSymplectic
    hΦ'.1 hL hnd hΨ
  obtain rfl := h₀.unique (hΨ'.isBVPushforward hħ)
  obtain ⟨m, e, f, hframe, rfl⟩ :=
    G.exists_pushforward_glued_eq_torsion G₁ G₂ hħ hb₁ hb₂ hb hT₁ hT₂ hT hΨ hΦ' hnd hΨ'
  obtain ⟨u⟩ : Nonempty (GradedBasis (ResidualFields P)) := by
    have := finiteDimensional_residualFields P
    exact ⟨fun g => Module.finBasis ℝ _⟩
  obtain ⟨v, hv⟩ := hframe u
  have hE := (G.isSolution_gluedExponent G₁ G₂ hħ.ne' hb₁ hb₂).fibreExponent_of_nondegenerate hpf hL
    hħ.ne' (fun g k x y => by rw [G.gluedExponent_residual, G.seamForm_eq]) hv
    (fun g x hx h => hnd g x hx fun k y hy => by rw [G.seamForm_eq]; exact h k y hy)
    hb.isOddSymplectic hΦ'.1
  exact ⟨fun e => ((isRegular_iff _).2 ⟨hE.mem, hE.kernels⟩).exp.smul _,
    G.areCohomologous_fibreExponent_gluedExponent G₁ G₂ hħ.ne' hb₁ hb₂ hb hΦ' hL hnd hv G₀ hT.1⟩

end BoundaryGluing

end BVBFV
