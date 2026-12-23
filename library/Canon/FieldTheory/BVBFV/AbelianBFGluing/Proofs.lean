/-
The gluing theorem for the states of abelian BF theory.
-/
import Canon.FieldTheory.BVBFV.AbelianBFGluing.Statements
import Canon.FieldTheory.BVBFV.Proofs.TorsionHalfDensity
import Canon.Lemmas.FieldTheory.BVBFV.BoundarySquare
import Canon.Lemmas.FieldTheory.BVBFV.Gaussian.BVPushforward
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Comparison
import Canon.Lemmas.FieldTheory.BVBFV.Glued.MasterEquation
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Value
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.FieldTheory.BVBFV.ReducedFields.Embedding
import Canon.Lemmas.FieldTheory.BVBFV.TorsionGluing.State

/-!
# Proof of the gluing theorem of abelian BF theory

The fibre integral of the glued state is the torsion half-density of the glued manifold times the
exponential of the fibre exponent, which is compared with the action of a gauge fixing.

Route: the structure of the seam complex from the exact sequence of the gluing, Gaussian fibre
integrals, gluing of torsion, comparison of the exponents by period vectors.

## Main results

* `BVBFV.abelianBF_gluing_proved`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- Every gauge fixing has exactly one perturbative state. -/
theorem existsUnique_isAbelianState {n : ℕ} {P : PolarisedManifold n} (G : GaugeFixing P) (ħ : ℝ) :
    ∃! ψ, IsAbelianState G ħ ψ := by
  obtain ⟨T, hT⟩ := exists_isTorsionHalfDensity P ħ
  refine ⟨_, ⟨T, hT, rfl⟩, ?_⟩
  rintro _ ⟨T', hT', rfl⟩
  rw [hT'.eq hT]

/-- **The glued state of abelian BF theory is the state of the glued manifold.**

Route: the computation of the source, step by step. * Residual fields are paired by Lefschetz
duality (`BVBFV.IsResidualPairing.isOddSymplectic`), and propagators exist
(`BVBFV.nonempty_gaugeFixing`). * The Gaussian integral over the boundary fields on the seam gives
the glued state (`BVBFV.BoundaryGluing.existsUnique_isGluedState`). All these states solve the
master equation (`BVBFV.solvesMasterEquation_perturbativeState`,
`BVBFV.BoundaryGluing.solvesMasterEquation_gluedState`). * The maps `h₁` and `h₂` that extend
classes over the seam are isomorphisms (`BVBFV.SeamSplitting.bijective_gluingA`,
`BVBFV.SeamSplitting.bijective_gluingB`). So the residual fields of the glued manifold embed as a
reduced space (`BVBFV.exists_isReducedEmbedding`) with an acyclic complement
(`BVBFV.BoundaryGluing.seam_complex`). * The Gaussian integral over the redundant fields exists and
is unique (`BVBFV.BoundaryGluing.existsUnique_isPushforward_glued`, in every frame
`BVBFV.IsPushforward.isBVPushforward`, `BVBFV.IsBVPushforward.unique`). * Torsions and phases are
multiplicative along the exact sequence of the gluing (`BVBFV.exists_isGluingSequence`,
`BVBFV.IsGluingSequence.torsionHalfDensity_glue`), so the integral has the torsion of the glued
manifold (`BVBFV.BoundaryGluing.exists_pushforward_glued_eq_torsion`).

Departures: propagators come neither from Hodge theory nor from image charges; they are a parametrix
minus a smooth form with the boundary conditions, which exists by a comparison of periods. Instead
of identifying the glued propagator with a propagator of the glued manifold and invoking the change
of data, the exponent of the fibre integral is compared with the action of any gauge fixing by
period vectors (`BVBFV.BoundaryGluing.areEquivalent_fibreExponent_gluedExponent`). -/
theorem abelianBF_gluing_proved {n : ℕ} {ħ : ℝ} (hħ : 0 < ħ) {P₁ P₂ P : PolarisedManifold n}
    (G : BoundaryGluing P₁ P₂ P) :
    (∃! b₁, IsResidualPairing P₁ b₁) ∧ (∃! b₂, IsResidualPairing P₂ b₂) ∧
    (∃! b, IsResidualPairing P b) ∧
    (∀ f ∈ formalFunctions (stateFields P) ℂ,
      abelianBoundaryOperator P ħ (abelianBoundaryOperator P ħ f) = 0) ∧
    ∀ b₁ b₂ b, IsResidualPairing P₁ b₁ → IsResidualPairing P₂ b₂ → IsResidualPairing P b →
      IsOddSymplectic b₁ ∧ IsOddSymplectic b₂ ∧ IsOddSymplectic b ∧
      Nonempty (GaugeFixing P₁) ∧ Nonempty (GaugeFixing P₂) ∧ Nonempty (GaugeFixing P) ∧
      (∀ G₁ : GaugeFixing P₁, ∃! ψ₁, IsAbelianState G₁ ħ ψ₁) ∧
      (∀ G₂ : GaugeFixing P₂, ∃! ψ₂, IsAbelianState G₂ ħ ψ₂) ∧
      (∀ G₀ : GaugeFixing P, ∃! ψ, IsAbelianState G₀ ħ ψ) ∧
      ∀ (G₁ : GaugeFixing P₁) (G₂ : GaugeFixing P₂) (G₀ : GaugeFixing P) ψ₁ ψ₂ ψ,
        IsAbelianState G₁ ħ ψ₁ → IsAbelianState G₂ ħ ψ₂ → IsAbelianState G₀ ħ ψ →
        IsState ψ ∧ SolvesMasterEquation b ħ ψ ∧
        (∃! Ψ, IsGluedState G ħ ψ₁ ψ₂ Ψ) ∧
        ∀ Ψ, IsGluedState G ħ ψ₁ ψ₂ Ψ →
          IsState Ψ ∧ SolvesMasterEquation (pairForm b₁ b₂) ħ Ψ ∧
          (∃! D, IsFormDifferential (pairForm b₁ b₂) (seamForm G G₁ G₂) D) ∧
          (∃ Φ, IsReducedEmbedding G Φ) ∧
          ∀ D, IsFormDifferential (pairForm b₁ b₂) (seamForm G G₁ G₂) D →
            (∀ g k l, (D k l).comp (D g k) = 0) ∧
            ∀ Φ, IsReducedEmbedding G Φ →
              (∀ g h v w, pairForm b₁ b₂ g h (Φ g v) (Φ h w) = b g h v w) ∧
              let V'' := orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)
              (∀ g, Function.Injective (Φ g) ∧
                LinearMap.ker (D g (g - 1)) =
                  LinearMap.range (Φ g) ⊔ LinearMap.range (D (g + 1) g) ∧
                Disjoint (LinearMap.range (Φ g)) (LinearMap.range (D (g + 1) g)) ∧
                IsCompl (LinearMap.range (Φ g)) (V'' g) ∧
                V'' g ⊓ LinearMap.ker (D g (g - 1)) = (V'' (g + 1)).map (D (g + 1) g)) ∧
              (∃ L, IsLagrangianIn (pairForm b₁ b₂) L V'' ∧
                ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G G₁ G₂ g h v w = 0) → v = 0) ∧
              ∀ L, IsLagrangianIn (pairForm b₁ b₂) L V'' →
                (∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G G₁ G₂ g h v w = 0) → v = 0) →
                (∃! Ψ₀, IsBVPushforward (pairForm b₁ b₂) Φ L (seamForm G G₁ G₂) (√ħ : ℂ) Ψ Ψ₀) ∧
                ∀ Ψ₀, IsBVPushforward (pairForm b₁ b₂) Φ L (seamForm G G₁ G₂) (√ħ : ℂ) Ψ Ψ₀ →
                  AreEquivalent b ħ ψ Ψ₀ := by
  refine ⟨exists_unique_isResidualPairing P₁, exists_unique_isResidualPairing P₂,
    exists_unique_isResidualPairing P,
    fun f hf => abelianBoundaryOperator_abelianBoundaryOperator P ħ hf,
    fun b₁ b₂ b hb₁ hb₂ hb => ?_⟩
  refine ⟨hb₁.isOddSymplectic, hb₂.isOddSymplectic, hb.isOddSymplectic, nonempty_gaugeFixing P₁,
    nonempty_gaugeFixing P₂, nonempty_gaugeFixing P,
    fun G₁ => existsUnique_isAbelianState G₁ ħ, fun G₂ => existsUnique_isAbelianState G₂ ħ,
    fun G₀ => existsUnique_isAbelianState G₀ ħ,
    fun G₁ G₂ G₀ ψ₁ ψ₂ ψ hψ₁ hψ₂ hψ => ?_⟩
  obtain ⟨T₁, hT₁, rfl⟩ := hψ₁
  obtain ⟨T₂, hT₂, rfl⟩ := hψ₂
  obtain ⟨T, hT, rfl⟩ := hψ
  have hħ' : ħ ≠ 0 := hħ.ne'
  refine ⟨isState_perturbativeState G₀ hT.1, solvesMasterEquation_perturbativeState G₀ hb hħ' T,
    G.existsUnique_isGluedState G₁ G₂ hħ' hT₁.1 hT₂.1, fun Ψ hΨ => ?_⟩
  refine ⟨G.isState_of_isGluedState G₁ G₂ hħ' hΨ,
    G.solvesMasterEquation_gluedState G₁ G₂ hħ' hb₁ hb₂ hΨ,
    G.exists_unique_seamDifferential hb₁ hb₂ G₁ G₂,
    exists_isReducedEmbedding G, fun D hD => ?_⟩
  refine ⟨G.seamDifferential_comp_self G₁ G₂ hb₁ hb₂ hD, fun Φ hΦ' => ?_⟩
  have hΦ := hΦ'.isCompatibleIdentification hb₁ hb₂ hb
  refine ⟨hΦ.1, G.seam_complex G₁ G₂ hb₁ hb₂ hb hD hΦ,
    G.exists_seamLagrangian G₁ G₂ hb₁ hb₂ hb hD hΦ, fun L hL hnd => ?_⟩
  obtain ⟨Ψ₁, hΨ₁, -⟩ := G.existsUnique_isPushforward_glued G₁ G₂ hħ'
    (isOddSymplectic_pairForm hb₁.isOddSymplectic hb₂.isOddSymplectic) hb.isOddSymplectic hΦ.1
    hL hnd hΨ
  have h := hΨ₁.isBVPushforward hħ
  refine ⟨⟨Ψ₁, h, fun Ψ₀ hΨ₀ => hΨ₀.unique h⟩, fun Ψ₀ hΨ₀ => ?_⟩
  obtain rfl := hΨ₀.unique h
  obtain ⟨m, e, f, hframe, rfl⟩ :=
    G.exists_pushforward_glued_eq_torsion G₁ G₂ hħ hb₁ hb₂ hb hT₁ hT₂ hT hΨ hΦ hnd hΨ₁
  obtain ⟨u⟩ : Nonempty (GradedBasis (ResidualFields P)) := by
    have := finiteDimensional_residualFields P
    exact ⟨fun g => Module.finBasis ℝ _⟩
  obtain ⟨v, hv⟩ := hframe u
  exact G.areEquivalent_fibreExponent_gluedExponent G₁ G₂ hħ' hb₁ hb₂ hb hΦ hL hnd hv G₀ hT.1

end BVBFV
