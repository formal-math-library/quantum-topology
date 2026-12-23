/-
Proof: the generating interaction of the infinite-volume spectral flow.
-/
import Canon.Lemmas.FurtherTheorems.SpectralFlow.WeightFlow
import Canon.Lemmas.Quantum.Lattice.QuasiLocalAlgebra
import Canon.FurtherTheorems.AutomorphicEquivalence.Statements

/-!
# The generating interaction of the infinite-volume spectral flow

The generators of the spectral flows in finite volumes are sums of quasi-local pieces. Grouped by
their supports the pieces converge to the terms of an interaction, whose flow is the limit of the
spectral flows, and the limit carries the states with energies in the gapped interval along.
-/

open Filter Topology Set
open Quantum.Lattice Quantum.SpectralFlow StandardForms.SpectralFlow
open FurtherTheorems.SpectralFlow

namespace FurtherTheorems.AutomorphicEquivalence

/-- The interaction that generates the infinite-volume spectral flow of a gapped path.

Route: the source's flow of the spectral projections in finite volumes and its lemma on states and
converging automorphisms are joined in `limitStates_eq_image`, from `bijOn_limitStates_Icc`; its
decay of the generator's terms, for every Lieb–Robinson velocity, is `exists_pieceBound`; its
thermodynamic limit of the flows and the flow of the interaction are `exists_interaction_flow`.
These are joined in `exists_normedFlow`.
Departures: the Lieb–Robinson bound that the source assumes is proved in
`exists_hasLiebRobinsonBound`; every weight of the source's decay is allowed, by
`integrable_filter`, and one exists by `exists_isWeight_le_mul_exp`; a function with the properties
of a decay function below `F_Ψ` is `exists_decayFunction`. -/
theorem exists_generatingInteraction_proved {Γ : Type} [MetricSpace Γ] [DecidableEq Γ]
    (hball : ∃ κ ν : ℝ, ∀ (x : Γ) (r : ℝ) (S : Finset Γ), 1 ≤ r → (∀ y ∈ S, dist x y ≤ r) →
      (S.card : ℝ) ≤ κ * r ^ ν)
    (F : ℝ → ℝ) (hF : ∃ C, IsDecayFunction Γ F C) (δ : ℝ) (_hδ : δ < 2 / 7)
    (hFgrowth : ∃ C : ℝ, ∀ r, 1 < r → Real.exp (-δ * r / Real.log r ^ 2) ≤ C * F r)
    (d : Γ → ℕ) (hd : ∀ x, 1 ≤ d x) (Φ : ℝ → ∀ X : Finset Γ, VolumeOp d X)
    (hsa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X))
    (hdiff : ∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1))
    (hnorm : ∃ a > 0, interactionNorm (fun r => Real.exp (-a * r) * F r) (Icc (0 : ℝ) 1) Φ < ⊤ ∧
      interactionNorm (fun r => Real.exp (-a * r) * F r) (Icc (0 : ℝ) 1)
        (fun s X => (X.card : ℂ) • derivWithin (fun r => Φ r X) (Icc 0 1) s) < ⊤)
    (Λ : ℕ → Finset Γ) (hΛ : Monotone Λ) (hΛ' : ∀ x, ∃ n, x ∈ Λ n)
    (_hΛdist : ∃ b > 0, ∀ m n : ℕ, ∀ x ∈ Λ m, ∀ y ∉ Λ n, b * ((n : ℝ) - m) ≤ dist x y)
    (_hΛcard : ∃ b p : ℝ, ∀ n : ℕ, 1 ≤ n → ((Λ n).card : ℝ) ≤ b * (n : ℝ) ^ p)
    (l u : ℝ → ℝ) (hl : ContinuousOn l (Icc 0 1)) (hu : ContinuousOn u (Icc 0 1))
    (γ : ℝ) (hγ : 0 < γ)
    (hgap : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1,
      (spectrum ℝ (volumeHamiltonian (Φ s) (Λ n)) ∩ Icc (l s) (u s)).Nonempty ∧
      ∀ e ∈ spectrum ℝ (volumeHamiltonian (Φ s) (Λ n)),
        e ∈ Icc (l s) (u s) ∨ e ≤ l s - γ ∨ u s + γ ≤ e) :
    (∃ (A : Type) (_ : CStarAlgebra A) (ι : ∀ X : Finset Γ, VolumeOp d X →⋆ₐ[ℂ] A),
      IsQuasiLocalAlgebra d ι) ∧
    (∃ w, IsWeight γ w ∧ ∃ K T, ∀ t, T ≤ |t| →
      |w t| ≤ K * |t| * Real.exp (-(2 / 7) * (γ * |t|) / Real.log (γ * |t|) ^ 2)) ∧
    (∃ a > 0, ∃ v > 0, HasLiebRobinsonBound F Φ a v) ∧
    ∀ (A : Type) [CStarAlgebra A] (ι : ∀ X : Finset Γ, VolumeOp d X →⋆ₐ[ℂ] A)
      (hι : IsQuasiLocalAlgebra d ι) (w : ℝ → ℝ), IsWeight γ w →
      (∃ K T, ∀ t, T ≤ |t| →
        |w t| ≤ K * |t| * Real.exp (-(2 / 7) * (γ * |t|) / Real.log (γ * |t|) ^ 2)) →
    ∃ α : ℝ → A ≃⋆ₐ[ℂ] A,
      (∀ a, TendstoUniformlyOn (fun n s => flow (Quantum.SpectralFlow.filter w)
        (fun r => ι (Λ n) (volumeHamiltonian (Φ r) (Λ n))) 0 s a) (fun s => α s a) atTop
        (Icc 0 1)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, limitStates hι (Φ s) Λ (fun _ => Icc (l s) (u s)) =
        (fun ω : A →ₗ[ℂ] ℂ => ω ∘ₗ (α s).toAlgEquiv.toLinearMap) ''
          limitStates hι (Φ 0) Λ (fun _ => Icc (l 0) (u 0))) ∧
      ∃ Ψ : ℝ → ∀ X : Finset Γ, VolumeOp d X,
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Ψ s X)) ∧
        (∀ X, ContinuousOn (fun s => Ψ s X) (Icc 0 1)) ∧
        (∀ a > 0, ∀ v > 0, HasLiebRobinsonBound F Φ a v → ∀ μ > 0, μ < 2 / 7 - δ →
          interactionNorm (flowDecay F μ (γ / (8 * v))) (Icc (0 : ℝ) 1) Ψ < ⊤ ∧
          ∃ G C, IsDecayFunction Γ G C ∧ (∀ r, 0 ≤ r → G r ≤ flowDecay F μ (γ / (8 * v)) r) ∧
            interactionNorm G (Icc (0 : ℝ) 1) Ψ < ⊤) ∧
        ∃ U : ∀ X : Finset Γ, ℝ → VolumeOp d X,
          (∀ X, IsPropagator (fun r => -volumeHamiltonian (Ψ r) X) 0 (U X)) ∧
          ∀ a, TendstoUniformlyOn (fun X s => star (ι X (U X s)) * a * ι X (U X s))
            (fun s => α s a) atTop (Icc 0 1) := by
  obtain ⟨C, hF⟩ := hF
  have hA := exists_isQuasiLocalAlgebra d hd
  refine ⟨hA, exists_isWeight_le_mul_exp hγ (by norm_num), hA.elim fun _ ⟨_, _, hι⟩ =>
    hnorm.imp fun a ha => ⟨ha.1, exists_hasLiebRobinsonBound hι hF hsa
      (fun X => (hdiff X).continuousOn) ha.1 ha.2.1⟩, fun A _ ι hι w hw hdec => ?_⟩
  obtain ⟨hwi, Ψ, hΨ, hΨc, hnormΨ, hlim⟩ :=
    exists_weightFlow hball hF hFgrowth hι hsa hdiff hnorm hγ hw.integrable hdec
  obtain ⟨α, hα, hU⟩ := hlim Λ (tendsto_atTop_finset_of_monotone hΛ hΛ')
  exact ⟨α, hα, fun s hs => limitStates_eq_image hι hsa hdiff hl hu hγ hgap hw hwi hs fun a =>
    (hα a).tendsto_at hs, Ψ, fun s _ => hΨ s, fun X => (hΨc X).continuousOn, hnormΨ, hU⟩

end FurtherTheorems.AutomorphicEquivalence
