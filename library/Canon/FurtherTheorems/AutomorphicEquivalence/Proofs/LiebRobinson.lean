/-
The Lieb–Robinson bound of the infinite-volume spectral flow: the proof.
-/
import Canon.Lemmas.FurtherTheorems.SpectralFlow.WeightFlow
import Canon.Lemmas.Quantum.Lattice.QuasiLocalAlgebra
import Canon.FurtherTheorems.AutomorphicEquivalence.Statements

/-!
# The Lieb–Robinson bound of the infinite-volume spectral flow: proof

The spectral flows of the finite volumes have the same limit as the flows of an interaction of
finite norm.  Those obey the bound in every finite volume, with constants that do not depend on the
volume.

## Main results

* `FurtherTheorems.AutomorphicEquivalence.norm_commutator_limitFlow_le_proved`.
-/

open Filter Topology Set
open Quantum.Lattice Quantum.SpectralFlow StandardForms.SpectralFlow FurtherTheorems.SpectralFlow

namespace FurtherTheorems.AutomorphicEquivalence

/-- **The Lieb–Robinson bound of the infinite-volume spectral flow.**

Route: as in the published proof, the generators in finite volumes are sums of local pieces with a
decay independent of the volume (`exists_pieceBound`, by `exists_sum_pieceDecay_le`), the flows
converge to the flow of the limits of the pieces (`exists_normedFlow`, by
`exists_interaction_flow`), and the bound for time-dependent interactions
(`norm_commutator_propagator_le`) passes to the limit (`norm_commutator_limit_le`).
Departures: the convergence comes from a comparison of the flows of local terms
(`exists_forall_norm_conj_sub_le`), which needs no growth condition on the volumes; the
Lieb–Robinson bound of the path, which the source assumes, is proved in
`exists_hasLiebRobinsonBound`; every weight of the source's decay is allowed, by
`integrable_filter`, and one exists by `exists_isWeight_le_mul_exp`; a decay function below `F_Ψ` is
a power times a stretched exponential (`exists_decayFunction`). -/
theorem norm_commutator_limitFlow_le_proved {Γ : Type} [MetricSpace Γ] [DecidableEq Γ]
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
    (γ : ℝ) (hγ : 0 < γ) :
    (∃ (A : Type) (_ : CStarAlgebra A) (ι : ∀ X : Finset Γ, VolumeOp d X →⋆ₐ[ℂ] A),
      IsQuasiLocalAlgebra d ι) ∧
    (∃ w, IsWeight γ w ∧ ∃ K T, ∀ t, T ≤ |t| →
      |w t| ≤ K * |t| * Real.exp (-(2 / 7) * (γ * |t|) / Real.log (γ * |t|) ^ 2)) ∧
    (∃ a > 0, ∃ v > 0, HasLiebRobinsonBound F Φ a v) ∧
    ∀ (A : Type) [CStarAlgebra A] (ι : ∀ X : Finset Γ, VolumeOp d X →⋆ₐ[ℂ] A),
      IsQuasiLocalAlgebra d ι → ∀ w : ℝ → ℝ, IsWeight γ w →
      (∃ K T, ∀ t, T ≤ |t| →
        |w t| ≤ K * |t| * Real.exp (-(2 / 7) * (γ * |t|) / Real.log (γ * |t|) ^ 2)) →
    ∃ (α : ℝ → A ≃⋆ₐ[ℂ] A) (Ψ : ℝ → ∀ X : Finset Γ, VolumeOp d X),
      IsLimitFlow γ w ι Φ Λ α ∧ IsGeneratedBy ι Ψ α ∧
      (∀ a > 0, ∀ v > 0, HasLiebRobinsonBound F Φ a v → ∀ μ > 0, μ < 2 / 7 - δ →
        interactionNorm (flowDecay F μ (γ / (8 * v))) (Icc (0 : ℝ) 1) Ψ < ⊤ ∧
        ∃ G C, IsDecayFunction Γ G C ∧ (∀ r, 0 ≤ r → G r ≤ flowDecay F μ (γ / (8 * v)) r) ∧
          interactionNorm G (Icc (0 : ℝ) 1) Ψ < ⊤) ∧
      ∀ (G : ℝ → ℝ) (C : ℝ), IsDecayFunction Γ G C → interactionNorm G (Icc (0 : ℝ) 1) Ψ < ⊤ →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ (X Y : Finset Γ), Disjoint X Y →
          ∀ (a : VolumeOp d X) (b : VolumeOp d Y),
            ‖α s (ι X a) * ι Y b - ι Y b * α s (ι X a)‖ ≤ 2 * ‖a‖ * ‖b‖ * min 1
              ((Real.exp (2 * (interactionNorm G (Icc (0 : ℝ) 1) Ψ).toReal * C * s) - 1) / C *
                ∑ x ∈ X, ∑ y ∈ Y, G (dist x y)) := by
  obtain ⟨C, hF⟩ := hF
  have hA := exists_isQuasiLocalAlgebra d hd
  refine ⟨hA, exists_isWeight_le_mul_exp hγ (by norm_num), hA.elim fun _ ⟨_, _, hι⟩ =>
    hnorm.imp fun a ha => ⟨ha.1, exists_hasLiebRobinsonBound hι hF hsa
      (fun X => (hdiff X).continuousOn) ha.1 ha.2.1⟩, fun A _ ι hι w hw hdec => ?_⟩
  obtain ⟨hwi, Ψ, hΨ, hΨc, hnormΨ, hlim⟩ :=
    exists_weightFlow hball hF hFgrowth hι hsa hdiff hnorm hγ hw.integrable hdec
  have hΛt : Tendsto Λ atTop atTop := tendsto_atTop_finset_of_monotone hΛ hΛ'
  obtain ⟨α, hα, U, hU, hαU⟩ := hlim Λ hΛt
  refine ⟨α, Ψ, ⟨hι, hw, hwi, hsa, hdiff, hΛ, hΛ', fun X a => hα (ι X a)⟩,
    ⟨hι, fun s _ => hΨ s, fun X => (hΨc X).continuousOn, U, hU, fun X a => hαU (ι X a)⟩, hnormΨ,
    fun G C hG hN s hs X Y hXY a b => ?_⟩
  rw [← interactionNorm_neg] at hN ⊢
  have h := norm_commutator_limit_le hG.pos hG.const_pos hG.sum_mul_le
    (fun r _ X => IsSelfAdjoint.neg (R := VolumeOp d X) (hΨ r X))
    (fun X => (hΨc X).neg.continuousOn) hN.ne hι hΛt
    (fun n => by simpa only [volumeHamiltonian_neg] using hU (Λ n)) hs hXY a b
    (((hαU (ι X a)).tendsto_at hs).comp hΛt)
  rwa [sub_zero, abs_of_nonneg hs.1] at h

end FurtherTheorems.AutomorphicEquivalence
