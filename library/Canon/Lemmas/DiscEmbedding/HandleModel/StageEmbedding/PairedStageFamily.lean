import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.PairedPlanar

/-!
# The stages of paired discs, all together

The sockets of paired discs, numbered by stage, couple and slot, with a frame of each stage and,
for small sizes, turns, crosses and planar maps.

## Main results

* `DiscEmbedding.PairedDiscs.exists_pairedStages`: frames and planar maps of all stages.
-/

open Set Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding.PairedDiscs

open StageEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {J : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

/-- **The stages of paired discs.** -/
theorem exists_pairedStages [T2Space M] [IsManifold J ∞ M] (P : PairedDiscs J M ι) (ε δ : ℝ)
    (j : Bool → {k // k ∈ P.couples} → ℤ) (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ)
    (hδr : δ ≤ P.radius)
    (hsock : ∀ k s, IsTube J circlePeriods (P.socket ε δ s k) ∧
      ∀ q, P.socket ε δ s k q ∈ ⋃ i, P.stage ε i ↔ q.2 = 0) :
    ∃ (n : ι → ℕ) (q : (Σ i, Fin (n i) × Bool) → {k // k ∈ P.couples} × Bool),
      Bijective q ∧
      ∃ (e : ι → ℝ) (c : ι → Bool → ℝ) (φ : ι → Bool → ℝ → ℝ) (N : ι → M × ℂ → M) (κ : ι → ℝ),
        (∀ i, IsStageFrame J (P.toFun i) (e i)
          (fun l s => P.turnedSocket ε δ (j (q ⟨i, (l, s)⟩).2 (q ⟨i, (l, s)⟩).1)
            (q ⟨i, (l, s)⟩).2 (q ⟨i, (l, s)⟩).1)
          (c i) (φ i) (P.stage ε i) (N i) (κ i)) ∧
        ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ),
          ∃ (T : Bool → ℝ → ℝ) (β : Fin (n i) → ℝ × ℝ × ℝ → M) (θ : ℂ → M),
            (∀ s, IsTurn (c i s) (φ i s) η (T s)) ∧
            (∀ l, ContinuousOn (β l) SaddleBlock.surface ∧ InjOn (β l) SaddleBlock.surface ∧
              ∀ s t y, |y| ≤ 1 → β l (bandPoint T s t y) =
                P.turnedSocket ε δ (j (q ⟨i, (l, s)⟩).2 (q ⟨i, (l, s)⟩).1) (q ⟨i, (l, s)⟩).2
                  (q ⟨i, (l, s)⟩).1 (⟨t, StageHandle.holeLevel s * (η * y)⟩, 0)) ∧
            IsPlanarMap (P.toFun i) (P.stage ε i) (κ i) η β θ := by
  obtain ⟨n, q, hq, hqi, hall, hbij⟩ := P.exists_pairedNumbering
  choose N κ hF using fun i =>
    exists_pairedFrame hε hεr hδ hδr hsock (hq i) (hqi i) (hall i) fun a s => j (!s) (q i a)
  refine ⟨n, _, hbij, fun _ => -1, fun _ => pairedCentre, fun _ => pairedLine δ, N, κ, hF,
    fun i => ?_⟩
  exact eventually_exists_pairedPlanar hε hεr hδ hδr (hq i) (hqi i) (hall i) _ (hF i)

end DiscEmbedding.PairedDiscs
