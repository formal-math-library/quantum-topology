/-
Sockets of first stages over a covering.
-/
import Canon.Lemmas.DiscEmbedding.Tower.FirstStageSheets

/-!
# Sockets of thin first stages over a covering

When the couples of paired discs with dual spheres lie on one sheet of a covering each, thin first
stages leave simply connected preimage and their sockets lift to periodic maps: children may be
hung on them.

## Main results

* `DiscEmbedding.PairedDiscs.eventually_exists_sockets_lift`: the sockets of thin first stages.
-/

open Set Metric Function Filter Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {E : Type*} [TopologicalSpace E] {p : E → M}

namespace PairedDiscs

variable {G : Type*} [Group G] [MulAction G E] {ι : Type*} (P : PairedDiscs J M ι)
  {L : ι → ℂ × ℂ → E}

/-- **The ground for children over a covering.** Thin first stages with dual spheres and couples
on one sheet leave the preimage simply connected, and their thin sockets are framed circles which
lift to periodic maps. -/
theorem eventually_exists_sockets_lift [T2Space M] [IsManifold J ∞ M] [Finite ι]
    [LocallyPathConnectedSpace M] [LocallyPathConnectedSpace E] (hp : IsQuotientCoveringMap p G)
    {X : Set M} (hXc : IsClosed X) (hX : P.AttachedTo X)
    {g : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    {c : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {x : ι → ℂ}
    (hg : ∀ i, P.IsDualSphere X i (g i) (c i) (x i))
    (hs : IsSimplyConnected (p ⁻¹' (J.interior M \ X)))
    (hL : ∀ i, ContinuousOn (L i) (ball 0 2 ×ˢ ball 0 P.radius))
    (hLp : ∀ i, ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) P.radius, p (L i q) = P.toFun i q)
    (hsheet : ∀ k ∈ P.couples, ∃ a : G, ∀ b, L k.1.1 (k.1.2 + endShift P.halfLength b, 0) =
      a • L k.2.1 (k.2.2 + endShift P.halfLength b, 0)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 32 * ε ≤ P.radius ∧
      IsSimplyConnected (p ⁻¹' (J.interior M \ (X ∪ ⋃ i, P.stage ε i))) ∧
      ∃ δ, 0 < δ ∧ δ ≤ P.radius ∧ ∀ k s,
        (IsTube J circlePeriods (P.socket ε δ s k) ∧
          ∀ q, P.socket ε δ s k q ∈ ⋃ j, P.stage ε j ↔ q.2 = 0) ∧
        ∃ S : ℂ × ℂ → E, Continuous S ∧ (∀ z w, S (z + 1, w) = S (z, w)) ∧
          ∀ q, p (S q) = P.socket ε δ s k q := by
  filter_upwards [P.eventually_isSimplyConnected_preimage_stages hp.isCoveringMap hXc hX hg hs,
    self_mem_nhdsWithin, nhdsWithin_le_nhds
      (eventually_lt_nhds (div_pos P.radius_pos (by norm_num : (0 : ℝ) < 32)))]
    with ε hsε (hε : 0 < ε) hεr
  have hεr' : 32 * ε ≤ P.radius := by linarith [(lt_div_iff₀ (by norm_num : (0 : ℝ) < 32)).1 hεr]
  obtain ⟨δ, hδ, hδr, hsock⟩ := P.exists_sockets hε hεr'
  exact ⟨hεr', hsε, δ, hδ, hδr, fun k s =>
    ⟨hsock k s, P.exists_socket_lift hp hε hεr' hL hLp hsheet k s (hsock k s).1⟩⟩

end PairedDiscs

end DiscEmbedding
