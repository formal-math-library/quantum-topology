/-
Storeys with null caps on positive circles over a quotient covering.
-/
import Canon.Lemmas.DiscEmbedding.Good.NullBody.Sectioned
import Canon.Lemmas.DiscEmbedding.Proofs.Good.CollarOrientation
import Canon.Lemmas.DiscEmbedding.Proofs.Good.NullBody.Storeys

/-!
# Rebuilding a storey with null caps

A negligible storey of height four on positive framed circles, in a manifold with a quotient
covering by a simply connected space and commutative group, becomes a negligible storey of any
greater height with caps whose double point loops die in the manifold: the three lowest levels
lie in an open set with a section of the covering, and their first stages are positive.

## Main results

* `DiscEmbedding.IsStorey.exists_nullCaps_of_quotientCovering`: the storey.
-/

open Set Function Module
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold J ∞ M]
  [IsManifold J 1 M] [SecondCountableTopology M] [LocallyPathConnectedSpace M]
  {G : Type*} [CommGroup G] {E : Type*} [TopologicalSpace E] [ChartedSpace HM E]
  [IsManifold J ∞ E] [T2Space E] [LocallyPathConnectedSpace E] [SimplyConnectedSpace E]
  [MulAction G E] {p : E → M}

/-- **Storeys with null caps from storeys of height four on positive circles.** -/
theorem IsStorey.exists_nullCaps_of_quotientCovering (hp : IsQuotientCoveringMap p G)
    (hloc : IsLocalDiffeomorph J J ∞ p) (hdim : finrank ℝ EM = 4) {X : Set M} (hX : IsClosed X)
    (hc : IsPathConnected (J.interior M \ X)) {κ : Type} [Finite κ] {C : κ → ℂ × ℂ → M}
    (hC : ∀ k, IsTube J circlePeriods (C k)) {o : Manifold.Orientation J M}
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
    (hpos : ∀ k, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℂ) ν).PreservesAt o
      (C k ∘ collarSwap) 0)
    {P : Set (Σ ι : Type, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C 4 P S)
    (hS : IsNegligible (J.interior M \ X) S) (m : ℕ) :
    ∃ P' S', IsStorey J X C (m + 3) P' S' ∧ IsNegligible (J.interior M \ X) S' ∧
      ∀ d ∈ P', d.2.HasNullDoubleLoops univ := by
  obtain ⟨L, U, s, hU, hUi, hbU, hUc, hs, hps, hnull⟩ :=
    h.exists_sectioned_levels hp hloc (by omega) hX hc
  have hν : L.first.PreservesOrientation ν o :=
    L.first.toPlumbedDiscs.preservesOrientation_of_hasCollar hdim C hC hpos fun k =>
      ⟨0, by
        rw [turnCircle_zero]
        exact L.hasCollar_first k⟩
  exact L.exists_isStorey_nullLoops hdim hU hUc hUi hbU hnull hν hp.isCoveringMap.continuous h hX
    hc hS hs hps m

end DiscEmbedding

end
