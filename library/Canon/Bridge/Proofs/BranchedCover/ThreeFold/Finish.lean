/-
From a three-fold model to the theorems of Hilden, Montesinos and Alexander.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.BranchedCover.SmoothLink
import Canon.Lemmas.BranchedCover.ThreeFold.FinishCurves
import Canon.Lemmas.BranchedCover.ThreeFold.FinishMonodromy
import Canon.Lemmas.BranchedCover.ThreeFold.FinishSmooth
import Canon.Lemmas.BranchedCover.ThreeFold.SmoothCurves
import Canon.Knot.Complement
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold.OrientationAtlas
import Canon.Manifold.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph

/-!
# The properties of a three-fold model over a knot

Let `p : M → S³` be a three-fold model over a smooth knot, with `M` a closed connected orientable
smooth 3-manifold.  Lifting the smooth structure of the sphere gives a second smooth structure on
`M`; it is orientable, hence diffeomorphic to the given one, so `p` composed with a homeomorphism
is smooth in the sense of branching indices for the given structure.  The monodromy and the
curves over the knot then give the remaining properties.

## Main results

* `BranchedCover.IsThreeFoldModel.exists_threeSheeted_branchedCover`
* `BranchedCover.IsThreeFoldModel.exists_simple_irregular_threeSheeted`
* `BranchedCover.IsThreeFoldModel.exists_branchingIndex_two_one`
* `BranchedCover.IsThreeFoldModel.exists_branchedCover_over_link`
-/

open Set Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace BranchedCover

section

variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {p : N → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- Smooth branching indices pass to a homeomorphic oriented manifold along some
homeomorphism. -/
theorem exists_homeomorph_hasSmoothBranchingIndex (o : Canon.ManifoldOrientation (𝓡 3) M)
    (o' : Canon.ManifoldOrientation (𝓡 3) N) (h : M ≃ₜ N)
    (hp : ∀ x, p x ∈ K → ∃ k, HasSmoothBranchingIndex ℝ (𝓡 3) (𝓡 3) p K x k) :
    ∃ g : M ≃ₜ N, ∀ x, p (g x) ∈ K →
      ∃ k, HasSmoothBranchingIndex ℝ (𝓡 3) (𝓡 3) (p ∘ g) K x k := by
  obtain ⟨Φ⟩ := Canon.nonempty_diffeomorph_of_homeomorph o o' h
  exact ⟨Φ.toHomeomorph, fun x hx => (hp (Φ x) hx).imp fun k hk => hk.comp_diffeomorph Φ⟩

end

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [cs₀ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [hm₀ : IsManifold (𝓡 3) ∞ M]
  {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **A three-fold model may be taken smooth:** composed with a homeomorphism of `M` it has smooth
branching indices in the given structure. -/
theorem IsThreeFoldModel.exists_smooth_model (hM : Manifold.IsOrientableB (𝓡 3) M)
    (h : IsThreeFoldModel p K.carrier) :
    ∃ q : M → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsThreeFoldModel q K.carrier ∧
      ∀ x, q x ∈ K.carrier → ∃ k, HasSmoothBranchingIndex ℝ (𝓡 3) (𝓡 3) q K.carrier x k := by
  obtain ⟨o⟩ := hM
  let o₀ : Canon.ManifoldOrientation (𝓡 3) M := o.toOther
  obtain ⟨T⟩ := Knot.Tube.nonempty_sphere K
  obtain ⟨cs, hm, hidx⟩ := h.exists_smoothing T
  have hM' := @Manifold.isOrientable_of_isOrientable M _ _ (EuclideanSpace ℝ (Fin 3)) _ _ _
    (EuclideanSpace ℝ (Fin 3)) _ (𝓡 3) cs₀ inferInstance (EuclideanSpace ℝ (Fin 3)) _ _ _
    (EuclideanSpace ℝ (Fin 3)) _ (𝓡 3) cs inferInstance (by simp) rfl ⟨o⟩
  obtain ⟨o'⟩ := hM'
  obtain ⟨g, hg⟩ := @exists_homeomorph_hasSmoothBranchingIndex M M _ _ _ _ cs₀ hm₀ _ _ _ _ cs hm
    p K.carrier o₀ o'.toOther (Homeomorph.refl M) hidx
  exact ⟨p ∘ g, h.comp_homeomorph g, hg⟩

omit hm₀ [T2Space M] [CompactSpace M] in
/-- The preimage of the complement of the knot is path connected. -/
theorem IsThreeFoldModel.isPathConnected_preimage_compl (h : IsThreeFoldModel p K.carrier) :
    IsPathConnected (p ⁻¹' K.carrierᶜ) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hK : IsClosed K.carrier := K.isClosed_carrier
  exact (hK.isOpen_compl.preimage h.continuous).isConnected_iff_isPathConnected.1
    (h.isConnected_preimage_compl hK)

/-- **Three-sheeted branched covering with smooth indices.** -/
theorem IsThreeFoldModel.exists_threeSheeted_branchedCover
    (hM : Manifold.IsOrientableB (𝓡 3) M) (h : IsThreeFoldModel p K.carrier) :
    ∃ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Continuous p ∧ Function.Surjective p ∧
      IsCoveringMapOn p K.carrierᶜ ∧ (∀ y ∉ K.carrier, Nat.card (p ⁻¹' {y}) = 3) ∧
      (∀ x, p x ∈ K.carrier → ∃ k, HasSmoothBranchingIndex ℝ (𝓡 3) (𝓡 3) p K.carrier x k) ∧
      IsBranchedCoveringOverLink K.carrier p ∧ IsConnected (p ⁻¹' K.carrierᶜ) := by
  obtain ⟨q, hq, hidx⟩ := h.exists_smooth_model hM
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  exact ⟨K, q, hq.continuous, hq.surjective, hq.isCoveringMapOn, hq.card_fiber, hidx,
    hq.isBranchedCoveringOverLink K.isClassicalLink_carrier,
    hq.isPathConnected_preimage_compl.isConnected⟩

/-- **Simple irregular three-fold covering.** -/
theorem IsThreeFoldModel.exists_simple_irregular_threeSheeted
    (hM : Manifold.IsOrientableB (𝓡 3) M) (h : IsThreeFoldModel p K.carrier) :
    ∃ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (h : IsSimpleBranchedCovering K p),
      IsConnected (p ⁻¹' K.carrierᶜ) ∧
      (∃ n : ℕ, Nonempty (Fin n × Circle ≃ₜ p ⁻¹' K.carrier)) ∧
      (∀ b : ↥K.carrierᶜ, Nat.card (K.carrierᶜ.restrictPreimage p ⁻¹' {b}) = 3 ∧
        Function.Surjective (h.isCoveringMapOn.isCoveringMap_restrictPreimage.monodromyPerm b) ∧
        ∀ e : K.carrierᶜ.restrictPreimage p ⁻¹' {b},
          ¬ ((MulAction.stabilizer (Equiv.Perm (K.carrierᶜ.restrictPreimage p ⁻¹' {b})) e).comap
              (h.isCoveringMapOn.isCoveringMap_restrictPreimage.monodromyPerm b)).Normal) ∧
      ¬ IsNormalCovering (K.carrierᶜ.restrictPreimage p) ∧
      deckTransformations (K.carrierᶜ.restrictPreimage p) = ⊥ := by
  obtain ⟨q, hq, hidx⟩ := h.exists_smooth_model hM
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have hb := hq.isBranchedCoveringOverLink K.isClassicalLink_carrier
  have hs : IsSimpleBranchedCovering K q :=
    { toIsBranchedCoveringOverLink := hb
      isSwap := fun x g hg => hq.isSwap_monodromy _ hg }
  obtain ⟨m, L', hL'⟩ := (isSmoothCurves_preimage hq.continuous
    K.isClosed_carrier hidx).exists_link
  obtain ⟨hsurj, hN, hD⟩ := hq.monodromy_surjective_and_not_normal
    ⟨_, mem_iUnion.2 ⟨0, mem_range_self 0⟩⟩ hq.isPathConnected_preimage_compl
    hs.isCoveringMapOn.isCoveringMap_restrictPreimage
  refine ⟨K, q, hs, hq.isPathConnected_preimage_compl.isConnected,
    ⟨m, ?_⟩, fun b => ⟨hq.card_fiber_restrictPreimage b, hsurj b⟩, hN, hD⟩
  obtain ⟨e⟩ := L'.nonempty_homeomorph_carrier
  exact ⟨e.trans (Homeomorph.setCongr hL')⟩

omit hm₀ [ConnectedSpace M] in
/-- **Indices two and one over each point.** -/
theorem IsThreeFoldModel.exists_branchingIndex_two_one (h : IsThreeFoldModel p K.carrier) :
    ∃ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Continuous p ∧ Function.Surjective p ∧
      IsCoveringMapOn p K.carrierᶜ ∧ (∀ y ∉ K.carrier, Nat.card (p ⁻¹' {y}) = 3) ∧
      IsBranchedCoveringOverLink K.carrier p ∧
      (∀ y ∈ K.carrier, ∃ x₁ x₂ : M, x₁ ≠ x₂ ∧ p ⁻¹' {y} = {x₁, x₂} ∧
        HasBranchingIndex ℝ p K.carrier x₁ 2 ∧ HasBranchingIndex ℝ p K.carrier x₂ 1) ∧
      ∀ x m m', HasBranchingIndex ℝ p K.carrier x m →
        HasBranchingIndex ℝ p K.carrier x m' → m = m' := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  refine ⟨K, p, h.continuous, h.surjective, h.isCoveringMapOn, h.card_fiber,
    h.isBranchedCoveringOverLink K.isClassicalLink_carrier, h.exists_pair,
    fun _ _ _ h₁ h₂ => h₁.unique h₂⟩

/-- **Branched covering over a link, a link above it.** -/
theorem IsThreeFoldModel.exists_branchedCover_over_link
    (hM : Manifold.IsOrientableB (𝓡 3) M) (h : IsThreeFoldModel p K.carrier) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      Continuous p ∧ Function.Surjective p ∧
      (∃ (m : ℕ) (L' : Knot.Link (𝓡 3) M m), L'.carrier = p ⁻¹' L.carrier) ∧
      IsCoveringMapOn p L.carrierᶜ ∧ (∀ y ∉ L.carrier, Finite (p ⁻¹' {y})) ∧
      ∀ x, p x ∈ L.carrier → ∃ k, HasBranchingIndex ℝ p L.carrier x k := by
  obtain ⟨q, hq, hidx⟩ := h.exists_smooth_model hM
  exact ⟨1, K, q, hq.continuous, hq.surjective,
    (isSmoothCurves_preimage hq.continuous K.isClosed_carrier hidx).exists_link,
    hq.isCoveringMapOn, fun y _ => (hq.finite_fiber y).to_subtype,
    fun x hx => (hidx x hx).imp fun _ hk => hk.hasBranchingIndex⟩

end BranchedCover
