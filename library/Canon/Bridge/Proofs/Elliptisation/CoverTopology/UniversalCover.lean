/-
The universal cover of a closed manifold with finite fundamental group.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Manifold.Orientation
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.PullbackManifold
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The universal cover of a closed manifold with finite fundamental group

A closed connected smooth manifold with finite fundamental group has a universal cover which is a
closed smooth manifold, covering by a local diffeomorphism.  The cover is taken as a subset of a
Euclidean space, so it lives in `Type`, and it carries the orientations of the base.

## Main results

* `Elliptisation.compactSpace_of_isCoveringMap`: finite coverings of compact spaces are compact.
* `Elliptisation.exists_universalCover`: the cover.
-/

noncomputable section

open Set Topology Module
open scoped Manifold ContDiff

universe u

namespace Elliptisation

/-- A covering space with finite fibres of a compact Hausdorff space with a locally compact
topology is compact. -/
theorem compactSpace_of_isCoveringMap {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space X] [CompactSpace X] {p : E → X} (hp : IsCoveringMap p)
    (hfin : ∀ x, Finite (p ⁻¹' {x})) : CompactSpace E := by
  have hloc : ∀ x, ∃ K ∈ 𝓝 x, IsCompact (p ⁻¹' K) := fun x => by
    obtain ⟨_, U, hxU, hUo, hUp, h, hh⟩ := (hp x)
    obtain ⟨K, hK, hKU, hKc⟩ := local_compact_nhds (hUo.mem_nhds hxU)
    refine ⟨K, hK, ?_⟩
    have := hfin x
    have hC : IsCompact ((Subtype.val ⁻¹' K : Set U) ×ˢ (univ : Set (p ⁻¹' {x}))) :=
      (Subtype.isCompact_iff.2 (by simpa [inter_eq_right.2 hKU] using hKc)).prod isCompact_univ
    have hC' := hC.image (continuous_subtype_val.comp h.symm.continuous)
    convert hC' using 1
    ext e
    constructor
    · intro he
      exact ⟨h ⟨e, hKU he⟩, ⟨by rw [mem_preimage, hh]; exact he, mem_univ _⟩, by simp⟩
    · rintro ⟨⟨y, i⟩, ⟨hy, -⟩, rfl⟩
      have := hh (h.symm (y, i))
      rw [h.apply_symm_apply] at this
      show p (h.symm (y, i)) ∈ K
      rw [← this]
      exact hy
  choose K hK hKc using hloc
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K fun x _ => hK x
  refine ⟨(t.finite_toSet.isCompact_biUnion fun x _ => hKc x).of_isClosed_subset isClosed_univ
    fun e _ => ?_⟩
  obtain ⟨x, hx, hxe⟩ := mem_iUnion₂.1 (ht (mem_univ (p e)))
  exact mem_iUnion₂.2 ⟨x, hx, hxe⟩

/-- **The universal cover.**  A closed connected orientable smooth manifold with finite
fundamental group is covered by a closed simply connected orientable smooth manifold in `Type`. -/
theorem exists_universalCover {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (hM : Manifold.IsOrientableB (𝓡 n) M) {x : M}
    (hx : Finite (FundamentalGroup M x)) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) E)
      (_ : IsManifold (𝓡 n) ∞ E) (_ : T2Space E) (_ : CompactSpace E)
      (_ : SimplyConnectedSpace E) (p : E → M),
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ p ∧ IsCoveringMap p ∧ Function.Surjective p ∧
        Manifold.IsOrientableB (𝓡 n) E := by
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin n)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨E, _, p, hp, hsurj, _⟩ :=
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 n)
      M).exists_isCoveringMap_simplyConnectedSpace
  have hfin : ∀ y, Finite (p ⁻¹' {y}) := fun y => by
    obtain ⟨e, he⟩ := hsurj y
    have : Finite (FundamentalGroup M y) :=
      Finite.of_equiv _ (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x y).toEquiv
    exact Finite.of_surjective _ (hp.monodromy_bijective_of_simplyConnected ⟨e, he⟩).2
  have : CompactSpace E := compactSpace_of_isCoveringMap hp hfin
  have : T2Space E := hp.t2Space
  let _ := hp.isLocalHomeomorph.pullbackChartedSpace_o (H := EuclideanSpace ℝ (Fin n))
  have : IsManifold (𝓡 n) ∞ E := hp.isLocalHomeomorph.isManifold_pullback
  obtain ⟨N, e, -, he, -⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := E)
  let h : E ≃ₜ range e := he.toIsEmbedding.toHomeomorph
  let q : range e → M := p ∘ h.symm
  have hq : IsCoveringMap q := hp.comp_homeomorph h.symm
  let _ := hq.isLocalHomeomorph.pullbackChartedSpace_o (H := EuclideanSpace ℝ (Fin n))
  have : IsManifold (𝓡 n) ∞ (range e) := hq.isLocalHomeomorph.isManifold_pullback
  have hd : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ q := hq.isLocalHomeomorph.isLocalDiffeomorph_pullback
  have : CompactSpace (range e) := h.compactSpace
  have : SimplyConnectedSpace (range e) := h.symm.toHomotopyEquiv.simplyConnectedSpace
  refine ⟨range e, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, q, hd, hq, hsurj.comp h.symm.surjective, ?_⟩
  obtain ⟨o⟩ := hM
  have : IsManifold (𝓡 n) 1 (range e) := .of_le (n := ∞) (by decide)
  have : IsManifold (𝓡 n) 1 M := .of_le (n := ∞) (by decide)
  refine ⟨Manifold.Orientation.ofOther (o.toOther.comap q (hd.contMDiff.of_le (by decide)) fun y => ?_)⟩
  exact (hd.mfderivToContinuousLinearEquiv (by simp) y).bijective

end Elliptisation
