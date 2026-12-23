/-
A smooth Heegaard splitting as a free splitting given by a regular function.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Bridge.Proofs.Waldhausen.Diagonal
import Canon.Lemmas.Manifold3.Heegaard
import Canon.Lemmas.Surface.DiscType
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.SplittingGroup
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.CircleMaps
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Group
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Outside
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Node
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree

/-!
# A smooth Heegaard splitting as a free splitting

A smooth Heegaard splitting is the pair of sides of a middle surface, and the lower side of a
middle surface is cut out by a regular function.  The sides are handlebodies, so they are
connected with free fundamental groups.

## Main results

* `WaldhausenSphere.exists_isFreeSplitting`: the free splitting of a smooth one.
* `WaldhausenSphere.exists_isFreeSplitting_sphere`: the case of the three-sphere.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

/-- A smooth Heegaard splitting of a closed connected oriented three-manifold is the pair of sides
of a free splitting of its genus. -/
theorem exists_isFreeSplitting {M : Canon.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
    {g : ℕ} {H₁ H₂ : Set M.carrier} (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂) :
    ∃ k : M.carrier → ℝ, IsFreeSplitting k ∧ HasGenus k g ∧ {x | 0 ≤ k x} = H₁ ∧
      {x | k x ≤ 0} = H₂ := by
  obtain ⟨N, -, h₁, h₂⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting h
  obtain ⟨f, -, ⟨X, u, hsplit, hlow⟩, -⟩ := N.middle.exists_isMorseFunction_isSplittingSet
  have hcu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := hsplit.cut.contMDiff
  have hreg : ∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0 := fun x hx h0 =>
    (hsplit.cut.pos x hx).ne' (congrArg (fun L => L (X x)) h0)
  have hside : Canon.Chartwise.IsCompactSide u :=
    ⟨hcu, hreg, (isClosed_le continuous_const hcu.continuous).isCompact⟩
  have hH₁ : {x | 0 ≤ -u x} = H₁ := by
    rw [← h₁, ← hlow]
    ext x
    simp only [mem_ofPred_eq, Left.nonneg_neg_iff]
    refine ⟨fun hx => ?_, fun hx => closure_lt_subset_le hcu.continuous continuous_const hx⟩
    rcases hx.lt_or_eq with hx | hx
    · exact subset_closure hx
    · exact hside.zero_mem_closure_neg hx
  have hH₂ : {x | -u x ≤ 0} = H₂ := by
    rw [← h₂, ← hlow]
    ext x
    simp
  have hinter : {x | -u x = 0} = H₁ ∩ H₂ := by
    rw [← hH₁, ← hH₂]
    ext x
    simp [le_antisymm_iff, and_comm]
  have htop := Bridge.isHeegaardSplitting_of_smooth h
  have ho := Bridge.isHeegaardSplitting_iff_other.1 htop
  refine ⟨fun x => -u x, ⟨hcu.neg, fun x hx h0 => ?_, hinter ▸ ho.isConnected_inter,
    ?_, ?_, ?_, ?_⟩,
    ?_, hH₁, hH₂⟩
  · refine hreg x (neg_eq_zero.1 hx) ?_
    have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (-u) x = 0 := h0
    rw [mfderiv_neg] at h1
    exact neg_eq_zero.1 h1
  · rw [hH₁]
    exact isPathConnected_iff_pathConnectedSpace.2 ho.isHandlebody_left.pathConnectedSpace
  · rw [hH₂]
    exact isPathConnected_iff_pathConnectedSpace.2 ho.isHandlebody_right.pathConnectedSpace
  · intro x
    have hb : Canon.IsHandlebody g {x // 0 ≤ -u x} :=
      ho.isHandlebody_left.map fun e => (Homeomorph.setCongr hH₁).trans e
    obtain ⟨e⟩ := hb.nonempty_mulEquiv_freeGroup x
    exact IsFreeGroup.ofMulEquiv e
  · intro x
    have hb : Canon.IsHandlebody g {x // -u x ≤ 0} :=
      ho.isHandlebody_right.map fun e => (Homeomorph.setCongr hH₂).trans e
    obtain ⟨e⟩ := hb.nonempty_mulEquiv_freeGroup x
    exact IsFreeGroup.ofMulEquiv e
  · exact Surface.IsOfType.of_homeomorph htop.isOfType_inter (Homeomorph.setCongr hinter.symm)

/-- A smooth Heegaard splitting of the three-sphere is the pair of sides of a free splitting of
its genus. -/
theorem exists_isFreeSplitting_sphere {g : ℕ}
    {H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : Manifold3.IsSmoothHeegaardSplitting g H₁ H₂) :
    ∃ k : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ, IsFreeSplitting k ∧ HasGenus k g ∧
      {x | 0 ≤ k x} = H₁ ∧ {x | k x ≤ 0} = H₂ :=
  have : ConnectedSpace Canon.orientedSphereThree.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num) 0 zero_le_one)
  exists_isFreeSplitting (M := Canon.orientedSphereThree) h

end WaldhausenSphere
