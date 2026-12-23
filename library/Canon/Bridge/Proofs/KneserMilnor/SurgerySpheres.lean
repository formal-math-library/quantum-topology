/-
A sphere system stays one when it is cut along a meridian disc of either side.
-/
import Canon.Bridge.Proofs.KneserMilnor.Basic
import Canon.Bridge.Proofs.Waldhausen.SurgeryWeight
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.HandleCutSurface
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscStep

/-!
# Cutting a system of spheres along a disc

Cutting and capping never raises the weight of a closed surface, and the surfaces of weight zero
are the unions of spheres.  So the zeros of a system of spheres cut along a meridian disc are
spheres again.

## Main results

* `KneserMilnor.IsSphereSystem.neg`: the other side of a system is a system.
* `KneserMilnor.IsSphereSystem.handleCut`, `KneserMilnor.IsSphereSystem.handleCut_neg`.
-/

open Set Metric Filter Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace KneserMilnor

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The other side of a system of spheres is a system of spheres. -/
theorem IsSphereSystem.neg {h : N → ℝ} (hh : IsSphereSystem h) :
    IsSphereSystem fun x => -h x := by
  have hz : {x | -h x = 0} = {x | h x = 0} := by simp
  refine ⟨hh.contMDiff.neg, fun x hx h0 => hh.regular x (neg_eq_zero.1 hx) ?_,
    hz ▸ hh.isCompact_zeros, fun x hx => ?_⟩
  · have : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (-h) x = -mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x := mfderiv_neg
    exact neg_eq_zero.1 (this.symm.trans h0)
  · rw [hz]
    exact hh.nonempty_homeomorph_sphere x (neg_eq_zero.1 hx)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
private theorem nonempty_homeomorph_component {h : N → ℝ} (y : {x // h x = 0}) :
    Nonempty (connectedComponent y ≃ₜ connectedComponentIn {x | h x = 0} y) :=
  ⟨(IsEmbedding.subtypeVal.homeomorphImage (connectedComponent y)).trans
    (Homeomorph.setCongr (connectedComponentIn_eq_image (F := {x | h x = 0}) y.2).symm)⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The weight of the zeros of a system of spheres is zero. -/
theorem IsSphereSystem.surfaceWeight_eq_zero {h : N → ℝ} (hh : IsSphereSystem h) :
    surfaceWeight {x // h x = 0} = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun c => ?_
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨φ⟩ := hh.nonempty_homeomorph_sphere y y.2
  obtain ⟨ψ⟩ := nonempty_homeomorph_component y
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    simplyConnectedSpace_sphere (by simp)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  obtain ⟨x⟩ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := PathConnectedSpace.nonempty
  have h1 : homTwoCard (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 1 := by
    rw [homTwoCard_eq x]
    exact Nat.card_unique
  have hb : manifoldBoundary 2 (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = ∅ :=
    manifoldBoundary_eq_empty_iff.2 (isClosedTopologicalManifold_sphere (n := 2)).interior_eq_univ
  rw [connectedComponents_preimage_singleton, surfaceComplexity_congr (ψ.trans φ),
    surfaceComplexity, h1, hb]
  have : IsEmpty (ConnectedComponents (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :=
    ⟨fun c => c.exists_rep.elim fun z _ => z.2⟩
  rw [Nat.card_of_isEmpty, Nat.log_one_right]
  rfl

/-- A system of spheres cut along a meridian disc is a system of spheres. -/
theorem IsSphereSystem.handleCut {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N} {τ : ℝ}
    (hh : IsSphereSystem h) (he : IsMeridianChart h e) (hc : IsHandleCut h e τ h₁) :
    IsSphereSystem h₁ := by
  have hz₁ := hc.isCompact_zeros hh.isCompact_zeros
  have hX := isTopologicalManifoldWithBoundary_zeros hh.contMDiff hh.regular hh.isCompact_zeros
  have hY := isTopologicalManifoldWithBoundary_zeros hc.contMDiff hc.regular hz₁
  have hXb := manifoldBoundary_zeros_eq_empty hh.contMDiff hh.regular
  have hYb := manifoldBoundary_zeros_eq_empty hc.contMDiff hc.regular
  have : CompactSpace {x // h x = 0} := isCompact_iff_compactSpace.1 hh.isCompact_zeros
  have : CompactSpace {x // h₁ x = 0} := isCompact_iff_compactSpace.1 hz₁
  have : CompactSpace ↑{x | h₁ x = 0} := isCompact_iff_compactSpace.1 hz₁
  obtain ⟨c, hco, j, p, q, hjo, hne, hr, hp, hq, -, -⟩ := hc.exists_cutCap he
  have hint : ∀ y : {x // h₁ x = 0}, y ∈ manifoldInterior 2 {x // h₁ x = 0} := fun y =>
    (compl_empty_iff.1 hYb).symm ▸ mem_univ y
  have hcc : IsCutAndCap hco j p q := ⟨hjo, hne, hint p, hint q, hr, hp, hq⟩
  have hle := WaldhausenSphere.IsCutAndCap.surfaceWeight_le hcc hX hY hXb hYb
    fun y hy h1 => nonempty_connectedComponent_homeomorph_sphere hY y hy h1
  rw [hh.surfaceWeight_eq_zero, Nat.le_zero] at hle
  have := hY.locallyPathConnectedSpace
  have := hY.finite_connectedComponents
  have : LocallyPathConnectedSpace {x // h₁ x = 0} := hY.locallyPathConnectedSpace
  have : Finite (ConnectedComponents {x // h₁ x = 0}) := hY.finite_connectedComponents
  have := Fintype.ofFinite (ConnectedComponents {x // h₁ x = 0})
  rw [surfaceWeight, finsum_eq_sum_of_fintype, Finset.sum_eq_zero_iff] at hle
  refine ⟨hc.contMDiff, hc.regular, hz₁, fun x hx => ?_⟩
  set y : {x // h₁ x = 0} := ⟨x, hx⟩
  obtain ⟨ψ⟩ := nonempty_homeomorph_component y
  have hb : manifoldBoundary 2 (connectedComponent y) = ∅ := eq_empty_of_forall_notMem fun z hz =>
    hYb.subset ((mem_manifoldBoundary_subtype_iff isOpen_connectedComponent z).1 hz)
  have h0 := hle (y : ConnectedComponents {x // h₁ x = 0}) (Finset.mem_univ _)
  rw [connectedComponents_preimage_singleton, pow_eq_zero_iff two_ne_zero, surfaceComplexity,
    Nat.add_eq_zero_iff, Nat.log_eq_zero_iff] at h0
  have := isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := y)).isCompact
  have := isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := y))
  have hYc := hY.of_isOpenEmbedding (isOpen_connectedComponent (x := y)).isOpenEmbedding_subtypeVal
  have := hYc.locallyPathConnectedSpace
  have : PathConnectedSpace (connectedComponent y) := .of_locallyPathConnectedSpace
  have h1 : homTwoCard (connectedComponent y) = 1 := le_antisymm
    (Nat.le_of_lt_succ (h0.1.resolve_right (by norm_num))) (one_le_homTwoCard hYc)
  obtain ⟨φ⟩ := nonempty_connectedComponent_homeomorph_sphere hY y hb h1
  exact ⟨ψ.symm.trans φ⟩

/-- A system of spheres cut along a meridian disc of the negative side is a system of spheres. -/
theorem IsSphereSystem.handleCut_neg {h h₁ : N → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) N}
    {τ : ℝ} (hh : IsSphereSystem h) (he : IsMeridianChart (fun x => -h x) e)
    (hc : IsHandleCut (fun x => -h x) e τ h₁) : IsSphereSystem fun x => -h₁ x :=
  (hh.neg.handleCut he hc).neg

end KneserMilnor
