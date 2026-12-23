/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.OrientedExterior
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse

/-!
# The chain of a system carried from an exterior

An exterior preserves orientation at one inner point of every component, and the inner points of
a component are connected.  So the chain of an oriented system, carried to the manifold of the
filling, is a local cycle of its orientation at the image of every inner point.  Across the
image of the boundary such a chain is continued by a chain with the opposite boundary, and the
sign of the latter is read at one point beyond.

## Main results

* `FieldTheoryResults.CutExterior.isLocalCycleAt_place`: the carried chain at inner points.
* `FieldTheoryResults.CutExterior.sign_eq_of_boundary_avoid`: the sign of a continuing chain.
-/

open Set Function AlgebraicTopology Module CategoryTheory TensorCat DefectTQFT
open FieldTheoryResults.SurgeryHQFT FurtherProofs.HQFTComparison
open scoped Manifold ContDiff Topology

universe w w' v' v u

noncomputable section

namespace FieldTheoryResults.CutExterior

/-- The inner points of a component of a manifold with boundary are connected. -/
theorem isPreconnected_component_interior {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] (x : M) :
    IsPreconnected (connectedComponent x ∩ (𝓡∂ 3).interior M) := by
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  set S := connectedComponent x ∩ (𝓡∂ 3).interior M
  intro u v hu hv huv ⟨a, ha, hau⟩ ⟨b, hb, hbv⟩
  by_contra hne
  have hdis : ∀ z ∈ S, z ∈ u → z ∉ v := fun z hz h1 h2 => hne ⟨z, hz, h1, h2⟩
  have hcl : connectedComponent x ⊆ closure (S ∩ u) ∪ closure (S ∩ v) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.2 huv]
    exact (ModelWithCorners.dense_interior (I := 𝓡∂ 3)).open_subset_closure_inter
      isOpen_connectedComponent
  obtain ⟨y, hy, hyu, hyv⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponent _ _
    isClosed_closure isClosed_closure hcl ⟨a, ha.1, subset_closure ⟨ha, hau⟩⟩
    ⟨b, hb.1, subset_closure ⟨hb, hbv⟩⟩
  obtain ⟨B, hBo, hyB, hBC, hB⟩ :=
    Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := 3) y
      (isOpen_connectedComponent.mem_nhds hy)
  obtain ⟨a', ha'B, ha'S, ha'u⟩ := mem_closure_iff.1 hyu B hBo hyB
  obtain ⟨b', hb'B, hb'S, hb'v⟩ := mem_closure_iff.1 hyv B hBo hyB
  obtain ⟨z, hz, hzu, hzv⟩ := hB u v hu hv (fun z hz => huv ⟨hBC hz.1, hz.2⟩)
    ⟨a', ⟨ha'B, ha'S.2⟩, ha'u⟩ ⟨b', ⟨hb'B, hb'S.2⟩, hb'v⟩
  exact hdis z ⟨hBC hz.1, hz.2⟩ hzu hzv

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

/-- **The chain of an oriented system on an exterior, carried to the manifold of the filling, is
a local cycle at the image of every inner point.** -/
theorem isLocalCycleAt_place (D : ExteriorData P)
    {T : TetraSystem D.cob.W ((𝓡∂ (2 + 1)).boundary D.cob.W)}
    (hT : T.IsOriented D.cob.orientation.toOrientation) {z : D.cob.W}
    (hz : (𝓡∂ (2 + 1)).IsInteriorPoint z) :
    Manifold.IsLocalCycleAt P.bare.orientation.toOrientation
      (singularChainPush 3 D.place T.chain) (D.place z) := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1 := finrank_euclideanSpace_fin
  obtain ⟨w, hw, hwi, hd, ho⟩ := D.orientation_eq z
  have hcyc : Manifold.IsLocalCycleAt D.cob.orientation.toOrientation T.chain w := hT.2.2 w hwi
  have hpush := hcyc.push hn D.place hwi (CutOrientation.isInteriorPoint_place D hwi)
    (hd.self_of_nhds.mdifferentiableAt (by simp)) ho fun y e => D.isClosedEmbedding.injective e
  have : LocallyConnectedSpace P.bare.W :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) P.bare.W
  set B : Set P.bare.W := D.place '' (𝓡∂ (2 + 1)).boundary D.cob.W
  have hB : IsClosed B := D.isClosedEmbedding.isClosedMap _
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp))
  set Ω : Set P.bare.W :=
    connectedComponentIn ((𝓡∂ (2 + 1)).interior P.bare.W ∩ Bᶜ) (D.place w)
  have hΩo : IsOpen Ω :=
    (((𝓡∂ (2 + 1)).isOpen_interior (by simp : (∞ : ℕ∞ω) ≠ 0)).inter
      hB.isOpen_compl).connectedComponentIn
  set K : Set D.cob.W := connectedComponent z ∩ (𝓡∂ (2 + 1)).interior D.cob.W
  have hsub : D.place '' K ⊆ (𝓡∂ (2 + 1)).interior P.bare.W ∩ Bᶜ := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨CutOrientation.isInteriorPoint_place D hy.2, fun ⟨y', hy', e⟩ => ?_⟩
    rw [D.isClosedEmbedding.injective e] at hy'
    exact disjoint_left.1 ((𝓡∂ (2 + 1)).disjoint_interior_boundary (M := D.cob.W)) hy.2 hy'
  have hKΩ : D.place '' K ⊆ Ω :=
    ((isPreconnected_component_interior z).image D.place
      D.place.continuous.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ ⟨hw, hwi⟩) hsub
  have hbd : singularChainBoundary P.bare.W 3 (singularChainPush 3 D.place T.chain) ∈
      singularChainsIn P.bare.W Ωᶜ (3 - 1) := by
    rw [singularChainBoundary_singularChainPush]
    refine singularChainPush_mem_singularChainsIn _ D.place (T := Ωᶜ)
      (fun y hy (hyΩ : D.place y ∈ Ω) => ?_) hT.2.1
    exact (connectedComponentIn_subset _ _ hyΩ).2 (mem_image_of_mem _ hy)
  exact hpush.of_isPreconnected hn hΩo isPreconnected_connectedComponentIn
    (fun y hy => (connectedComponentIn_subset _ _ hy).1) hbd (hKΩ (mem_image_of_mem _ ⟨hw, hwi⟩))
    (hKΩ (mem_image_of_mem _ ⟨mem_connectedComponent, hz⟩))

/-- **The sign of a continuing chain.**  If a local cycle at one point of a connected open set is
continued by a multiple of a chain with the boundary off that set, the chain is a local cycle at
another point with the same sign, where each of the two chains avoids the point of the other. -/
theorem sign_eq_of_boundary_avoid {N : Type} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    {o : Manifold.Orientation (𝓡∂ 3) N} {Ω : Set N} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩi : ∀ y ∈ Ω, (𝓡∂ 3).IsInteriorPoint y) {A B : singularChain N 3} {ε κ : ℤ}
    (hb : singularChainBoundary N 3 (A + ε • B) ∈ singularChainsIn N Ωᶜ (3 - 1)) {x x' : N}
    (hx : x ∈ Ω) (hx' : x' ∈ Ω) (hA : Manifold.IsLocalCycleAt o A x')
    (hB : B ∈ singularChainsIn N {x'}ᶜ 3) (hAx : A ∈ singularChainsIn N {x}ᶜ 3)
    (hκB : Manifold.IsLocalCycleAt o (κ • B) x) (hκ : κ * κ = 1) : ε = κ := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1 := finrank_euclideanSpace_fin
  have h₁ : Manifold.IsLocalCycleAt o (A + ε • B) x' := by
    have h := (HomologousRel.refl {x'}ᶜ A).add (HomologousRel.of_mem (Submodule.smul_mem _ ε hB))
    rw [add_zero] at h
    exact hA.of_homologousRel h.symm
  have h₂ : Manifold.IsLocalCycleAt o (A + ε • B) x :=
    h₁.of_isPreconnected hn hΩ hΩc hΩi hb hx' hx
  have h₃ : HomologousRel {x}ᶜ (ε • B) (κ • B) := by
    have h := ((HomologousRel.of_mem hAx).add (HomologousRel.refl {x}ᶜ (ε • B)))
    rw [zero_add] at h
    exact h.symm.trans (h₂.homologousRel hn (hΩi x hx) hκB)
  by_contra hne
  refine hκB.zsmul_not_homologousRel_zero hn (hΩi x hx) (N := (ε - κ) * κ)
    (mul_ne_zero (sub_ne_zero.2 hne) fun e => by simp [e] at hκ) ?_
  have h₄ := h₃.add (HomologousRel.refl {x}ᶜ (-(κ • B)))
  rw [add_neg_cancel] at h₄
  rwa [smul_smul, mul_assoc, hκ, mul_one, sub_smul, sub_eq_add_neg]

end FieldTheoryResults.CutExterior

end
