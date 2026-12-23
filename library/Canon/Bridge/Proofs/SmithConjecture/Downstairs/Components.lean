/-
No reduced closed surface in a geometrically atoroidal piece in which such surfaces are tori.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.TreeIso
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood
import Canon.Other.Proofs.Lemmas.Topology.LoopsOfComponents

/-!
# Components of a closed surface in a geometrically atoroidal piece

A component of an injective closed two-sided surface is one again.  A component with trivial group
is a sphere, which bounds a ball as the piece is irreducible; if every other one is a torus, it is
an inner torus, parallel to the boundary.  So where all such surfaces with non-trivial group are
tori there is no non-empty reduced surface.

## Main results

* `SmithConjecture.isPi1Injective_of_isClosed`: the components stay injective.
* `SmithConjecture.false_of_reduced_surface`: the contradiction.
-/

open Set Metric Topology NormalSurfaces.TorusUniqueness
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace SmithConjecture

open Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [T2Space M] [IsManifold (𝓡∂ 3) ∞ M] [ChartedSpace (EuclideanHalfSpace 3) M] in
/-- A part open and closed in a surface injective on fundamental groups is injective. -/
theorem isPi1Injective_of_isClosed {S C : Set M} (hinj : Canon.IsPi1Injective S) (hCS : C ⊆ S)
    (hC : IsClosed C) (hSC : IsClosed (S \ C)) : Canon.IsPi1Injective C := by
  intro a p q h
  refine fundamentalGroup_map_injective_of_relClopen hCS ?_ (fun y hy ↦ ?_) a
    (hinj ⟨a, hCS a.2⟩ ?_)
  · rw [hC.closure_eq]
    exact inter_subset_left
  · filter_upwards [hSC.isOpen_compl.mem_nhds (show y ∈ (S \ C)ᶜ from fun hy' ↦ hy'.2 hy)]
      with v hv hvS using by_contra fun hvC ↦ hv ⟨hvS, hvC⟩
  induction p using Path.Homotopic.Quotient.ind
  induction q using Path.Homotopic.Quotient.ind
  exact h

/-- **No reduced surface**: in a geometrically atoroidal piece in which every connected closed
two-sided injective surface with non-trivial group is a torus, there is no non-empty reduced
closed surface. -/
theorem false_of_reduced_surface [CompactSpace M] (hM : IsToralPiece M) (hg : IsGeomAtoroidal M)
    {S : Set M} (hS : IsSmoothTwoSidedSurface S) (hne : S.Nonempty)
    (hb : S ∩ Canon.manifoldBoundary 3 M = ∅) (hinj : Canon.IsPi1Injective S)
    (hred : ∀ x ∈ S,
      (Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
        ¬ Canon.BoundsBall (connectedComponentIn S x)) ∧
      ¬ Canon.IsBoundaryParallel (connectedComponentIn S x))
    (htorus : ∀ C : Set M, IsSmoothTwoSidedSurface C → IsConnected C →
      C ∩ Canon.manifoldBoundary 3 M = ∅ → Canon.IsPi1Injective C →
      (∃ y : C, Nontrivial (FundamentalGroup C y)) → Nonempty (C ≃ₜ Circle × Circle)) : False := by
  obtain ⟨x, hx⟩ := hne
  set C := connectedComponentIn S x
  have hC : IsSmoothTwoSidedSurface C := hS.component x
  have hCc : IsConnected C := isConnected_connectedComponentIn_iff.2 hx
  have hCb : C ∩ Canon.manifoldBoundary 3 M = ∅ :=
    subset_empty_iff.1 (hb ▸ inter_subset_inter_left _ (connectedComponentIn_subset S x))
  have hCi : Canon.IsPi1Injective C := isPi1Injective_of_isClosed hinj
    (connectedComponentIn_subset S x) (hS.isClosed_component x).1 (hS.isClosed_component x).2
  have hCb2 : Canon.manifoldBoundary 2 C = ∅ := image_eq_empty.1 (hC.boundary_eq.trans hCb)
  obtain ⟨c, hc, hc0⟩ := hC.isTwoSided
  by_cases hπ : ∃ y : C, Nontrivial (FundamentalGroup C y)
  · -- an inner torus, parallel to the boundary
    obtain ⟨e⟩ := htorus C hC hCc hCb hCi hπ
    obtain ⟨hcl, U, f, hU, hf, hCU, hreg⟩ := id hC
    obtain ⟨-, -, c', -, hc', -, -, -, -, hmid, hcb⟩ :=
      IsSmoothTwoSidedSurface.exists_productNeighbourhood hcl hU hf hCU hreg
    let o : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
    let h01 : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (Homeomorph.addRight (o.symm ⟨0, by simp⟩)).trans o
    have h0 : h01 0 = ⟨0, by simp⟩ := by simp [h01]
    have hF : IsInnerTorus C := by
      refine ⟨⟨fun q ↦ c' (e.symm q.1, h01 q.2),
        hc'.comp (e.symm.prodCongr h01).isOpenEmbedding, ?_, ?_⟩, hCi⟩
      · rintro _ ⟨q, rfl⟩
        by_contra h
        have hmem : c' (e.symm q.1, h01 q.2) ∈ Canon.manifoldBoundary 3 M := h
        rw [Canon.manifoldBoundary_eq_boundary, hcb, ← Canon.manifoldBoundary_eq_boundary] at hmem
        exact (eq_empty_iff_forall_notMem.1 hCb _) ⟨(e.symm q.1).2, hmem⟩
      · ext y
        refine ⟨?_, fun hy ↦ ⟨e ⟨y, hy⟩, ?_⟩⟩
        · rintro ⟨k, rfl⟩
          simp only [h0, hmid]
          exact Subtype.coe_prop _
        · simp only [h0, hmid, e.symm_apply_apply]
    obtain ⟨z, -, W, Φ, hΦ, -, hΦ0, hΦ1⟩ := hg C hF
    refine (hred x hx).2 ?_
    let Φ₀ : Circle × Circle → M := fun q ↦ Φ (q, 0)
    have hΦ₀ : Topology.IsEmbedding Φ₀ := hΦ.comp (isEmbedding_prodMkLeft 0)
    let ψ : Circle × Circle ≃ₜ C := hΦ₀.toHomeomorph.trans (Homeomorph.setCongr hΦ0)
    have : CompactSpace C := isCompact_iff_compactSpace.1 hcl.isCompact
    refine ⟨fun q ↦ Φ (ψ.symm q.1, q.2), ?_, fun y ↦ ?_, fun y ↦ ?_, fun y hy ↦ ?_⟩
    · exact ⟨hΦ.comp (ψ.symm.prodCongr (Homeomorph.refl I)).isEmbedding,
        (isCompact_range (hΦ.continuous.comp
          (ψ.symm.prodCongr (Homeomorph.refl I)).continuous)).isClosed⟩
    · have := ψ.apply_symm_apply y
      exact congrArg Subtype.val this
    · exact connectedComponentIn_subset _ _ (hΦ1.subset ⟨ψ.symm y, rfl⟩)
    · rw [hCb2] at hy
      exact hy.elim
  · -- a sphere
    push Not at hπ
    have : SecondCountableTopology (EuclideanHalfSpace 3) :=
      TopologicalSpace.Subtype.secondCountableTopology _
    have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
    have hm := hC.isTopologicalManifoldWithBoundary
    have : CompactSpace C := isCompact_iff_compactSpace.1 hC.1.isCompact
    have := hm.locallyPathConnectedSpace
    have : ConnectedSpace C := isConnected_iff_connectedSpace.1 hCc
    have hp : PathConnectedSpace C := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    have : SimplyConnectedSpace C := simply_connected_iff_loops_nullhomotopic.2
      ⟨hp, fun y γ ↦ by
        have : Subsingleton (FundamentalGroup C y) := hπ y
        exact Path.Homotopic.Quotient.eq.1 (Subsingleton.elim
          (FundamentalGroup.fromPath ⟦γ⟧) (FundamentalGroup.fromPath ⟦Path.refl y⟧))⟩
    have hsph := nonempty_homeomorph_sphere_of_simplyConnected
      (Canon.manifoldBoundary_eq_empty_iff.1 hCb2)
    exact (hred x hx).1 hsph (hM.isIrreducible.2 C hsph ⟨c, hc, hc0⟩)

end SmithConjecture
