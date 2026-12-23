/-
The Euler characteristic and the ends of a closed piece of an irreducible sutured manifold.
-/
import Canon.Bridge.Proofs.Sutured.NotTaut.PieceCore
import Canon.Bridge.Proofs.Sutured.NotTaut.PieceGenus
import Canon.Lemmas.Sutured.NotTaut.PieceEnds

/-!
# Closed pieces of irreducible manifolds

Let some lower and some upper circles of a balanced diagram of an irreducible sutured manifold
miss each other.  A piece that they leave and that does not reach the boundary is the interior of
a compact surface of positive genus, so its Euler characteristic and the number of its ends add
to at most zero.

## Main results

* `Sutured.BalancedDiagram.eulerCharacteristic_add_pieceEnds_nonpos`: the bound.
-/

open Set Function
open Manifold3 (circleSet)
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- A piece whose image keeps away from the boundary has compact closure in the surface. -/
theorem isCompact_closure_of_disjoint_boundary {P : Set D.Surface}
    (hP : Disjoint (closure (D.inclusion '' P)) ((𝓡∂ 3).boundary M)) :
    IsCompact (closure P) := by
  have hsub : closure (D.inclusion '' P) ⊆ range D.inclusion := by
    intro q hq
    rw [D.range_inclusion]
    refine ⟨((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).2 (disjoint_left.1 hP hq), ?_⟩
    refine (isClosed_singleton.preimage D.isGradientLike.2.1.continuous).closure_subset_iff.2 ?_ hq
    rintro _ ⟨z, -, rfl⟩
    exact (D.range_inclusion.subset (mem_range_self z)).2
  rw [D.isEmbedding.closure_eq_preimage_closure_image, D.isEmbedding.isCompact_iff,
    image_preimage_eq_of_subset hsub]
  exact isClosed_closure.isCompact

/-- **The bound at a closed piece.**  In an irreducible manifold the Euler characteristic of a
piece that does not reach the boundary and the number of its ends add to at most zero. -/
theorem eulerCharacteristic_add_pieceEnds_nonpos (hM : Manifold3.IsIrreducible M)
    {Pl Pu : Finset (Fin D.size)}
    (hsep : ∀ i ∈ Pl, ∀ j ∈ Pu, Disjoint (range (D.lower i)) (range (D.upper j))) {x : D.Surface}
    (hx : x ∉ (⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))
    (hclosed : Disjoint (closure (D.inclusion '' connectedComponentIn
      ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ x))
      ((𝓡∂ 3).boundary M)) :
    AlgebraicTopology.eulerCharacteristic ↥(connectedComponentIn
        ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ x) +
      pieceEnds D.lower D.upper Pl Pu (connectedComponentIn
        ((⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j))ᶜ x) ≤ 0 := by
  classical
  have : T2Space D.Surface := D.t2Space_surface
  have : SecondCountableTopology D.Surface := D.secondCountableTopology_surface
  let c : ↥Pl ⊕ ↥Pu → Circle → D.Surface := Sum.elim (fun i => D.lower i) fun j => D.upper j
  have hW : ⋃ k, range (c k) =
      (⋃ i ∈ Pl, range (D.lower i)) ∪ ⋃ j ∈ Pu, range (D.upper j) := by
    simp [c, iUnion_sum, iUnion_subtype]
  have hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k) := by
    rintro (i | j)
    exacts [D.lower_isSmoothEmbedding _, D.upper_isSmoothEmbedding _]
  have hd : Pairwise fun k l => Disjoint (range (c k)) (range (c l)) := by
    rintro (i | j) (i' | j') hne
    · exact D.lower_pairwise_disjoint fun h => hne (congrArg Sum.inl (Subtype.ext h))
    · exact hsep _ i.2 _ j'.2
    · exact (hsep _ i'.2 _ j.2).symm
    · exact D.upper_pairwise_disjoint fun h => hne (congrArg Sum.inr (Subtype.ext h))
  have hcpt := D.isCompact_closure_of_disjoint_boundary hclosed
  rw [← hW] at hx hcpt ⊢
  obtain ⟨Q, g, n, G, hQ, hinj, hbd, hχ, hends⟩ := exists_pieceCore hc hd hx hcpt
  have hg : 0 < g := D.pos_genus_of_piece hM hsep hQ G hinj fun y hy => hW.subset (hbd y hy)
  have hpiece : pieceEnds D.lower D.upper Pl Pu (connectedComponentIn (⋃ k, range (c k))ᶜ x) =
      n := by
    rw [← hends, Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (Finset.sum_coe_sort Pl _).symm (Finset.sum_coe_sort Pu _).symm
  rw [hχ, hpiece]
  omega

end Sutured.BalancedDiagram

end
