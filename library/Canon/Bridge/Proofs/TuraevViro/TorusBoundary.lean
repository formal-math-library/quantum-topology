/-
The cusps of an oriented ideal triangulation of a manifold bounded by tori.
-/
import Canon.Bridge.Proofs.TuraevViro.CuspEuler
import Canon.Lemmas.ThreeDIndex.EdgeEnds
import Canon.Manifold3.BoundaryTori
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Torus cusps from torus boundary

An oriented ideal triangulation glues no edge to itself backwards, so it is an ideal triangulation
in the sense of `TuraevViro.GluedTetrahedra.IsIdeal`.  If the manifold is compact and bounded by
tori, the surface at each cusp is one of these tori and has Euler characteristic zero.

## Main results

* `TuraevViro.GluedTetrahedra.IsOrientedIdeal.isTorusCusped`
-/

noncomputable section

open Finset
open scoped Manifold Topology

namespace Manifold3.BoundaryTori

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {r : ℕ} (b : BoundaryTori M r)

/-- The component of the boundary at a point of a boundary torus is that torus. -/
theorem connectedComponentIn_boundary_eq {i : Fin r} {x : M} (hx : x ∈ Set.range (b.torus i)) :
    connectedComponentIn ((𝓡∂ 3).boundary M) x = Set.range (b.torus i) := by
  have hsub : Set.range (b.torus i) ⊆ (𝓡∂ 3).boundary M :=
    b.iUnion_range ▸ Set.subset_iUnion (fun j => Set.range (b.torus j)) i
  refine Set.Subset.antisymm ?_
    ((isConnected_range (b.isEmbedding i).continuous).isPreconnected.subset_connectedComponentIn
      hx hsub)
  have hc : ∀ j, IsClosed (Set.range (b.torus j)) := fun j =>
    (isCompact_range (b.isEmbedding j).continuous).isClosed
  have hrest : IsClosed (⋃ j ∈ ({i}ᶜ : Set (Fin r)), Set.range (b.torus j)) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => hc j
  intro y hy
  by_contra hyi
  have hsplit : (𝓡∂ 3).boundary M ⊆
      Set.range (b.torus i) ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin r)), Set.range (b.torus j) := by
    intro z hz
    rw [← b.iUnion_range, Set.mem_iUnion] at hz
    obtain ⟨j, hj⟩ := hz
    rcases eq_or_ne j i with rfl | hne
    · exact Or.inl hj
    · exact Or.inr (Set.mem_biUnion hne hj)
  have hcomp := connectedComponentIn_subset ((𝓡∂ 3).boundary M) x
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _
    (hc i) hrest (hcomp.trans hsplit) ⟨x, mem_connectedComponentIn (hsub hx), hx⟩
    ⟨y, hy, (hsplit (hcomp hy)).resolve_left hyi⟩
  simp only [Set.mem_iUnion] at hz'
  obtain ⟨j, hne, hj⟩ := hz'
  exact Set.disjoint_left.1 (b.disjoint hne) hj hz

end Manifold3.BoundaryTori

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The ends of the edge of a vertex of a cusp triangulation are its cusp and that of the
opposite vertex. -/
theorem ends_cuspVertexEdge (v : T.CuspVertex) :
    T.ends (CuspVertex.edge T v) =
      s(CuspVertex.cusp T v, CuspVertex.cusp T (CuspVertex.opposite T v)) := by
  obtain ⟨⟨⟨t, a, c⟩, hac⟩, rfl⟩ := Quot.mk_surjective v
  refine Eq.trans (congrArg T.ends (congrArg (T.edge t) (Subtype.ext ?_))) (T.ends_joinEdge t hac)
  simp [TetEdge.join, TetEdge.mk', hac]

open Classical in
/-- The vertices of the cusp triangulation at a cusp are the ends of the edges there. -/
theorem IsOrientedIdeal.card_cuspVertex_at (h : T.IsOrientedIdeal) (c : T.VertexClass) :
    #{v : T.CuspVertex | CuspVertex.cusp T v = c} =
      ∑ e, (T.ends e).toMultiset.count c := by
  rw [card_eq_sum_card_fiberwise (f := CuspVertex.edge T) (t := univ) fun _ _ => mem_univ _]
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨v, rfl⟩ := CuspVertex.edge_surjective e
  rw [filter_comm, CuspVertex.filter_edge, ends_cuspVertexEdge, filter_insert, filter_singleton]
  have hcount : ∀ {α : Type} [DecidableEq α] (c x y : α),
      Multiset.count c (s(x, y)).toMultiset =
        (if x = c then 1 else 0) + if y = c then 1 else 0 := by
    intro α _ c x y
    show Multiset.count c ({x, y} : Multiset α) = _
    simp [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton, eq_comm,
      add_comm]
  refine Eq.trans ?_ (hcount (α := T.Cusp) c _ _).symm
  have hne := (CuspVertex.opposite_ne h v).symm
  split_ifs <;> simp [hne]

variable [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- An oriented ideal triangulation of a compact manifold bounded by tori has torus cusps. -/
theorem IsOrientedIdeal.isTorusCusped {r : ℕ} (h : T.IsOrientedIdeal)
    (hM : Nonempty (Manifold3.BoundaryTori M r)) : T.IsTorusCusped := by
  classical
  obtain ⟨b⟩ := hM
  have hbd : Canon.manifoldBoundary 3 M = (𝓡∂ 3).boundary M :=
    Canon.manifoldBoundary_eq_boundary
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have hman : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    ⟨inferInstance, ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M,
      fun x => ⟨chartAt _ x, mem_chart_source _ x⟩⟩
  refine ⟨h, fun c => ?_⟩
  have htorus : ∀ x ∈ Canon.manifoldBoundary 3 M,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 M) x ≃ₜ Circle × Circle) := by
    intro x hx
    rw [hbd] at hx ⊢
    rw [← b.iUnion_range, Set.mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    rw [b.connectedComponentIn_boundary_eq hi]
    exact ⟨(b.isEmbedding i).toHomeomorph.symm⟩
  rw [h.card_cuspVertex_at c]
  exact T.two_mul_sum_count_ends ⟨h.1, h.not_hasReversedEdge⟩ h.2 hman htorus c

end TuraevViro.GluedTetrahedra

end
