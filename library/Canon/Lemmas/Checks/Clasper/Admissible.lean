/-
The components of a graph clasper are the components of its incidence graph.
-/
import Canon.Lemmas.Clasper.AtlasConnected
import Canon.Lemmas.Clasper.IncidenceGraph

/-!
# Admissible graph claspers and uni-trivalent graphs

A graph clasper is drawn as a graph: its vertices are the leaves, disk-leaves and nodes, and its
edges join them.  The page calls a graph clasper admissible when every component has a disk-leaf,
and reads the components off this picture, while `Clasper.GraphClasper.IsAdmissible` speaks of the
connected components of the underlying surface.  This file shows that the two readings agree, in
every Hausdorff manifold.

## Main statements

* `Checks.ClasperAdmissible.connectedComponentIn_surface`: the component of the surface through a
  point of a constituent consists of the constituents that are joined to it by a path of edges,
  together with their bands.
* `Checks.ClasperAdmissible.isAdmissible_iff`: a graph clasper is admissible if and only if every
  component of its graph has a disk-leaf among its vertices.
-/

open Set Clasper
open scoped Manifold ContDiff

namespace Checks.ClasperAdmissible

variable {nl nd nn ne : ℕ}

/-- The midpoint of the chord at a slot lies in the standard piece of every constituent. -/
theorem slotRot_two_mem_stdPiece (c : Fin nl ⊕ Fin nd ⊕ Fin nn) (s : Fin 3) :
    slotRot s (0, 2) ∈ stdPiece c := by
  rcases c with l | d | v
  · exact slotRot_two_mem_stdAnnulus s
  · exact (slotRot_two_mem_stdAnnulus s).1
  · exact (slotRot_two_mem_stdAnnulus s).1

/-- The standard star of a constituent is connected. -/
theorem isPreconnected_stdStar (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : IsPreconnected (stdStar c) := by
  have hp : IsPreconnected (stdPiece c) := by
    rcases c with l | d | v
    · exact isPreconnected_stdAnnulus
    · exact convex_stdDisc.isPreconnected
    · exact convex_stdDisc.isPreconnected
  refine isPreconnected_of_forall (slotRot 0 (0, 2)) fun y hy => ?_
  rcases hy with hy | hy
  · exact ⟨stdPiece c, subset_union_left, slotRot_two_mem_stdPiece c 0, hy, hp⟩
  · obtain ⟨x, hx⟩ := mem_iUnion.1 hy
    refine ⟨stdPiece c ∪ slotRot (endSlot x.1) '' stdBand,
      union_subset_union_right _ (subset_iUnion_of_subset x subset_rfl),
      Or.inl (slotRot_two_mem_stdPiece c 0), Or.inr hx, ?_⟩
    exact IsPreconnected.union _ (slotRot_two_mem_stdPiece c _) (mem_image_of_mem _ two_mem_stdBand)
      hp (convex_stdBand.isPreconnected.image _ (contDiff_slotRot _).continuous.continuousOn)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ : Set M} {leaf : Fin nl → Set M}
  {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- The stars of two constituents that are joined by an edge have the band of that edge in
common. -/
theorem inter_nonempty_of_adj (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} (hc : (incidenceGraph ends).Adj c c') :
    (χ c '' stdStar c ∩ χ c' '' stdStar c').Nonempty := by
  obtain ⟨-, x, y, rfl, rfl, hxy⟩ := hc
  have hm : χ (endConstituent x) (slotRot (endSlot x) (0, 2)) ∈ edge (ends x).1 := by
    rw [h.2.2.2.2.2.1 x]
    exact mem_image_of_mem _ (mem_image_of_mem _ two_mem_stdBand)
  refine ⟨_, mem_image_of_mem _ (Or.inl (slotRot_two_mem_stdPiece _ (endSlot x))), ?_⟩
  rw [hxy, h.2.2.2.2.2.1 y] at hm
  exact image_mono (fun p hp => Or.inr (mem_iUnion.2 ⟨⟨y, rfl⟩, hp⟩)) hm

/-- Two constituents whose stars meet lie in one component of the incidence graph. -/
theorem reachable_of_mem (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    {c c' : Fin nl ⊕ Fin nd ⊕ Fin nn} {y : M} (hc : y ∈ χ c '' stdStar c)
    (hc' : y ∈ χ c' '' stdStar c') : (incidenceGraph ends).Reachable c c' := by
  obtain ⟨p, hp, rfl⟩ := hc
  obtain ⟨p', hp', hpp'⟩ := hc'
  rcases (h.2.2.2.2.2.2.1 c' c p' p (stdStar_subset_chartDomain c' hp')
    (stdStar_subset_chartDomain c hp)).1 hpp' with ⟨rfl, -⟩ | ⟨x, y, -, hxy, hx, hy, -⟩
  · exact SimpleGraph.Reachable.refl _
  · by_cases hcc' : c = c'
    · rw [hcc']
    · exact SimpleGraph.Adj.reachable ⟨hcc', y, x, hy, hx, hxy.symm⟩

/-- The component of the surface through a point of the star of a constituent is the union of the
stars of the constituents in the same component of the incidence graph. -/
theorem connectedComponentIn_surface [T2Space M]
    (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ) {a : Fin nl ⊕ Fin nd ⊕ Fin nn} {y : M}
    (hy : y ∈ χ a '' stdStar a) :
    connectedComponentIn ((⋃ l, leaf l) ∪ (⋃ d, diskLeaf d) ∪ (⋃ v, node v) ∪ ⋃ e, edge e) y =
      ⋃ c ∈ {c | (incidenceGraph ends).Reachable a c}, χ c '' stdStar c := by
  rw [← h.iUnion_image_stdStar]
  have hsub : ∀ c, χ c '' stdStar c ⊆ ⋃ c, χ c '' stdStar c := fun c =>
    subset_iUnion_of_subset c subset_rfl
  apply Subset.antisymm
  · set A : Set (Fin nl ⊕ Fin nd ⊕ Fin nn) := {c | (incidenceGraph ends).Reachable a c}
    have hcl : ∀ B : Set (Fin nl ⊕ Fin nd ⊕ Fin nn), IsClosed (⋃ c ∈ B, χ c '' stdStar c) :=
      fun B => (Set.toFinite B).isClosed_biUnion fun c _ =>
        ((isCompact_stdStar c).image_of_continuousOn
          ((h.1 c).continuousOn.mono (stdStar_subset_chartDomain c))).isClosed
    have hcov : connectedComponentIn (⋃ c, χ c '' stdStar c) y ⊆
        (⋃ c ∈ A, χ c '' stdStar c) ∪ ⋃ c ∈ Aᶜ, χ c '' stdStar c := by
      rw [← biUnion_union, union_compl_self, biUnion_univ]
      exact connectedComponentIn_subset _ _
    have hdis : Disjoint (⋃ c ∈ A, χ c '' stdStar c) (⋃ c ∈ Aᶜ, χ c '' stdStar c) := by
      rw [Set.disjoint_left]
      intro z hz hz'
      obtain ⟨c, hcA, hc⟩ := mem_iUnion₂.1 hz
      obtain ⟨c', hcA', hc'⟩ := mem_iUnion₂.1 hz'
      exact hcA' (SimpleGraph.Reachable.trans hcA (reachable_of_mem h hc hc'))
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
      (hcl A) (hcl Aᶜ) hcov (by rw [hdis.inter_eq, inter_empty]) with hs | hs
    · exact hs
    · exact absurd (hs (mem_connectedComponentIn (hsub a hy)))
        (Set.disjoint_left.1 hdis (mem_iUnion₂.2 ⟨a, SimpleGraph.Reachable.refl a, hy⟩))
  · refine iUnion₂_subset fun c hc => ?_
    obtain ⟨w⟩ := hc
    have hstar : ∀ c, IsPreconnected (χ c '' stdStar c) := fun c =>
      (isPreconnected_stdStar c).image _
        ((h.1 c).continuousOn.mono (stdStar_subset_chartDomain c))
    induction w generalizing y with
    | nil => exact (hstar _).subset_connectedComponentIn hy (hsub _)
    | cons hadj _ ih =>
      obtain ⟨z, hz, hz'⟩ := inter_nonempty_of_adj h hadj
      rw [connectedComponentIn_eq ((hstar _).subset_connectedComponentIn hy (hsub _) hz)]
      exact ih hz'

/-- A graph clasper in a Hausdorff manifold is admissible if and only if every component of its
graph, whose vertices are the leaves, the disk-leaves and the nodes, has a disk-leaf among its
vertices. -/
theorem isAdmissible_iff [T2Space M] (G : GraphClasper o γ)
    {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃ Fin G.numEdges × Bool}
    {twist : Fin G.numEdges → Bool}
    {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
    (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) :
    G.IsAdmissible ↔
      ∀ C : (incidenceGraph ends).ConnectedComponent, ∃ d, Sum.inr (Sum.inl d) ∈ C.supp := by
  have hd : ∀ d, G.diskLeaf d ⊆ χ (.inr (.inl d)) ''
      stdStar (.inr (.inl d) : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes) :=
    fun d => by
      rw [h.2.2.2.1 d]
      exact image_mono subset_union_left
  constructor
  · intro hG C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | _ c =>
      have hc : χ c (slotRot 0 (0, 2)) ∈ χ c '' stdStar c :=
        mem_image_of_mem _ (Or.inl (slotRot_two_mem_stdPiece c 0))
      obtain ⟨d, hdc⟩ := hG _ (h.iUnion_image_stdStar.subset (mem_iUnion.2 ⟨c, hc⟩))
      have hz : χ (Sum.inr (Sum.inl d)) (slotRot 0 (0, 2)) ∈ G.diskLeaf d := by
        rw [h.2.2.2.1 d]
        exact mem_image_of_mem _ (slotRot_two_mem_stdAnnulus 0).1
      obtain ⟨c', hcc', hc'⟩ := mem_iUnion₂.1 ((connectedComponentIn_surface h hc).subset (hdc hz))
      exact ⟨d, SimpleGraph.ConnectedComponent.sound
        ((reachable_of_mem h (hd d hz) hc').trans (SimpleGraph.Reachable.symm hcc'))⟩
  · intro hC x hx
    obtain ⟨c, hc⟩ := mem_iUnion.1 (h.iUnion_image_stdStar.superset hx)
    obtain ⟨d, hdc⟩ := hC ((incidenceGraph ends).connectedComponentMk c)
    refine ⟨d, fun y hy => (connectedComponentIn_surface h hc).superset ?_⟩
    exact mem_iUnion₂.2 ⟨_, (SimpleGraph.ConnectedComponent.exact hdc).symm, hd d hy⟩

end Checks.ClasperAdmissible
