/-
The outer nodes and the paths of the blocks at a vertex, named by the faces there.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Rows.VertexTreeTriangles
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Corner
import Canon.Bridge.Proofs.ShadowStateSum.Subdivision.Pieces

/-!
# The faces at a vertex as nodes and bands of its blocks

The fingers left over by a tree of the blocks at a vertex are the edges there, and the paths of
bands are the triangles there.  The path of a triangle ends at the node of an edge exactly when the
edge is one of its two sides.

## Main results

* `Canon.ShadowRow.exists_ends_eq_iff`: the sides of a triangle at a vertex;
* `Canon.ShadowRow.VertexTree.exists_labels`: the names.
-/

open Set Geometry Geometry.SimplicialComplex Canon.Ends Canon.GluingSpines

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} {v : E}

/-- An edge at the vertex is one of the two sides of a triangle there exactly when it lies in the
triangle. -/
theorem exists_ends_eq_iff {ends : facesAt K X v 3 → Bool → facesAt K X v 2}
    (hends : ∀ t, (ends t false : Finset E) ∪ ends t true = t) (e : facesAt K X v 2)
    (t : facesAt K X v 3) : (∃ c, ends t c = e) ↔ (e : Finset E) ⊆ t := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [← hends t]
    cases c
    exacts [Finset.subset_union_left, Finset.subset_union_right]
  · intro h
    obtain ⟨y, hyv, hy⟩ := exists_eq_pair e.2
    have : y ∈ (ends t false : Finset E) ∪ ends t true := by
      rw [hends t]
      exact h (by rw [hy]; simp)
    obtain ⟨c, hc⟩ : ∃ c, y ∈ (ends t c : Finset E) := by
      rcases Finset.mem_union.1 this with h' | h'
      exacts [⟨_, h'⟩, ⟨_, h'⟩]
    refine ⟨c, Subtype.ext (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
    · rw [hy, Finset.insert_subset_iff, Finset.singleton_subset_iff]
      exact ⟨(ends t c).2.2.1, hc⟩
    · rw [e.2.2.2, (ends t c).2.2.2]

/-- A node of the link of the vertex spans a face with it. -/
theorem IsNode.mem_facesAt {y : E} (h : IsNode (restrict K X) v y) :
    ({v, y} : Finset E) ∈ facesAt K X v 2 := by
  rcases h with h | h
  exacts [⟨IsSingularEdge.pair_mem h, Finset.mem_insert_self _ _, Finset.card_pair h.1⟩,
    ⟨h.2.1, Finset.mem_insert_self _ _, Finset.card_pair h.1⟩]

/-- An edge at the vertex is at a node of the link. -/
theorem exists_isNode_of_facesAt {e : Finset E} (he : e ∈ facesAt K X v 2) :
    ∃ y, e = {v, y} ∧ IsNode (restrict K X) v y := by
  obtain ⟨y, hy, rfl⟩ := exists_eq_pair he
  exact ⟨y, rfl, (em ((restrict K X).IsSingularEdge v y)).imp id fun h ↦ ⟨hy.symm, he.1, h⟩⟩

variable [Nonempty (Triangle (restrict K X))] {ε : (restrict K X).RegionOrientation}
  {F : (restrict K X).GermFrame}

/-- **The names of the outer fingers and of the paths**: the edges and the triangles at the
vertex. -/
theorem VertexTree.exists_labels (hK : IsSpineComplex (restrict K X)) (t : VertexTree ε F v) :
    ∃ (outer : facesAt K X v 2 → Σ i : VertexBlock ε F v, BlockNode ε F i.1)
      (label : (Σ i : VertexBlock ε F v, BlockBand ε F i.1) → facesAt K X v 3),
      BijOn outer univ {x | ¬t.IsJoined x} ∧
      (∀ e : facesAt K X v 2, ∃ y, (e : Finset E) = {v, y} ∧
        fingerKey ε F (outer e).1.1 (outer e).2.1 = .inr (v, y)) ∧
      (∀ x, (label x : Finset E) = (bandTriangle ε F x.1.1 x.2).1) ∧
      BijOn label {x | t.IsTop x} univ ∧
      (∀ i (h : i ≠ t.root) j, (∃ b, bandEnd ε F (t.parent i).1 j b = t.upNode i h) →
        label ⟨i, t.partner i h j⟩ = label ⟨t.parent i, j⟩) ∧
      ∀ ends : facesAt K X v 3 → Bool → facesAt K X v 2,
        (∀ s, (ends s false : Finset E) ∪ ends s true = s) → ∀ e β, (∃ c, ends β c = e) ↔
          ∃ j, (∃ b, bandEnd ε F (outer e).1.1 j b = (outer e).2) ∧
            label ⟨(outer e).1, j⟩ = β := by
  classical
  choose y hy hn using fun e : facesAt K X v 2 ↦ exists_isNode_of_facesAt e.2
  choose outer hout using fun e ↦ (existsUnique_edgeNode ε F hK (hn e)).exists
  let label : (Σ i : VertexBlock ε F v, BlockBand ε F i.1) → facesAt K X v 3 := fun x ↦
    ⟨(bandTriangle ε F x.1.1 x.2).1, (bandTriangle ε F x.1.1 x.2).2.1,
      t.mem_bandTriangle hK x.1 x.2, (bandTriangle ε F x.1.1 x.2).2.2⟩
  have htri := t.bijOn_bandTriangle hK
  refine ⟨outer, label, ⟨fun e _ ↦ ?_, fun e _ e' _ he ↦ ?_, fun x hx ↦ ?_⟩,
    fun e ↦ ⟨y e, hy e, hout e⟩, fun x ↦ rfl,
    ⟨mapsTo_univ _ _, fun x hx x' hx' h ↦ htri.injOn hx hx'
      (Subtype.ext (congrArg (fun s : facesAt K X v 3 ↦ (s : Finset E)) h)), fun β _ ↦ ?_⟩,
    fun i h j ⟨b, hb⟩ ↦ Subtype.ext
      (congrArg (fun Δ : Triangle (restrict K X) ↦ Δ.1) (t.bandTriangle_partner hK i h hb)),
    fun ends hends e β ↦ ?_⟩
  · exact (t.not_isJoined_iff hK _ _).2 ⟨y e, hn e, hout e⟩
  · have h := hout e
    rw [he, hout e'] at h
    exact Subtype.ext (by rw [hy e, hy e', (Prod.mk.inj (Sum.inr.inj h)).2])
  · obtain ⟨z, hz, hx'⟩ := (t.not_isJoined_iff hK x.1 x.2).1 hx
    refine ⟨⟨{v, z}, hz.mem_facesAt⟩, mem_univ _, ?_⟩
    set e : facesAt K X v 2 := ⟨{v, z}, hz.mem_facesAt⟩
    have hzy : y e = z := by
      have hne : z ≠ v := by rcases hz with h | h <;> exact h.1.symm
      have hmem : z ∈ (e : Finset E) := Finset.mem_insert_of_mem (Finset.mem_singleton_self z)
      rw [hy e, Finset.mem_insert, Finset.mem_singleton] at hmem
      exact (hmem.resolve_left hne).symm
    have he := hout e
    rw [hzy] at he
    exact (existsUnique_edgeNode ε F hK hz).unique he hx'
  · obtain ⟨x, hx, hΔ⟩ := htri.surjOn (show (⟨β, β.2.1, β.2.2.2⟩ : Triangle (restrict K X)) ∈
      {Δ : Triangle (restrict K X) | v ∈ Δ.1} from β.2.2.1)
    exact ⟨x, hx, Subtype.ext (congrArg (fun Δ : Triangle (restrict K X) ↦ Δ.1) hΔ)⟩
  · have hb := bijOn_edgeNode ε F hK (k := (outer e).2) (hout e)
    rw [exists_ends_eq_iff hends, hy e, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    constructor
    · intro h
      obtain ⟨j, hj, hΔ⟩ := hb.surjOn (show (⟨β, β.2.1, β.2.2.2⟩ : Triangle (restrict K X)) ∈
        {Δ : Triangle (restrict K X) | v ∈ Δ.1 ∧ y e ∈ Δ.1} from h)
      exact ⟨j, hj, Subtype.ext (congrArg (fun Δ : Triangle (restrict K X) ↦ Δ.1) hΔ)⟩
    · rintro ⟨j, hj, rfl⟩
      exact hb.mapsTo hj

end Canon.ShadowRow

end
