/-
The graph of the figure at a vertex of a shadow.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Figure.LinkGraph
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Corner

/-!
# The graph at a vertex

In the figure at a vertex of a spine complex the nodes and bands are the edges and triangles at
the vertex, so it is the link: connected, two or three bands at a node, trivalent nodes linked.

## Main results

* `Canon.ShadowRow.vertexFigure_rigidity_hyps`: the hypotheses of rigidity.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Relation

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} {v : E} {Y : Type*} [TopologicalSpace Y]

/-- A figure with a node for each edge and a band for each triangle at a vertex of a spine
complex, the ends of a band being two sides that cover its triangle, meets the hypotheses of
rigidity; a node has as many bands as its edge has triangles. -/
theorem vertexFigure_rigidity_hyps (hL : IsSpineComplex (restrict K X))
    (hv : {v} ∈ (restrict K X).faces)
    (F : RibbonFigure Y (facesAt K X v 2) (facesAt K X v 3))
    (hF : ∀ t, (F.ends t false : Finset E) ∪ F.ends t true = t) :
    F.Connected ∧ (∀ e, (F.endsAt e).ncard ≤ 3) ∧
      (∀ e e', (F.endsAt e).ncard = 3 → (F.endsAt e').ncard = 3 → ReflTransGen F.Linked e e') ∧
      (∀ e : facesAt K X v 2, (F.endsAt e).ncard = (trianglesAt hL.finite e.1).card) ∧
      (v ∉ singularSet hL.finite → ∀ e, (F.endsAt e).ncard ≤ 2) := by
  choose w hwv hw using fun e : facesAt K X v 2 => exists_eq_pair e.2
  have hinj : Function.Injective w := fun e e' h => Subtype.ext (by rw [hw e, hw e', h])
  obtain ⟨h1, h2, h3, h4, h5⟩ := RibbonFigure.rigidity_hyps_of_isSpineComplex (F := F) hL hv hinj hwv
    (fun e => hw e ▸ e.2.1) (τ := fun t : facesAt K X v 3 => (t : Finset E))
    Subtype.val_injective (by
      ext t
      refine ⟨?_, fun ⟨ht, hc, hvt⟩ => ⟨⟨t, ht, hvt, hc⟩, rfl⟩⟩
      rintro ⟨s, rfl⟩
      exact ⟨s.2.1, s.2.2.2, s.2.2.1⟩)
    fun t => by
      rw [← hF t, hw (F.ends t false), hw (F.ends t true)]
      ext u
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
  exact ⟨h1, h2, h3, fun e => by rw [h4 e, ← hw e], h5⟩

end Canon.ShadowRow

end
