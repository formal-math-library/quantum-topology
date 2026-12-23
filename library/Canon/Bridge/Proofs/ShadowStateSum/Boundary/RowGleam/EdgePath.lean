/-
The isotopies of all edges from the turns of the pictures.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowGleam.EdgeIsotopy
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.FaceTurns

/-!
# The isotopies of all edges

At each edge the finger of the edge at its first end moves the points of the fibre back by its
isotopy.  Where the coordinates at the two ends are mirror images after the turns these moves carry
halves to halves.

## Main definitions

* `Canon.ShadowRow.edgePath`: the isotopies.

## Main results

* `Canon.ShadowRow.edgePath_eq`: it is the move at the finger of the edge.
* `Canon.ShadowRow.IsCornerPictures.isEdgeIsotopy_edgePath`: it carries halves to halves.
-/

open Set Geometry Geometry.SimplicialComplex
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {X : Set E} [Nonempty (Triangle (restrict K X))]
  {ε : (restrict K X).RegionOrientation} {F : (restrict K X).GermFrame}

open Classical in
/-- The isotopy of the fibre of the edge from `v` to `w`: the move at the finger of the edge at
`v`. -/
def edgePath (coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ)
    (H' : RowBlock ε F → Fin 5 → ℝ → ℂ × ℝ → ℂ × ℝ) (v w : E) : ℝ → E → E :=
  if h : ∃ p : RowBlock ε F × Fin 5, p.2 ∈ blockFingers ε F p.1 ∧
      fingerKey ε F p.1 p.2 = .inr (v, w) then
    edgeMove (coord h.choose.1 h.choose.2) (levelFibre K X {v, w}) (H' h.choose.1 h.choose.2)
  else fun _ => id

variable {coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ}
  {H H' : RowBlock ε F → Fin 5 → ℝ → ℂ × ℝ → ℂ × ℝ} (hK : IsSpineComplex (restrict K X))
include hK

omit [Nonempty (Triangle (restrict K X))] in
/-- It is the move at any finger with the key of the edge. -/
theorem edgePath_eq {ξ : RowBlock ε F} {k : Fin 5} (hk : k ∈ blockFingers ε F ξ) {v w : E}
    (e : fingerKey ε F ξ k = .inr (v, w)) :
    edgePath coord H' v w = edgeMove (coord ξ k) (levelFibre K X {v, w}) (H' ξ k) := by
  have hex : ∃ p : RowBlock ε F × Fin 5, p.2 ∈ blockFingers ε F p.1 ∧
      fingerKey ε F p.1 p.2 = .inr (v, w) := ⟨(ξ, k), hk, e⟩
  have hp := (existsUnique_fingerKey_node ε F hK (isNode_of_fingerKey ε F hK hk e)).unique
    hex.choose_spec (y₂ := (ξ, k)) ⟨hk, e⟩
  rw [edgePath, dif_pos hex, hp]

omit hK [Nonempty (Triangle (restrict K X))] in
/-- The two ends of an edge form a node. -/
theorem isNode_of_edge {v w : E} (hne : v ≠ w) (hf : ({v, w} : Finset E) ∈ (restrict K X).faces) :
    IsNode (restrict K X) v w := by
  by_cases hs : (restrict K X).IsSingularEdge v w
  · exact .inl hs
  · exact .inr ⟨hne, hf, hs⟩

variable {A : E → Bool → Set E} {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2}
  {reg : RowBlock ε F → Set E} {face : RowJoint ε F → Set E}
  {rim : RowBlock ε F → Fin 10 → Set E} {angle : RowBlock ε F → Fin 10 → E → Circle}
  {P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
    (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)}

/-- **The isotopies carry halves to halves**, once the turned coordinates at the ends of the edges
are mirror images and only first ends turn. -/
theorem IsCornerPictures.isEdgeIsotopy_edgePath
    (h : IsCornerPictures K X ε F A ends reg face coord rim angle P)
    (hiso : ∀ ξ k, IsFaceIsotopy (blockPattern ε F ξ).arcs (blockArcSet ε F ξ) k (H ξ k) (H' ξ k))
    (hsym : ∀ ξ k τ, IsSlotSymmetry (trueSlots K X ε F ξ k) (H ξ k τ) (H' ξ k τ))
    (hid : ∀ ξ k, (∀ v y, k ∈ blockFingers ε F ξ → fingerKey ε F ξ k = .inr (v, y) →
      ¬WellOrderingRel v y) → H ξ k = fun _ => id)
    (hmirror : ∀ ξ η, ∀ k ∈ blockFingers ε F ξ, ∀ l ∈ blockFingers ε F η,
      blockSide ε F η l = ((blockSide ε F ξ k).1, !(blockSide ε F ξ k).2) →
        ∀ z ∈ face (blockSide ε F ξ k).1,
          H ξ k 1 (coord ξ k z) = fingerMirror (H η l 1 (coord η l z)))
    {v w : E} (hf : ({v, w} : Finset E) ∈ (restrict K X).faces) (hlt : WellOrderingRel v w) :
    IsEdgeIsotopy K X A v w (edgePath coord H' v w) := by
  have hne : v ≠ w := fun e => irrefl (r := WellOrderingRel) v (e ▸ hlt : WellOrderingRel v v)
  obtain ⟨⟨ξ, k⟩, hk, e⟩ :=
    (existsUnique_fingerKey_node ε F hK (isNode_of_edge hne hf)).exists
  obtain ⟨-, η, l, hl, e', -, -, hs⟩ := exists_edge_opposite ε F hK hk e
  rw [edgePath_eq hK hk e]
  refine h.isEdgeIsotopy hK hk hl e e' hs (hsym ξ k) (hiso ξ k).continuousOn_inv (hiso ξ k).zero
    fun z hz => ?_
  rw [hmirror ξ η k hk l hl hs z hz, hid η l fun v' y' _ hv => ?_]
  · rfl
  rw [e', Sum.inr.injEq, Prod.mk.injEq] at hv
  obtain ⟨rfl, rfl⟩ := hv
  exact asymm (r := WellOrderingRel) hlt

end Canon.ShadowRow

end
