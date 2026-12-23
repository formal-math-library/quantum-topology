/-
The corner at a vertex cut into the pairs of balls of its blocks.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowFigure
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Rim

/-!
# The corner at a vertex in blocks

The corner at a vertex is made of a pair of balls for each block there, with the figure of the
block, each taking the two halves as they are or exchanged.  Across a pair within the vertex the
node of the block nearer the root goes onto the node of the other by the map of nodes, mirrored.
A band lies over a triangle along a segment of the path there.

## Main definitions

* `Canon.ShadowRow.IsCornerCut`: the pairs.
-/

open Set Metric Geometry Geometry.SimplicialComplex
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) (X : Set E) [Nonempty (Triangle (restrict K X))]
  (ε : (restrict K X).RegionOrientation) (F : (restrict K X).GermFrame) {v : E}

/-- The pairs `Q` of the blocks at `v` cut the corner there, halved by `A`, the side `c` of the
block `i` in the half `xor c (exchanged i)`; `g` maps the nodes at the pairs within the vertex. -/
structure IsCornerCut (A : Bool → Set E) (ends : facesAt K X v 3 → Bool → facesAt K X v 2)
    (θ : facesAt K X v 3 → Bool → E → ℝ) (g : RowBlock ε F → Fin 5 → ℝ × ℝ → ℝ × ℝ)
    (exchanged : VertexBlock ε F v → Bool)
    (Q : ∀ i : VertexBlock ε F v, BallPair E (BlockNode ε F i.1) (BlockBand ε F i.1)) : Prop where
  figure_eq : ∀ i c, (Q i).figure c = rowFigure ε F i.1
  side_eq : ∀ i c, (Q i).side c = (Q i).support ∩ A (xor c (exchanged i))
  support_subset : ∀ i, (Q i).support ⊆ cornerPiece K X v
  cover : ∀ y ∈ cornerPiece K X v, ∃ i, y ∈ (Q i).support
  meet : ∀ i j, i ≠ j → ∀ y ∈ (Q i).support ∩ (Q j).support,
    ∃ (k : BlockNode ε F i.1) (l : BlockNode ε F j.1) (c : RowJoint ε F) (b : Bool),
      fingerKey ε F i.1 k.1 = .inl (c, b) ∧ fingerKey ε F j.1 l.1 = .inl (c, !b) ∧
        y ∈ (Q i).nodePart k ∧ y ∈ (Q j).nodePart l
  node_edge : ∀ i (k : BlockNode ε F i.1) y, fingerKey ε F i.1 k.1 = .inr (v, y) →
    (Q i).nodePart k = levelFibre K X {v, y}
  nodePart_eq : ∀ i j (k : BlockNode ε F i.1) (l : BlockNode ε F j.1) c b,
    fingerKey ε F i.1 k.1 = .inl (c, b) → fingerKey ε F j.1 l.1 = .inl (c, !b) →
      (Q i).nodePart k = (Q j).nodePart l
  join : ∀ i j (k : BlockNode ε F i.1) (l : BlockNode ε F j.1) c b,
    fingerKey ε F i.1 k.1 = .inl (c, b) → fingerKey ε F j.1 l.1 = .inl (c, !b) →
      upFinger ε F j.1 = some l.1 → exchanged j = xor (exchanged i) (isCrossFinger ε F i.1 k.1) ∧
        ∀ s y, ∀ p ∈ nodePatch (planarSlots ε F i.1 k.1),
          (y ∈ (Q i).side s ∧ (Q i).toBall s y = planeToSphere (fingerPlace k.1 p)) ↔
            (y ∈ (Q j).side (xor s (isCrossFinger ε F i.1 k.1)) ∧
              (Q j).toBall (xor s (isCrossFinger ε F i.1 k.1)) y =
                planeToSphere (fingerPlace l.1 (-(g i.1 k.1 p).1, (g i.1 k.1 p).2)))
  band : ∀ i (j : BlockBand ε F i.1) (t : facesAt K X v 3),
    (t : Finset E) = (bandTriangle ε F i.1 j).1 → ∃ (lo hi : ℝ) (σ : Bool),
      lo ≠ hi ∧ lo ∈ Icc (0 : ℝ) 1 ∧ hi ∈ Icc (0 : ℝ) 1 ∧ ∀ s y, ∀ p ∈ bandDomain,
        (y ∈ (Q i).side s ∧ (Q i).toBall s y = (rowFigure ε F i.1).band j p) ↔
          (y ∈ bandSet K X v A t (xor s (exchanged i)) ∧
            pathCoord ends θ t (xor s (exchanged i)) y = bandPlace lo hi σ p)
  exists_band : ∀ i, ∀ t ∈ (restrict K X).faces, t.card = 3 →
    ∀ y ∈ (Q i).support ∩ levelPiece K X t,
      ∃ j : BlockBand ε F i.1, (bandTriangle ε F i.1 j).1 = t ∧ y ∈ (Q i).bandPart j

end Canon.ShadowRow

end
