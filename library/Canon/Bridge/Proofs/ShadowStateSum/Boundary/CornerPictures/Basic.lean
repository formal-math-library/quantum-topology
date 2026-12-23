/-
The pictures of the blocks in the corners at the vertices of a shadow.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.RowFigure
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.BlockFigure.NodeCoord
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.VertexPair.Corner

/-!
# Pictures in the corners

The corner at each vertex of a shadow is cut into regions of the blocks at the vertex, pictured in
the used parts of the blocks, with exact mirror images at the pairs within the vertex.  At the node
of an edge the halves of the chart of the vertex go to the halves of a planar node.  Over a
triangle each rim is a segment of the path through the vertex times the circle; there the angle,
less the turn of the untwisting, depends only on the point of the circle and is `±1` exactly where
the halves meet.

## Main definitions

* `Canon.ShadowRow.trueSlots`: the slots at a finger of a block.
* `Canon.ShadowRow.IsCornerPictures`: the pictures.
-/

open Set Metric Geometry Geometry.SimplicialComplex
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) (X : Set E) [Nonempty (Triangle (restrict K X))]
  (ε : (restrict K X).RegionOrientation) (F : (restrict K X).GermFrame)

/-- The slots at a finger of a block after its twist. -/
def trueSlots (ξ : RowBlock ε F) (k : Fin 5) : Finset (Fin 4) :=
  (planarSlots ε F ξ k).image (fingerPerm ε F ξ k)

/-- The pictures `P` of the regions `reg` in the corners at the vertices, halved by `A`, with the
two sides `ends` of each triangle at a vertex. -/
structure IsCornerPictures (A : E → Bool → Set E)
    (ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2)
    (reg : RowBlock ε F → Set E) (face : RowJoint ε F → Set E)
    (coord : RowBlock ε F → Fin 5 → E → ℂ × ℝ) (rim : RowBlock ε F → Fin 10 → Set E)
    (angle : RowBlock ε F → Fin 10 → E → Circle)
    (P : ∀ ξ, UsedPicture (blockPattern ε F ξ).arcs (blockFingers ε F ξ) (blockArcSet ε F ξ)
      (reg ξ) (fun k => face (blockSide ε F ξ k).1) (coord ξ) (rim ξ) (angle ξ)) : Prop where
  isCompact_reg : ∀ ξ, IsCompact (reg ξ)
  reg_subset : ∀ ξ, reg ξ ⊆ cornerPiece K X (blockVertex ε F ξ)
  cover : ∀ v, {v} ∈ (restrict K X).faces → ∀ y ∈ cornerPiece K X v,
    ∃ ξ, blockVertex ε F ξ = v ∧ y ∈ reg ξ
  face_subset : ∀ ξ, ∀ k ∈ blockFingers ε F ξ, face (blockSide ε F ξ k).1 ⊆ reg ξ
  face_edge : ∀ ξ, ∀ k ∈ blockFingers ε F ξ, ∀ y, fingerKey ε F ξ k = .inr (blockVertex ε F ξ, y) →
    face (blockSide ε F ξ k).1 = levelFibre K X {blockVertex ε F ξ, y}
  meet : ∀ ξ η, ξ ≠ η → blockVertex ε F ξ = blockVertex ε F η → ∀ y ∈ reg ξ ∩ reg η,
    ∃ c, y ∈ face c ∧ (∃ k ∈ blockFingers ε F ξ, (blockSide ε F ξ k).1 = c) ∧
      ∃ k ∈ blockFingers ε F η, (blockSide ε F η k).1 = c
  mirror : ∀ ξ η, ∀ k ∈ blockFingers ε F ξ, ∀ l ∈ blockFingers ε F η, ∀ c b,
    fingerKey ε F ξ k = .inl (c, b) → fingerKey ε F η l = .inl (c, !b) →
      ∀ y ∈ face c, coord ξ k y = fingerMirror (coord η l y)
  halves : ∀ ξ, ∀ k ∈ blockFingers ε F ξ, ∀ y, fingerKey ε F ξ k = .inr (blockVertex ε F ξ, y) →
    ∃ flip : Bool, ∀ b,
      coord ξ k '' (face (blockSide ε F ξ k).1 ∩ A (blockVertex ε F ξ) b) =
        sideHoles (trueSlots K X ε F ξ k) (xor b flip)
  rim_subset : ∀ ξ, ∀ j ∈ blockArcSet ε F ξ, rim ξ j ⊆ reg ξ
  exists_rim : ∀ ξ, ∀ t ∈ (restrict K X).faces, t.card = 3 → ∀ y ∈ reg ξ ∩ levelPiece K X t,
    ∃ j : BlockBand ε F ξ, (bandTriangle ε F ξ j).1 = t ∧ y ∈ rim ξ j
  segment : ∀ ξ, ∀ j : BlockBand ε F ξ, ∀ t : facesAt K X (blockVertex ε F ξ) 3,
    (t : Finset E) = (bandTriangle ε F ξ j).1 →
      ∃ (lo hi : ℝ) (place β : ℝ → ℝ), lo ≠ hi ∧ lo ∈ Icc (0 : ℝ) 1 ∧ hi ∈ Icc (0 : ℝ) 1 ∧
        ContinuousOn place (uIcc lo hi) ∧ place lo ≤ 1 / 4 ∧ 3 / 4 ≤ place hi ∧
        Continuous β ∧ β hi - β lo = -((blockShape ε F ξ).halves j : ℝ) / 2 ∧
        (∀ y, y ∈ rim ξ j ↔ y ∈ cornerPiece K X (blockVertex ε F ξ) ∩ levelPiece K X t ∧
          pathPlace K t (ends _ t false) (ends _ t true) y ∈ uIcc lo hi) ∧
        (∀ y ∈ rim ξ j, (P ξ).picture y = toSphereThree (ribbonTube
          ((blockPattern ε F ξ).arcs.arc j)
          (place (pathPlace K t (ends _ t false) (ends _ t true) y), (angle ξ j y : ℂ)))) ∧
        ∃ base : E → Circle, ContinuousOn base (levelFibre K X t) ∧
          InjOn base (levelFibre K X t) ∧
          (∀ y ∈ rim ξ j, angle ξ j y =
            Circle.exp (2 * Real.pi * β (pathPlace K t (ends _ t false) (ends _ t true) y)) *
              base (fibrePoint K t y)) ∧
          ∀ z ∈ levelFibre K X t, ((base z : ℂ).im = 0 ↔
            z ∈ A (blockVertex ε F ξ) true ∩ A (blockVertex ε F ξ) false)

end Canon.ShadowRow

end
