/-
The faces of the blocks in cut corners, named by the pairs.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.CutData
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.EdgeSymmetry.Edge
import Canon.Bridge.Proofs.ShadowStateSum.Rows.Components

/-!
# The faces in cut corners

When the corners at all vertices are cut into blocks, the parts over the two fingers of a pair
coincide: within a vertex by the cut, at an edge both are the fibre of the edge.

## Main results

* `Canon.ShadowRow.BallPair.exists_node_of_mem`: every side at a point over a node sees it there;
* `Canon.ShadowRow.nodePart_eq_of_blockSide`: one face for each pair.
-/

open Set Metric Geometry Geometry.SimplicialComplex
open Canon Canon.Ends Canon.GluingSpines Canon.CraneYetter

noncomputable section

namespace Canon.ShadowRow

namespace BallPair

variable {Y N B : Type*} [TopologicalSpace Y] {P : BallPair Y N B}
  {G : RibbonFigure TwoSphere N B} (hG : ∀ c, P.figure c = G) {c : Bool} {y : Y}
include hG

/-- Over a node, with one figure on both spheres, every side at the point shows the node. -/
theorem exists_node_of_mem {n : N} (hy : y ∈ P.nodePart n) (hc : y ∈ P.side c) :
    ∃ z ∈ closedBall (0 : ℂ) 1, P.toBall c y = G.node n z := by
  obtain ⟨b, hb, z, hz, e⟩ := hy
  rw [hG] at e
  refine ⟨z, hz, ?_⟩
  cases b <;> cases c <;> first
    | exact e
    | exact (P.toBall_eq y ⟨hc, hb⟩).trans e
    | exact (P.toBall_eq y ⟨hb, hc⟩).symm.trans e

end BallPair

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

variable {K : SimplicialComplex ℝ E} {X : Set E} [Nonempty (Triangle (restrict K X))]
  {ε : (restrict K X).RegionOrientation} {F : (restrict K X).GermFrame}

/-- **One face for each pair**: the parts over its two fingers coincide. -/
theorem nodePart_eq_of_blockSide (hK : IsSpineComplex (restrict K X)) {A : E → Bool → Set E}
    {ends : ∀ v, facesAt K X v 3 → Bool → facesAt K X v 2}
    {θ : ∀ v, facesAt K X v 3 → Bool → E → ℝ} {g : RowBlock ε F → Fin 5 → ℝ × ℝ → ℝ × ℝ}
    {exchanged : ∀ v, VertexBlock ε F v → Bool}
    {Q : ∀ v, ∀ i : VertexBlock ε F v, BallPair E (BlockNode ε F i.1) (BlockBand ε F i.1)}
    (h : ∀ ξ : RowBlock ε F, IsCornerCut K X ε F (A (blockVertex ε F ξ)) (ends _) (θ _) g
      (exchanged (blockVertex ε F ξ)) (Q (blockVertex ε F ξ)))
    {ξ η : RowBlock ε F} (k : BlockNode ε F ξ) (l : BlockNode ε F η)
    (hc : (blockSide ε F ξ k).1 = (blockSide ε F η l).1) :
    (Q (blockVertex ε F ξ) ⟨ξ, rfl⟩).nodePart k =
      (Q (blockVertex ε F η) ⟨η, rfl⟩).nodePart l := by
  by_cases hb : (blockSide ε F ξ k).2 = (blockSide ε F η l).2
  · obtain ⟨h1, h2⟩ := Prod.mk.inj ((existsUnique_blockSide ε F hK _).unique (y₁ := (ξ, k.1))
      (y₂ := (η, l.1)) ⟨k.2, rfl⟩ ⟨l.2, (Prod.ext hc hb).symm⟩)
    subst h1
    obtain rfl : k = l := Subtype.ext h2
    rfl
  have hs : blockSide ε F η l = ((blockSide ε F ξ k).1, !(blockSide ε F ξ k).2) :=
    Prod.ext hc.symm (Bool.eq_not.2 (Ne.symm hb))
  have ek := sideKey_blockSide ε F hK k.2
  have el := sideKey_blockSide ε F hK l.2
  rw [hs] at el
  rcases sideKey_cases ε F (blockSide ε F ξ k) with hx | ⟨v, y, hx, -⟩
  · rw [hx] at ek
    rcases sideKey_cases ε F ((blockSide ε F ξ k).1, !(blockSide ε F ξ k).2) with hy |
      ⟨v, y, hy, -⟩
    · rw [hy] at el
      have hv : blockVertex ε F η = blockVertex ε F ξ := by
        have e₁ := blockVertex_eq ε F (c := (blockSide ε F ξ k).1) (b := (blockSide ε F ξ k).2)
          k.2 ek.symm
        exact (blockVertex_eq ε F l.2 el.symm).trans e₁.symm
      have key : ∀ v (hv : blockVertex ε F η = v),
          (Q (blockVertex ε F η) ⟨η, rfl⟩).nodePart l = (Q v ⟨η, hv⟩).nodePart l := by
        rintro v rfl
        rfl
      rw [key _ hv]
      exact (h ξ).nodePart_eq ⟨ξ, rfl⟩ ⟨η, hv⟩ k l _ _ ek.symm el.symm
    · have := sideKey_other ε F hy
      simp only [Bool.not_not] at this
      rw [hx] at this
      simp at this
  · rw [hx] at ek
    rw [sideKey_other ε F hx] at el
    obtain rfl := fst_eq_blockVertex ε F k.2 ek.symm
    obtain rfl := fst_eq_blockVertex ε F l.2 el.symm
    rw [(h ξ).node_edge ⟨ξ, rfl⟩ k _ ek.symm, (h η).node_edge ⟨η, rfl⟩ l _ el.symm,
      Finset.pair_comm]

end Canon.ShadowRow

end
