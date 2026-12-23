/-
The figures of the blocks of a row and the untwisting at their fingers.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.BlockFigure.Basic
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Chain.BlockTree
import Canon.Bridge.Proofs.ShadowStateSum.PlanarBlock.FaceTurns
import Canon.Bridge.Proofs.ShadowStateSum.Rows.Planar

/-!
# The figure of a block of a row

The figure of a block is that of its planar pattern, with the used fingers as nodes and the used
arcs as bands.  A twist at a finger is undone by an isotopy of the boundary of the cone that turns
the slots rigidly: after it the coordinates are those of a planar node, the halves kept or
exchanged.

## Main definitions

* `Canon.ShadowRow.rowFigure`: the figure.
* `Canon.CraneYetter.IsUntwist`: a map of nodes with the isotopy that undoes a twist.

## Main results

* `Canon.ShadowRow.ends_rowFigure`: the ends of its bands;
* `Canon.ShadowRow.isClosed_free_rowFigure`: its free part is closed;
* `Canon.CraneYetter.isUntwist_id`: without a twist nothing is turned.
-/

open Set Metric

noncomputable section

namespace Canon.CraneYetter

/-- The map `g` of nodes and the isotopy `H` undo the twist `τ` of the slots `S` by the permutation
`π`: turned by the end of `H`, the coordinates of a half become those of the half `xor b swap` over
the image.  Each slot turns rigidly, by the half turns `turns` at the end. -/
structure IsUntwist (τ : ℂ × ℝ → ℂ × ℝ) (S : Finset (Fin 4)) (π : Equiv.Perm (Fin 4)) (swap : Bool)
    (turns : Fin 4 → ℤ) (g : ℝ × ℝ → ℝ × ℝ) (H H' : ℝ → ℂ × ℝ → ℂ × ℝ) : Prop where
  continuousOn_node : ContinuousOn g (nodePatch S)
  bijOn_node : BijOn g (nodePatch S) (nodePatch (S.image π))
  coord : ∀ b, ∀ p ∈ nodePatch S, H 1 (τ (usedNodeCoord S b p)) =
    usedNodeCoord (S.image π) (xor b swap) (g p)
  mapsTo : ∀ t, MapsTo (H t) (coneBoundaryModel false) (coneBoundaryModel false)
  mapsTo_inv : ∀ t, MapsTo (H' t) (coneBoundaryModel false) (coneBoundaryModel false)
  leftInvOn : ∀ t, LeftInvOn (H' t) (H t) (coneBoundaryModel false)
  rightInvOn : ∀ t, LeftInvOn (H t) (H' t) (coneBoundaryModel false)
  continuousOn : ContinuousOn (fun p : ℝ × ℂ × ℝ => H p.1 p.2) (univ ×ˢ coneBoundaryModel false)
  continuousOn_inv :
    ContinuousOn (fun p : ℝ × ℂ × ℝ => H' p.1 p.2) (univ ×ˢ coneBoundaryModel false)
  zero : ∀ x ∈ coneBoundaryModel false, H 0 x = x
  keeps : ∀ m ∈ S, ∀ t, KeepsSlot (H t) (π m) ∧ KeepsSlot (H' t) (π m)
  rigid : ∀ m ∈ S, ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = 0 ∧ φ 1 = Real.pi * turns m ∧
    ∀ t, ∀ e : ℂ, ‖e‖ = 1 →
      slotTurn (H t) (π m) false e = Complex.exp ((φ t : ℂ) * Complex.I) * e
  turns_parity : ∀ m ∈ S, (Odd (turns m) ↔ swap = true)

/-- Without a twist nothing is turned. -/
theorem isUntwist_id (S : Finset (Fin 4)) :
    IsUntwist id S 1 false 0 id (fun _ => id) fun _ => id := by
  have hS : S.image (1 : Equiv.Perm (Fin 4)) = S := by simp
  refine ⟨continuousOn_id, by rw [hS]; exact bijOn_id _, fun b p _ => by simp,
    fun _ => mapsTo_id _, fun _ => mapsTo_id _, fun _ => leftInvOn_id _, fun _ => leftInvOn_id _,
    continuous_snd.continuousOn, continuous_snd.continuousOn, fun _ _ => rfl,
    fun m _ t => ⟨fun e he => ⟨e, he, fun h => h, rfl⟩, fun e he => ⟨e, he, fun h => h, rfl⟩⟩,
    fun m _ => ⟨fun _ => 0, continuous_const, rfl, by simp, fun t e he => ?_⟩, by simp⟩
  simp [slotTurn_id _ _ he.le]

end Canon.CraneYetter

namespace Canon.ShadowRow

open Geometry Geometry.SimplicialComplex CraneYetter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]
  (ξ : RowBlock ε F)

/-- **The figure of a block**: that of its planar pattern. -/
def rowFigure : RibbonFigure TwoSphere (BlockNode ε F ξ) (BlockBand ε F ξ) :=
  (blockFigure (fun _ hj => endAt_planarPattern_mem ε F ξ hj)
    (hasPlanarShadows_planarPattern ε F ξ)).relabel (Equiv.refl _)
      (Equiv.subtypeEquivRight fun _ => (mem_blockArcSet ε F ξ).symm)

/-- The ends of the bands are those of the arcs of the block. -/
theorem ends_rowFigure : (rowFigure ε F ξ).ends = bandEnd ε F ξ :=
  funext₂ fun j e => Subtype.ext (endAt_planarPattern ε F ξ j e).1.symm

/-- The chart of a node. -/
theorem node_rowFigure (k : BlockNode ε F ξ) (z : ℂ) :
    (rowFigure ε F ξ).node k z =
      planeToSphere (fingerPlace k (nodeChart (planarSlots ε F ξ k) z)) :=
  rfl

/-- The chart of a band. -/
theorem band_rowFigure (j : BlockBand ε F ξ) (p : ℝ × ℝ) :
    (rowFigure ε F ξ).band j p =
      planeToSphere (rimPoint (planarPattern ε F ξ).arcs j (rimParam p)) :=
  rfl

/-- The free part is closed. -/
theorem isClosed_free_rowFigure : IsClosed (rowFigure ε F ξ).free := by
  rw [rowFigure, RibbonFigure.free_relabel]
  exact isClosed_free_blockFigure _ _

/-- No band has both ends at one node. -/
theorem ends_ne_rowFigure (j : BlockBand ε F ξ) :
    (rowFigure ε F ξ).ends j false ≠ (rowFigure ε F ξ).ends j true := by
  rw [ends_rowFigure]
  exact bandEnd_not_ne ε F ξ j true

end Canon.ShadowRow

end
