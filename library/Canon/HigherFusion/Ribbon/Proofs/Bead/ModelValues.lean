import Canon.HigherFusion.Ribbon.Proofs.Bead.StrandChains
import Canon.HigherFusion.Ribbon.Proofs.Bead.StrandLevels
import Canon.HigherFusion.Ribbon.Proofs.Bead.UprightTurn
import Canon.HigherFusion.Ribbon.Proofs.BeadMotions
import Canon.TangleGeneral.Local.Proofs.CellPushout
import Canon.TangleGeneral.Local.Proofs.Faces
import Canon.TangleGeneral.Local.Proofs.Replacement

/-!
# The values of the tangles with beads

Into a triple Segal space the tangles with beads have the transformations of those that are
upright at their beads, hence of the union of those without beads and the upright ones, hence,
when the upright ones without beads see all those without beads, of the upright ones, of the
vertical ones and of the configurations coloured by chains of zones.  So a level is the space of
values at a vertical tangle with the chains of the standard strands.

## Main definitions

* `HigherFusion.Bead.verticalInBeadModel S c`: vertical families among all families with beads.

## Main results

* `HigherFusion.Bead.isWeakEquivalence_precomp_le_union_right`: gluing along a common part.
* `HigherFusion.Bead.isWeakEquivalence_precomp_verticalInBeadModel`
* `HigherFusion.Bead.isWeakEquivalence_evalAt_beadModel_of_colourEdge`: the values at a vertex.
-/

open CategoryTheory Simplicial Opposite HigherCat
open TangleGeneral.Local (Sub Diagram)

noncomputable section

namespace HigherFusion.Bead

/-- Where the common part of two subdiagrams sees the first as an equivalence, the second sees
their union as one. -/
theorem isWeakEquivalence_precomp_le_union_right {N : ℕ} {F : Diagram N} {s t : Sub F}
    {Y : NUpleSimplicialSpace.{0} N} (hK : ∀ d, SSet.KanComplex (Y.obj d))
    (h : IsWeakEquivalence (coherentNat.precomp (Sub.homOfLE (Sub.inter_le_left s t)) Y)) :
    IsWeakEquivalence (coherentNat.precomp (Sub.homOfLE (Sub.le_union_right s t)) Y) := by
  have := Bridge.kanComplex_coherentNat s.toDiagram hK
  have := Bridge.kanComplex_coherentNat (Sub.inter s t).toDiagram hK
  have := Bridge.fibration_precomp (Sub.homOfLE (Sub.inter_le_right s t)) hK
  exact (Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_isPullback
    ((Bridge.isWeakEquivalence_iff _).2 h)
    (TangleGeneral.Local.isPullback_coherentNat_precomp (Sub.isPushout_union
      (Sub.inter_le_left s t) (Sub.inter_le_right s t) fun _ hs ht ↦ ⟨hs, ht⟩) Y).flip)

variable (S : Type) [TopologicalSpace S] (c : ℕ)

/-- The vertical families among all families with beads. -/
def verticalInBeadModel : (verticalSub S c).toDiagram ⟶ (beadModel S c).diagram :=
  (Sub.homOfLE (verticalSub_le_uprightSub S c) ≫
    Sub.homOfLE (Sub.le_union_right (unbeadedSub S c) (uprightSub S c))) ≫
      (Sub.union (unbeadedSub S c) (uprightSub S c)).ι ≫ uprightBeadModelι S c

variable {Y : NUpleSimplicialSpace.{0} 3} (hY : IsNFoldSegal Y)

include hY

/-- **Vertical families see all families with beads**, when the upright ones without beads see
all those without beads. -/
theorem isWeakEquivalence_precomp_verticalInBeadModel
    (hAB : IsWeakEquivalence (coherentNat.precomp
      (Sub.homOfLE (Sub.inter_le_left (unbeadedSub S c) (uprightSub S c))) Y)) :
    IsWeakEquivalence (coherentNat.precomp (verticalInBeadModel S c) Y) := by
  have hK : ∀ L, SSet.KanComplex (Y.obj L) := fun L ↦ hY.1.kanComplex_obj 0 L.unop
  simp only [verticalInBeadModel, coherentNat.precomp_comp]
  exact ((Bridge.isWeakEquivalence_precomp (isWeakEquivalence_uprightBeadModelι S c) hK).comp
    ((isLocal_union_unbeadedSub_uprightSub S c).isWeakEquivalence_coherentNat_precomp hY.1
      hK)).comp
    ((isWeakEquivalence_precomp_le_union_right hK hAB).comp
      (Bridge.isWeakEquivalence_precomp (isWeakEquivalence_verticalSub_le_uprightSub S c) hK))

/-- **The levels as values of the tangles with beads**: evaluation at a vertical tangle whose
chains are in the components of the standard strands. -/
theorem isWeakEquivalence_evalAt_beadModel_of_colourEdge (hc : IsJConnected 1 Y)
    (k : Fin (2 + 1) → SimplexCategory)
    (hAB : IsWeakEquivalence (coherentNat.precomp (Sub.homOfLE (Sub.inter_le_left
      (unbeadedSub (Fin (k 0).len × Fin (k 1).len) (k 2).len)
      (uprightSub (Fin (k 0).len × Fin (k 1).len) (k 2).len))) Y))
    (x : ((verticalSub (Fin (k 0).len × Fin (k 1).len) (k 2).len).toDiagram.obj (op k)) _⦋0⦌)
    (hx : ∀ s, SSet.π₀.mk (((chainColoured _ (k 2).len).map (colourEdge k s).op).app _
        (((toChains _ (k 2).len).app (op k)).app _ x)) =
      SSet.π₀.mk (strandPoint _ (k 2).len s)) :
    IsWeakEquivalence (coherentNat.evalAt (F := (beadModel _ _).diagram) (G := Y) (op k)
      (((verticalInBeadModel _ _).app (op k)).app _ x)) := by
  have hK : ∀ L, SSet.KanComplex (Y.obj L) := fun L ↦ hY.1.kanComplex_obj 0 L.unop
  rw [← coherentNat.precomp_evalAt]
  refine (isWeakEquivalence_precomp_verticalInBeadModel _ _ hY hAB).comp ?_
  have h := isWeakEquivalence_evalAt_of_colourEdge hY hc k _ hx
  rw [← coherentNat.precomp_evalAt] at h
  exact (Bridge.isWeakEquivalence_precomp (isWeakEquivalence_toChains _ _) hK).of_comp_left h

end HigherFusion.Bead

end
