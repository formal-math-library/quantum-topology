/-
Rank one sutured Khovanov homology detects braids: proof.
-/
import Canon.Khovanov.TangleHomology.Statements
import Canon.Lemmas.FurtherTheory.TangleClosure.OrientedExists
import Canon.Lemmas.FurtherTheory.TangleClosure.Pieces
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Proofs.CanCollar
import Canon.Lemmas.FurtherTheory.GrigsbyNi.Proofs.Surfaces

/-!
# Rank one sutured Khovanov homology detects braids: proof

A tangle of rank one has twisted closures with small Seifert surfaces for both directions of the
axis; these cut its exterior into product layers, so the tangle is a braid.

## Main results

* `KhovanovB.exists_braid_isotopicRelBoundary_of_finrank_tangleSKh_eq_one_proved`: the proof.
-/

open Set

namespace KhovanovB

open Knot

/-- **A tangle with rank-one sutured Khovanov homology is a braid.**

Route: Grigsby and Ni's parity lemma (`FloerLinks.GrigsbyNi.eq_zero_of_finrank_tangleSKh_eq_one`)
leaves a string link, whose rank is one over `ℚ` too
(`FloerLinks.GrigsbyNi.finrank_tangleSKh_rat_eq_one`). Departure from there: the spectral
sequence to sutured Floer homology of the double branched cover, the equivariant sphere theorem for
its irreducibility, product detection, the Meeks–Scott theorem, the connected sum lemma and unknot
detection are not used. Instead the extreme slice of rational grid homology of the twisted closures
with the axis has one class (`FloerLinks.GrigsbyNi.Braided.hasOneMarkClass_of_topDim_eq_one`),
which bounds their double gradings; layered presentations turn the bounds into surfaces
(`FloerLinks.GrigsbyNi.exists_exterior_of_starts`) and back
(`FloerLinks.GrigsbyNi.doubleGrading_le_of_eulerBound`), so two opposite twists have small
surfaces. Their pair stacks product layers about the strands, which straightens them
(`FloerLinks.GrigsbyNi.exists_braid_of_layerStack`); the assembly is
`FurtherTheory.GrigsbyNi.braidDetection_of_collared`, with the collars of
`FurtherTheory.GrigsbyNi.canBeCollared_closed` and over the quickly evaluated tables of stars
(`FurtherTheory.GrigsbyNi.Star.table_eq_true`, `FurtherTheory.GrigsbyNi.Star.fanTable_eq_true`). -/
theorem exists_braid_isotopicRelBoundary_of_finrank_tangleSKh_eq_one_proved {n c : ℕ}
    (T : BalancedTangle n c) (hT : T.IsUpwardOriented) (hP : T.HasMatchedEnds) :
    (∃ (A : Diagram.AnnularPD) (o : A.toPD.Orientation), T.IsOrientedClosureDiagram A o) ∧
      ∀ (A : Diagram.AnnularPD) (o : A.toPD.Orientation) (hA : T.IsOrientedClosureDiagram A o),
        Module.finrank (ZMod 2) ↥(⨆ p : ℤ × ℤ, tangleSKhPiece (ZMod 2) T hA p.1 p.2) = 1 →
          ∃ B : BalancedTangle n c, B.IsBraid ∧ T.IsotopicRelBoundary B :=
  ⟨FurtherTheory.TangleClosure.exists_isOrientedClosureDiagram hT hP, fun A o hA h =>
    (FurtherTheory.GrigsbyNi.braidDetection_of_collared
      FurtherTheory.GrigsbyNi.canBeCollared_closed T hT hP).2 A
      (FurtherTheory.TangleClosure.isClosureDiagram_of_oriented hA)
      (by rwa [FurtherTheory.TangleClosure.iSup_tangleSKhPiece_eq] at h)⟩

end KhovanovB
