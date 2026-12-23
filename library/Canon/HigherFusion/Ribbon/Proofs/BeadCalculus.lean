import Canon.HigherCat.HomotopyRightKan.Witnesses.Criterion
import Canon.HigherFusion.Ribbon.Calculus
import Canon.HigherFusion.Ribbon.Proofs.Bead.ModelValues
import Canon.HigherFusion.Ribbon.Proofs.Bead.StrandTranslation
import Canon.HigherFusion.Ribbon.Proofs.Bead.UnbeadedPoints
import Canon.HigherFusion.Ribbon.Proofs.BeadIdentityChains
import Canon.Lemmas.HigherCat.TargetInvariance

/-!
# Rigid braided categories carry the graphical calculus

A 2-monoidal complete triple Segal space with adjoints has the calculus at each standard cell: the
tangle with beads of the identity picture consists of the standard strands, so evaluation there is
a weak equivalence.  So it has the calculus at all cells, hence a graphical calculus, and every
ribbon category over it is complete.

## Main results

* `HigherFusion.hasCalculusAt_of_isKMonoidal`
* `HigherFusion.nonempty_graphicalCalculus_of_isKMonoidal`
* `HigherFusion.RotatedPictureExtension.isFixedPoint_of_isKMonoidal`
-/

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {Y : NUpleSimplicialSpace.{0} 3}

/-- **The calculus holds at every cell** of a 2-monoidal complete triple Segal space with
adjoints. -/
theorem hasCalculusAt_of_isKMonoidal (hY : IsKMonoidal 2 0 Y) (ha : HasAdjoints Y) (J : BoxCell) :
    HasCalculusAt Y J := by
  have hK : ∀ k, SSet.KanComplex (Y.obj k) := fun k => hY.1.1.kanComplex_level k
  refine hasCalculusAt_of_standard hK (fun len => ?_) J
  obtain ⟨x, hxv, hx⟩ := exists_vertical_identityBeads len
  refine hasCalculusAt_standard_of_beadModel hK ?_
  refine (congrArg (fun v => IsWeakEquivalence (coherentNat.evalAt
    (F := (Bead.beadModel (GapColour len) (len 2)).diagram) (G := Y)
    (op fun i => ⦋len i⦌) v)) hxv).mp ?_
  exact Bead.isWeakEquivalence_evalAt_beadModel_of_colourEdge hY.1.1 (hY.2 1 rfl)
    (fun i => ⦋len i⦌) (Bead.isWeakEquivalence_precomp_inter_uprightSub _ _ hY ha) x fun σ =>
      Bead.π₀_mk_eq_strandPoint _ _ σ _ (gapCentre σ) (fun a => (hx σ a).1)
        (fun a => (hx σ a).2.1) (fun a => (hx σ a).2.2.1) fun a => (hx σ a).2.2.2

/-- **A 2-monoidal complete triple Segal space with adjoints has a graphical calculus.** -/
theorem nonempty_graphicalCalculus_of_isKMonoidal (hY : IsKMonoidal 2 0 Y) (ha : HasAdjoints Y) :
    Nonempty (FramedPictureKanExtension Y) := by
  obtain ⟨G, hG, c, hc, hP⟩ := exists_framedExtension_of_cells
    (fun k => hY.1.1.kanComplex_level k) fun J => hasCalculusAt_of_isKMonoidal hY ha J.unop
  exact ⟨⟨G, hG, c, hc, (isHomotopyRightKanExtension_id_iff hG).2 fun K => hP _⟩⟩

/-- **A ribbon category over a 2-monoidal complete triple Segal space with adjoints is
complete.** -/
theorem RotatedPictureExtension.isFixedPoint_of_isKMonoidal (C : RotatedPictureExtension)
    (hY : IsKMonoidal 2 0 C.Y) (ha : HasAdjoints C.Y) : C.IsFixedPoint :=
  C.isFixedPoint_of_cells hY ha fun J => hasCalculusAt_of_isKMonoidal hY ha J.unop

end HigherFusion

end
