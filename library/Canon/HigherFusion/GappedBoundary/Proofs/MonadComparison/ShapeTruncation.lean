import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Reindex
import Canon.HigherFusion.GappedBoundary.FusionTensorCocomplete
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CellIndex
import Canon.TangleGeneral.Targets.Proofs.Adjunction

/-!
# Maps out of shapes of modules and their truncations

The walking monad with three indices is constant in the last one, so two strict maps out of it
whose truncations to two indices are homotopic are homotopic.

## Main results

* `HigherFusion.π₀_mk_eq_of_truncation`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

/-- Two transformations out of a diagram read along a right adjoint are homotopic when their
restrictions along the left adjoint are. -/
theorem π₀_mk_eq_of_whiskerLeft {D E : Type} [SmallCategory D] [SmallCategory E] {L : E ⥤ D}
    {R : D ⥤ E} (adj : L ⊣ R) {F : E ⥤ SSet.{0}} {G : D ⥤ SSet.{0}} {m m' : R ⋙ F ⟶ G}
    (h : SSet.π₀.mk (coherentNat.ofNatTrans (Functor.whiskerLeft L m)) =
      SSet.π₀.mk (coherentNat.ofNatTrans (Functor.whiskerLeft L m'))) :
    SSet.π₀.mk (coherentNat.ofNatTrans m) = SSet.π₀.mk (coherentNat.ofNatTrans m') := by
  refine (TangleGeneral.isWeakEquivalence_transpose adj F G).bijective_mapπ₀.1 ?_
  have h' := congrArg (SSet.mapπ₀ (coherentNat.precomp
    (Functor.whiskerRight adj.unit F) (L ⋙ G))) h
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h'
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact h'

variable {S : Set (Fin 3)} {X : NUpleSimplicialSpace.{0} 3}

/-- **The truncation reflects homotopy** of maps out of a shape of modules. -/
theorem π₀_mk_eq_of_truncation {m m' : moduleSubShape S ⟶ X}
    (h : SSet.π₀.mk (coherentNat.ofNatTrans ((truncation 2 1).map m)) =
      SSet.π₀.mk (coherentNat.ofNatTrans ((truncation 2 1).map m'))) :
    SSet.π₀.mk (coherentNat.ofNatTrans m) = SSet.π₀.mk (coherentNat.ofNatTrans m') :=
  π₀_mk_eq_of_whiskerLeft (CobordismLow.Slices.initAppendAdjunction 2).op
    (F := moduleCells₂ S ⋙ discrete) h

end HigherFusion
