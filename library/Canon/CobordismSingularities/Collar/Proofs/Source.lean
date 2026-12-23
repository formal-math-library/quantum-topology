import Canon.CobordismSingularities.Collar.Proofs.EmptyWall
import Canon.CobordismSingularities.Proofs.Assembly.ModelCells
import Canon.CobordismSingularities.Test.Proofs.Deformations

/-!
# The source of the collar square

The products with links are defined on the bordisms with free boundary with an exact collar; the
source asks that the boundary be supported as well.  The bordisms of the source are, at every
index, weakly equivalent to all bordisms with free boundary, the inclusion of the framed bordisms
lands in them, and a cell that lies in them gives a map out of its pointed cell into them which a
target sees as an equivalence exactly when it so sees the map into all bordisms.

## Main definitions

* `CobordismSingularities.Collar.sourceSub n d`: exact collar and supported boundary.
* `CobordismSingularities.Collar.toSource n d`: the inclusion of the framed bordisms.
* `CobordismSingularities.Collar.sourceCell`: the map out of the pointed arrow given by an arrow
  lying in the source.

## Main results

* `CobordismSingularities.Collar.isLocal_sourceSub_ι`: the two conditions cost nothing.
* `CobordismSingularities.Collar.isEquivFor_sourceCell`, `targetCells_sourceCell`: lifted arrows
  and the square with their targets.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local CobordismProgram.Retract
open CobordismSingularities.Test (bdryDiagram collaredSub supportedSub)

noncomputable section

namespace CobordismSingularities.Collar

variable (n d : ℕ)

/-- The bordisms with free boundary with an exact collar and a supported boundary. -/
def sourceSub : Sub (bdryDiagram n d) :=
  Sub.inter (collaredSub n d) (supportedSub n d)

variable {n d}

/-- The included framed bordisms have exact collars and, having no boundary, supported ones. -/
theorem mem_sourceSub_inclusion {U : Index d} {L : SimplexCategoryᵒᵖ}
    (p : ((Functor.uncurry.obj (PBordFrGamma (n + 1) d)).obj U).obj L) :
    (sourceSub n d).Mem
      (((Functor.uncurry.map (PBordFrBdryGamma.inclusion n d)).app U).app L p) :=
  ⟨mem_collaredSub_inclusion n d p, fun _ _ hz h0 => by
    obtain ⟨y, -, rfl⟩ := hz
    exact absurd h0 (one_ne_zero : (1 : ℝ) ≠ 0)⟩

variable (n d)

/-- The inclusion of the framed bordisms into the bordisms with exact collar and supported
boundary. -/
def toSource :
    Functor.uncurry.obj (PBordFrGamma (n + 1) d) ⟶ (sourceSub n d).toDiagram :=
  Sub.lift (Functor.uncurry.map (PBordFrBdryGamma.inclusion n d)) (sourceSub n d)
    fun p => mem_sourceSub_inclusion p

/-- It is the inclusion. -/
theorem toSource_ι : toSource n d ≫ (sourceSub n d).ι =
    Functor.uncurry.map (PBordFrBdryGamma.inclusion n d) :=
  rfl

/-- An exact collar and a supported boundary cost nothing at any index. -/
theorem isWeakEquivalence_sourceSub_ι (a : Index d) :
    IsWeakEquivalence ((sourceSub n d).ι.app a) :=
  Test.isWeakEquivalence_collaredSupported_ι n d a

/-- The inclusion in all bordisms with free boundary is local. -/
theorem isLocal_sourceSub_ι : IsLocal (sourceSub n d).ι :=
  isLocal_of_levelwise (isWeakEquivalence_sourceSub_ι n d)

/-- A target sees the inclusion in all bordisms with free boundary as an equivalence. -/
theorem isEquivFor_sourceSub_ι {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d} (hC : IsTarget C) :
    IsEquivFor C (sourceSub n d).ι :=
  IsEquivFor.of_isLocal (isLocal_sourceSub_ι n d) hC

variable {n d}

section Cells

variable {i : Fin d}
  {q : (((PBordFrBdryGamma n d).obj (1 : ℕ)).obj (op (morphismIndex d (i.val + 1)))) _⦋0⦌}
  (hq : (UnitPart.outOfUnit i (morphismIndex d (i.val + 1))).IsTrivialOn q)
  (hqS : (sourceSub n d).Mem (d := topIndex (morphismIndex d (i.val + 1))) (l := op ⦋0⦌) q)

/-- An arrow out of the unit lying in the source, as the map out of its pointed cell into it. -/
abbrev sourceCell :
    pointedCellDiagram.{0} (UnitPart.outOfUnit i (morphismIndex d (i.val + 1))) ⟶
      (sourceSub n d).toDiagram :=
  (UnitPart.outOfUnit i (morphismIndex d (i.val + 1))).cellHom
    (UnitPart.subVertex (sourceSub n d) (UnitPart.trivialVertex hq) hqS).1
    (UnitPart.subVertex (sourceSub n d) (UnitPart.trivialVertex hq) hqS).2

/-- An arrow out of the unit in the source which a target sees as an equivalence in all bordisms
with free boundary is one in the source. -/
theorem isEquivFor_sourceCell {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} d} (hC : IsTarget C)
    (h : IsEquivFor C ((UnitPart.outOfUnit i (morphismIndex d (i.val + 1))).cellNat q hq)) :
    IsEquivFor C (sourceCell hq hqS) :=
  UnitPart.isEquivFor_cellHom_subVertex_of_cellNat (isEquivFor_sourceSub_ι n d hC) hqS h

/-- **The square of the source**: the target of a lifted arrow is its end among the framed
bordisms. -/
theorem targetCells_sourceCell
    {e : (((PBordFrGamma (n + 1) d).obj (1 : ℕ)).obj (op (morphismIndex d i.val))) _⦋0⦌}
    (he : (UnitPart.looped i.val (morphismIndex d i.val)).IsTrivialOn e)
    (h : targetCells i ≫ (UnitPart.outOfUnit i (morphismIndex d (i.val + 1))).cellNat q hq =
      (UnitPart.looped i.val (morphismIndex d i.val)).cellNat e he ≫
        Functor.uncurry.map (PBordFrBdryGamma.inclusion n d)) :
    targetCells i ≫ sourceCell hq hqS =
      (UnitPart.looped i.val (morphismIndex d i.val)).cellNat e he ≫ toSource n d := by
  rw [← cancel_mono (sourceSub n d).ι, Category.assoc, Category.assoc, toSource_ι,
    UnitPart.cellHom_subVertex_trivialVertex_ι, h]

end Cells

end CobordismSingularities.Collar
