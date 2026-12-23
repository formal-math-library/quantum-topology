import Canon.CobordismSingularities.Proofs.Looping.Geometry.BoundaryThickening
import Canon.CobordismSingularities.Proofs.Looping.SuspensionTower
import Canon.CobordismSingularities.Test.Proofs.Assembly

/-!
# The iterated suspension of the bordisms with free boundary

The bordisms of the end of the half-interval of dimension `m + 1` are, by forgetting the stratum,
bordisms with free boundary with exact collar and supported boundary.  Thickening one looped
direction at a time maps their iterated suspensions to those in `m + 1 + i` directions.

## Main definitions

* `CobordismSingularities.Looping.halfEndDatum m`: the datum of the end of the half-interval.
* `CobordismSingularities.Looping.halfEndSource m`: forgetting the stratum, into the source.
* `CobordismSingularities.Looping.sourceTower m i`: the maps out of the iterated suspensions.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local
open CobordismSingularities.Collar (sourceSub)
open CobordismSingularities.Test (forgetStratum isPointLink_halfIntervalEnd uniqueLabelZero
  uniqueLabelOne isWeakEquivalence_forgetStratum isCollared_forgetTuple
  isWallSupported_forgetTuple)

noncomputable section

namespace CobordismSingularities.Looping

variable (m : ℕ)

/-- The datum of the end of the half-interval, as one of length `1`. -/
abbrev halfEndDatum : SingularityDatum (m + 1) 1 := (halfIntervalEnd m).datum

/-- It has one label in codimension zero. -/
instance uniqueHalfEndZero : Unique ((halfEndDatum m).toShape.Label 0) :=
  uniqueLabelZero (halfIntervalEnd m)

/-- It has one label in codimension one. -/
instance uniqueHalfEndOne : Unique ((halfEndDatum m).toShape.Label (0 : Fin 1).succ) :=
  uniqueLabelOne (halfIntervalEnd m)

/-- The forgotten tuples have exact collar and supported boundary. -/
theorem mem_sourceSub_forgetStratum {U : Index (m + 1)} {L : SimplexCategoryᵒᵖ}
    (p : ((Functor.uncurry.obj (halfEndDatum m).bord).obj U).obj L) :
    (sourceSub m (m + 1)).Mem (((Functor.uncurry.map (forgetStratum
      (X := (halfEndDatum m).toShape) (isPointLink_halfIntervalEnd m))).app U).app L p) :=
  ⟨fun β => isCollared_forgetTuple (isPointLink_halfIntervalEnd m) p β,
    fun β => isWallSupported_forgetTuple (isPointLink_halfIntervalEnd m) p β⟩

/-- Forgetting the stratum, from the bordisms of the end of the half-interval to the bordisms
with exact collar and supported boundary. -/
def halfEndSource :
    Functor.uncurry.obj (halfEndDatum m).bord ⟶ (sourceSub m (m + 1)).toDiagram :=
  Sub.lift (Functor.uncurry.map (forgetStratum (X := (halfEndDatum m).toShape)
    (isPointLink_halfIntervalEnd m))) (sourceSub m (m + 1))
    fun p => mem_sourceSub_forgetStratum m p

/-- **The maps out of the iterated suspensions** to the bordisms with exact collar and supported
boundary. -/
def sourceTower (i : ℕ) :
    (iterSusp i).obj (Functor.uncurry.obj (halfEndDatum m).bord) ⟶
      (sourceSub m (m + 1 + i)).toDiagram :=
  match i with
  | 0 => halfEndSource m
  | i + 1 => (arrowSusp (m + 1 + i)).map (sourceTower i) ≫ suspSource m (m + 1 + i)

end CobordismSingularities.Looping
