import Canon.Lemmas.DerivedGeometry.NegatedSheaves.LoopAction
import Canon.Lemmas.DerivedGeometry.StableSheaves.Colimits

/-!
# Colimits of quasi-coherent sheaves over a field of characteristic zero

Over a field of characteristic zero the small colimits of quasi-coherent sheaves on any prestack
are computed point by point.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.3, 1.2.

## Main results

* `DerivedGeometry.Prestack.preservesSmallColimits_underlyingEvaluation`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] (Z : Prestack k)

/-- The evaluations of quasi-coherent sheaves preserve small colimits. -/
theorem preservesSmallColimits_underlyingEvaluation (y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) :
    SSet.PreservesSmallColimits.{u} (underlyingEvaluation Z y) := by
  have := (StableSheaves.isStableCategory_qcoh Z).quasicategory
  have := (StableSheaves.isStableCategory_underlying
    ((dgPoints.algebra Z).app _ y)).quasicategory
  exact (preservesSmallColimits_iff _).2 fun K hK d x hd =>
    ((StableSheaves.exists_colimits_qcoh Z).2 hK hd.1).1 hd y

end DerivedGeometry.Prestack
