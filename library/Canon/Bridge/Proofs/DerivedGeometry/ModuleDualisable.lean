import Canon.Bridge.Proofs.DerivedGeometry.ModuleColimits
import Canon.Bridge.Proofs.DerivedGeometry.ModuleStable
import Canon.DerivedGeometry.DG.Perfect
import Canon.Lemmas.DerivedGeometry.DGModule.DualisablePerfect
import Canon.Lemmas.DerivedGeometry.DGModule.SemifreeDualPair
import Canon.Lemmas.InfinityCat.Operators.Retract
import Canon.Lemmas.InfinityCat.Stable.IdempotentCompleteStable

/-!
# Dualisable modules over a semifree algebra

The modules over a semifree algebra in characteristic zero are stable with small colimits, so
their idempotents split, and a semifree module is dualisable exactly when it is a retract up to
homotopy of a finite one.

See more: Lurie, *Higher algebra*, Proposition 7.2.4.4.

## Main results

* `DerivedGeometry.isIdempotentComplete_moduleCategory`: split idempotents.
* `DerivedGeometry.isDualisable_iff_isRetractOfFinite`: the dualisable modules.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k]

/-- Idempotents split in the homotopy category of modules. -/
theorem isIdempotentComplete_moduleCategory (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    IsIdempotentComplete ((truncation 2).obj (moduleCategory R)).HomotopyCategory :=
  isIdempotentComplete_of_stable.{u, u + 1} (C := moduleCategory R) (isStableCategory_moduleCategory R)
    (moduleCategory_exists_isColimitCocone R)

variable {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A retract up to homotopy of a finite semifree module is dualisable. -/
theorem SemifreeModule.IsRetractOfFinite.isDualisable {Q : SemifreeModule R.1.obj}
    (hQ : Q.IsRetractOfFinite) : IsDualisable (modProj (algebraVertex R)) (moduleObject R Q) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  obtain ⟨P, hP, i, hi, r, hr, hir⟩ := hQ
  have : IsIdempotentComplete ((truncation 2).obj
      (underlying (modTensorCategory R).proj : SSet.{u + 1})).HomotopyCategory :=
    isIdempotentComplete_moduleCategory R
  refine Operators.isDualisable_of_retract (C := modTensorCategory R) (b := moduleObject R P)
    { i := Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) ⟨i, hi⟩).toTruncated
      r := Truncated.HomotopyCategory.homMk (chainMapEdge (R := R) ⟨r, hr⟩).toTruncated
      retract := ?_ } (isDualisable_of_finite P)
  refine (homMk_chainMapEdge_comp _ _).trans ?_
  refine Eq.trans (homMk_chainMapEdge_eq_iff.2 (Eq.symm ?_)) homMk_chainMapEdge_id
  exact QuotientAddGroup.eq_iff_sub_mem.2 hir

/-- **A semifree module is dualisable exactly when it is a retract of a finite one.** -/
theorem isDualisable_iff_isRetractOfFinite (Q : SemifreeModule R.1.obj) :
    IsDualisable (modProj (algebraVertex R)) (moduleObject R Q) ↔ Q.IsRetractOfFinite :=
  letI : Algebra ℚ k := DivisionRing.toRatAlgebra
  ⟨isRetractOfFinite_of_isDualisable Q, SemifreeModule.IsRetractOfFinite.isDualisable⟩

end DerivedGeometry
