import Canon.CobordismProgram.FreeBoundary
import Canon.CobordismProgram.Retract.Proofs.Formal.Empty
import Canon.CobordismProgram.Retract.Proofs.Formal.UnitSource

/-!
# Evaluation at the half-interval from its collapsed map

A map out of the arrow with collapsed source into the bordisms with free boundary, the empty ones
collapsed, which is the half-interval on the arrow and the point on the point, is an equivalence
only if evaluation at the half-interval is one.

## Main results

* `CobordismProgram.Retract.isWeakEquivalence_evalHalfInterval_of_isEquivFor`
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord CobordismLow CobordismLow.Local

noncomputable section

namespace CobordismProgram.Retract

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- The empty end of the half-interval is empty. -/
theorem mem_emptySub_halfIntervalEmptyEnd (n : ℕ) :
    (emptySub n).Mem (d := pointIndex (n + 1)) (l := op ⦋0⦌) (halfIntervalEmptyEnd n) :=
  fun β => Fin.elim0 β

/-- The empty end goes to the point of the collapse. -/
theorem elementMap_inl_halfIntervalEmptyEnd (n : ℕ) :
    CobordismLow.Slices.elementMap
        (((pushout.inl (emptySub n).ι (toPoint _)).app (pointIndex (n + 1))).app (op ⦋0⦌)
          (halfIntervalEmptyEnd n)) =
      pushout.inr (emptySub n).ι (toPoint _) := by
  let p : ((emptySub n).toDiagram.obj (pointIndex (n + 1))) _⦋0⦌ :=
    ⟨halfIntervalEmptyEnd n, mem_emptySub_halfIntervalEmptyEnd n⟩
  have e : CobordismLow.Slices.elementMap p ≫ toPoint (emptySub n).toDiagram = 𝟙 _ :=
    point_hom_ext _ _
  calc _ = (CobordismLow.Slices.elementMap p ≫ (emptySub n).ι) ≫ pushout.inl _ _ := by
        rw [CobordismGeneral.Slices.elementMap_comp, CobordismGeneral.Slices.elementMap_comp]
        rfl
    _ = _ := by rw [Category.assoc, pushout.condition, ← Category.assoc, e, Category.id_comp]

/-- **Evaluation at the half-interval is a weak equivalence if its collapsed map is one.** -/
theorem isWeakEquivalence_evalHalfInterval_of_isEquivFor (hC : IsTarget C)
    {e : pointedArrow n ⟶ collapse (emptySub n).ι}
    (hf : pushout.inl _ _ ≫ e = CobordismLow.Slices.elementMap
      (F := bdryDiagram n) (d := rowIndex n 1 ⦋1⦌) (halfInterval n) ≫ pushout.inl _ _)
    (hp : pushout.inr _ _ ≫ e = pushout.inr _ _)
    (he : IsEquivFor C e) : IsWeakEquivalence (evalHalfInterval n C) :=
  isWeakEquivalence_unitSourceEval_of_comp hC (halfInterval n) (halfIntervalEmptyEnd n)
    (sourceMap_halfInterval n) (.of_isLocal isLocal_inl_collapse_emptySub hC)
    (hf.trans (CobordismGeneral.Slices.elementMap_comp _ _))
    (hp.trans (elementMap_inl_halfIntervalEmptyEnd n).symm) he

end CobordismProgram.Retract
