import Canon.CobordismGeneral.Values.Proofs.Classes.RegularBoxes
import Canon.CobordismGeneral.Generation.Proofs.Classes.FrameChart
import Canon.CobordismGeneral.Slices.Proofs.Local
import Canon.CobordismGeneral.Slices.Proofs.RegularLabels

/-!
# Bordisms without critical points are constant in the last direction

Every framed bordism without critical points of the last time is, at each index, in the component
of the product of a slice with the interval, and these do not see the last direction.

## Main results

* `CobordismGeneral.Values.isConstantLast_regularSub`
* `CobordismGeneral.Values.isConstantLast_filtration_zero`: the same with labels.
-/

open CategoryTheory HigherCat HigherBord Canon.Bordism

namespace CobordismGeneral.Values

/-- **The framed bordisms without critical points of the last time are constant in the last
direction.** -/
theorem isConstantLast_regularSub (n : ℕ) :
    IsConstantLast (CobordismLow.Slices.regularSub (framingStructure (n + 1))).toDiagram :=
  .of_forgetLast Slices.toRegular fun d ↦
    (Bridge.isWeakEquivalence_iff _).2 (Slices.isWeakEquivalence_toRegular_app d)

/-- **The labelled bordisms without critical points of the last time are constant in the last
direction.** -/
theorem isConstantLast_filtration_zero (n : ℕ) :
    IsConstantLast (Generation.filtration n 0).toDiagram := by
  rw [Generation.filtration_zero_eq]
  refine (isConstantLast_regularSub n).of_levelwise (Slices.zeroRegular n) fun d ↦ ?_
  refine (Canon.IsWeakEquivalence.comp_iff_left
    ((Bridge.isWeakEquivalence_iff _).2 (Slices.isWeakEquivalence_forgetRegular_app d))).1 ?_
  rw [← NatTrans.comp_app, Slices.zeroRegular_comp_forgetRegular]
  exact Canon.IsWeakEquivalence.of_isIso _

end CobordismGeneral.Values
