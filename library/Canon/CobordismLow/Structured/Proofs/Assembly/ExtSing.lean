/-
Extended singular simplices and weak equivalences.
-/
import Canon.Bridge.Proofs.InfinityCat.SingularHomotopyEquiv
import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover

/-!
# Extended singular simplices and weak equivalences

## Main results

* `CobordismLow.isWeakEquivalence_extSing_map`
-/

open CategoryTheory Canon HigherCat HigherBord

namespace CobordismLow

/-- A homotopy equivalence is a weak equivalence of simplices on extended simplices. -/
theorem isWeakEquivalence_extSing_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) :
    HigherCat.IsWeakEquivalence (extSing.map e.toFun) := by
  have hsq : extSing.map e.toFun ≫ extSing.toSing Y =
      extSing.toSing X ≫ TopCat.toSSet.map (TopCat.ofHom e.toFun) := rfl
  refine HigherCat.IsWeakEquivalence.of_comp_right (isWeakEquivalence_toSing Y) ?_
  rw [hsq]
  exact (isWeakEquivalence_toSing X).comp
    ((Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.toSSet_map (X := TopCat.of X)
        (Y := TopCat.of Y) e))

end CobordismLow
