import Canon.Bordism.Higher.CobordismHypothesis.Proofs
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.ConstantTargets
import Canon.Lemmas.HigherCat.DiscretePullback

/-!
# Field theories with values in a constant target

The framed cobordism hypothesis for the constant target at a special group-like `Γ`-space `T` of
Kan complexes: a theory is the same as a point of `T⟨1⟩`. So theories with values in one
component lie in one component.

## Main results

* `CobordismGeneral.isWeakEquivalence_evalPoint_constTarget`
* `CobordismGeneral.π₀_mk_eq_of_evalPoint`
-/

open CategoryTheory Limits Simplicial Opposite HigherCat HigherBord

noncomputable section

namespace CobordismGeneral

variable (n : ℕ) (T : SegalGamma ⥤ SSet.{0}) (hKan : ∀ m, SSet.KanComplex (T.obj m))
  (hT : ∀ m : ℕ, IsWeakEquivalence (Pi.lift fun β : Fin m =>
    T.map (SegalGamma.segalMorphism m β)))
  (hinv : ∀ x : ((constTarget 0 T).obj (1 : ℕ)).Obj, IsInvertibleObj (constTarget 0 T) x)

include hKan hT hinv

/-- The framed cobordism hypothesis for a constant group-like target. -/
theorem isWeakEquivalence_evalPoint_constTarget :
    IsWeakEquivalence (PBordFrGamma.evalPoint n (constTarget n T)) :=
  ((cobordism_hypothesis_framed_proved n _
    (isSymmetricMonoidalComplete_constTarget n T hKan hT)).2
      (hasDuals_constTarget n T hKan hT hinv)).2

/-- Field theories whose values at the point lie in one component lie in one component. -/
theorem π₀_mk_eq_of_evalPoint
    {Z Z' : (symmMonoidalFun (PBordFrGamma n n) (constTarget n T)).Obj}
    (h : SSet.π₀.mk (X := T.obj (1 : ℕ))
        ((PBordFrGamma.evalPoint n (constTarget n T)).app (op ⦋0⦌) Z) =
      SSet.π₀.mk ((PBordFrGamma.evalPoint n (constTarget n T)).app (op ⦋0⦌) Z')) :
    SSet.π₀.mk (X := (symmMonoidalFun (PBordFrGamma n n) (constTarget n T)).core) Z =
      SSet.π₀.mk Z' :=
  (isWeakEquivalence_evalPoint_constTarget n T hKan hT hinv).bijective_mapπ₀.1
    ((SSet.mapπ₀_mk _ _).trans (h.trans (SSet.mapπ₀_mk _ _).symm))

end CobordismGeneral
