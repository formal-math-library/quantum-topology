import Canon.Bordism.Higher.Framed
import Canon.Bordism.Higher.FramedPoint
import Canon.Bordism.Higher.PointEvaluation
import Canon.HigherCat.DualizableCore
import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence

/-!
# The framed cobordism hypothesis in dimension two

The framed cobordism hypothesis of `Canon.Bordism.Higher.CobordismHypothesis.Statements`, for
`(∞, 2)`-categories: the same bordisms, functor spaces, evaluation and fully dualizable objects,
with the dimension set to two.
-/

namespace CobordismLow

open CategoryTheory HigherCat HigherBord

/-- **The framed cobordism hypothesis in dimension two.** Let `C` be a symmetric monoidal
`(∞, 2)`-category. The symmetric monoidal functors from the fully extended `2`-framed bordisms to
`C` form an `∞`-groupoid, and evaluation at the point with its standard framing takes values in
the fully dualizable objects and is a weak homotopy equivalence from the space of these functors
onto the space of fully dualizable objects of `C`. If `C` has duals, so that every object has a
dual and every 1-morphism a left and a right adjoint, evaluation is a weak homotopy equivalence
onto the whole space of objects of `C`.

Catalogue: qt-thm-w-framed-cobordism-hypothesis-in-dimension-two

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: the general framed statement at n = 2: C is a small symmetric monoidal complete 2-fold Segal space, bordisms as in Calaque–Scheimbauer, not completed (same functors into complete C); the union of components of fully dualizable objects is the full simplicial subset on them. -/
theorem cobordism_hypothesis_framed_dimension_two
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) (hC : IsSymmetricMonoidalComplete C) :
    (IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 2 2) C) ∧
      ∃ φ : (symmMonoidalFun (PBordFrGamma 2 2) C).core ⟶ (fullyDualizableCore C hC : SSet.{0}),
        φ ≫ (fullyDualizableCore C hC).ι = PBordFrGamma.evalPoint 2 C ∧ IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 2 2) C) ∧
        IsWeakEquivalence (PBordFrGamma.evalPoint 2 C)) :=
  sorry

end CobordismLow
