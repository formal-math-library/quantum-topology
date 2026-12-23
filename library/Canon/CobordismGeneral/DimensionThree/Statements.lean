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
# The framed cobordism hypothesis in dimension three

The framed cobordism hypothesis of `Canon.Bordism.Higher.CobordismHypothesis.Statements`, for
`(∞, 3)`-categories: the same bordisms, functor spaces, evaluation and fully dualizable objects,
with the dimension set to three.
-/

namespace CobordismGeneral

open CategoryTheory HigherCat HigherBord

/-- **The framed cobordism hypothesis in dimension three.** Let `C` be a symmetric monoidal
`(∞, 3)`-category. The symmetric monoidal functors from the fully extended `3`-framed bordisms to
`C` form an `∞`-groupoid, and evaluation at the point with its standard framing takes values in
the fully dualizable objects and is a weak homotopy equivalence from the space of these functors
onto the space of fully dualizable objects of `C`. If `C` has duals, so that every object has a
dual and every morphism of dimension one or two a left and a right adjoint, evaluation is a weak
homotopy equivalence onto the whole space of objects of `C`.

Catalogue: qt-thm-w-framed-cobordism-hypothesis-in-dimension-three

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: the general framed statement at n = 3: C is a small symmetric monoidal complete 3-fold Segal space, bordisms as in Calaque–Scheimbauer, not completed (same functors into complete C); the union of components of fully dualizable objects is the full simplicial subset on them. -/
theorem cobordism_hypothesis_framed_dimension_three
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) (hC : IsSymmetricMonoidalComplete C) :
    (IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 3 3) C) ∧
      ∃ φ : (symmMonoidalFun (PBordFrGamma 3 3) C).core ⟶ (fullyDualizableCore C hC : SSet.{0}),
        φ ≫ (fullyDualizableCore C hC).ι = PBordFrGamma.evalPoint 3 C ∧ IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 3 3) C) ∧
        IsWeakEquivalence (PBordFrGamma.evalPoint 3 C)) :=
  sorry

end CobordismGeneral
