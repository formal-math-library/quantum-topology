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
# The framed cobordism hypothesis in general form at `n = 1`

The framed cobordism hypothesis of `Canon.Bordism.Higher.CobordismHypothesis.Statements`, for
`(∞, 1)`-categories: the same bordisms, functor spaces, evaluation and fully dualizable objects,
with the dimension set to one.
-/

namespace CobordismLow

open CategoryTheory HigherCat HigherBord

/-- **The framed cobordism hypothesis, general form at `n = 1`.** Let `C` be a symmetric monoidal
`(∞, 1)`-category. The symmetric monoidal functors from the `1`-framed bordisms to `C` form an
`∞`-groupoid, and evaluation at the point with its standard framing takes values in the fully
dualizable objects and is a weak homotopy equivalence from the space of these functors onto the
space of fully dualizable objects of `C`. If `C` has duals, evaluation is a weak homotopy
equivalence onto the whole space of objects of `C`.

Catalogue: qt-thm-w-cobordism-hypothesis-general-form-at-n-one

See more: lurie-classification-tft-cobordism-hypothesis p.43
See more: lurie-classification-tft-cobordism-hypothesis p.44
Convention: the general framed statement at n = 1: C is a small symmetric monoidal complete Segal space, bordisms as in Calaque–Scheimbauer, not completed (same functors into complete C); the union of components of fully dualizable objects is the full simplicial subset on them. -/
theorem cobordism_hypothesis_framed_general_form_one
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (hC : IsSymmetricMonoidalComplete C) :
    (IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 1 1) C) ∧
      ∃ φ : (symmMonoidalFun (PBordFrGamma 1 1) C).core ⟶ (fullyDualizableCore C hC : SSet.{0}),
        φ ≫ (fullyDualizableCore C hC).ι = PBordFrGamma.evalPoint 1 C ∧ IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 1 1) C) ∧
        IsWeakEquivalence (PBordFrGamma.evalPoint 1 C)) :=
  sorry

end CobordismLow
