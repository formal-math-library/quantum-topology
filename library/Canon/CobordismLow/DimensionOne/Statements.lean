import Canon.Bordism.Higher.Framed
import Canon.Bordism.Higher.PointEvaluation
import Canon.CobordismLow.DimensionOne
import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence

/-!
# The framed cobordism hypothesis in dimension one

The framed bordism `(∞, 1)`-category is presented by the `Γ`-object of `1`-framed bordisms of
Calaque and Scheimbauer, the case `n = 1` of the one used for the framed cobordism hypothesis,
and a symmetric monoidal `(∞, 1)`-category by a symmetric monoidal complete Segal space.
-/

namespace CobordismLow

open CategoryTheory Simplicial Opposite HigherCat HigherBord

/-- **The framed cobordism hypothesis in dimension one.** For every symmetric monoidal
`(∞, 1)`-category `C`, the symmetric monoidal functors from the `1`-framed bordisms to `C` form
an `∞`-groupoid; the value of such a functor at the positively framed point has a dual in the
homotopy category of `C`; and evaluation at that point is a weak homotopy equivalence from the
space of these functors onto the union of the components of dualizable objects in the space of
objects of `C`.

Catalogue: qt-thm-w-framed-cobordism-hypothesis-in-dimension-one

See more: harpaz-cobordism-hypothesis-dimension-1 p.3
Convention: a symmetric monoidal (∞,1)-category is a symmetric monoidal complete Segal space, small as in the general framed statement (its levels lie in the universe of the bordisms); bordisms are not completed, which does not change the functors into complete C; being an ∞-groupoid is essential constancy. -/
theorem cobordism_hypothesis_framed_dimension_one
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1) (hC : IsSymmetricMonoidalComplete C) :
    IsEssentiallyConstant (symmMonoidalFun (PBordFrGamma 1 1) C) ∧
      (∀ Z : (symmMonoidalFun (PBordFrGamma 1 1) C).Obj,
        IsDualizable hC.1 ((PBordFrGamma.evalPoint 1 C).app (op ⦋0⦌) Z)) ∧
      ∃ φ : (symmMonoidalFun (PBordFrGamma 1 1) C).core ⟶ (dualizableCore hC : SSet.{0}),
        φ ≫ (dualizableCore hC).ι = PBordFrGamma.evalPoint 1 C ∧ IsWeakEquivalence φ :=
  sorry

end CobordismLow
