import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Good
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.InjectiveReplacement

/-!
# Evaluation of coherent transformations at a corepresenting point

Evaluation of coherent transformations at the identity of a corepresentable diagram is a weak
equivalence onto the level: on strict maps into the cobar construction it is evaluation followed
by the value at the index.

## Main results

* `CobordismLow.DimensionOne.coherentNatIso_evalCorep_counit`
* `CobordismLow.DimensionOne.isWeakEquivalence_counit`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift)

namespace CobordismLow.DimensionOne

variable {D : Type} [SmallCategory D] (G : D ⥤ SSet.{0}) (d : D)

/-- The value of a family at the index is a weak equivalence from the cobar construction to the
diagram. -/
theorem isWeakEquivalence_counit :
    Canon.IsWeakEquivalence (Canon.InjectiveReplacement.counit G d) := by
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit G d)).1 ?_
  rw [Canon.InjectiveReplacement.unit_counit]
  exact Canon.IsWeakEquivalence.of_isIso _

/-- A map into the cobar construction, evaluated at the corepresenting point and then at the
index, is the coherent transformation evaluated at that point. -/
theorem coherentNatIso_evalCorep_counit :
    (Bridge.coherentNatIso (Canon.mapSpace.corep d) G).hom ≫
        (Canon.mapSpace.evalCorep d (Canon.InjectiveReplacement.obj G)).hom ≫
          Canon.InjectiveReplacement.counit G d =
      coherentNat.evalAt (F := Canon.mapSpace.corep d) (G := G) d (𝟙 d) := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun φ => ?_
  change ((φ.1 0 (ComposableArrows.mk₀ d)).app l) _ = ((φ.1 0 (ComposableArrows.mk₀ d)).app l) _
  refine congrArg ((φ.1 0 (ComposableArrows.mk₀ d)).app l) ?_
  refine Prod.ext (Category.comp_id _)
      (Prod.ext (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
    (SSet.stdSimplex.objEquiv.injective ?_))
  exact Category.comp_id (𝟙 (unop l))

end CobordismLow.DimensionOne
