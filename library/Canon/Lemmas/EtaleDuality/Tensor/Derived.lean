import Canon.Lemmas.EtaleDuality.Tensor.Projection
import Canon.Lemmas.Homology.DerivedProjection
import Canon.Lemmas.Homology.DerivedTensorFunctor

/-!
# Inverse images of complexes of étale sheaves are monoidal

Let `κ` be a field. The inverse image of complexes of étale sheaves of `κ`-modules is a braided
monoidal functor. For an étale morphism it satisfies the projection formula.

## Main results

* `EtaleDuality.braidedDerivedPull`: the inverse image is a braided functor of derived categories.
* `EtaleDuality.isUniversalArrowTo_derivedPull`: the projection formula.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme ComplementaryLemmas
open Functor.LaxMonoidal

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace EtaleDuality

attribute [local instance] hasDerivedCategory Sheaf.monoidalCategory Sheaf.symmetricCategory
  derivedMonoidal

variable {κ : Type u} [Field κ] {X Y U : Scheme.{u}}

instance preservesColimits_pull (f : Y ⟶ X) :
    PreservesColimitsOfSize.{0, 0} (EtaleSheaf.pull κ f) :=
  (EtaleSheaf.pullPushAdj κ f).leftAdjoint_preservesColimits

/-- The inverse image of complexes of étale sheaves is a braided functor. -/
instance braidedDerivedPull (f : Y ⟶ X) : (EtaleSheaf.pull κ f).mapDerivedCategory.Braided :=
  DerivedTensor.braidedDerived (EtaleSheaf.pull κ f)

/-- **The projection formula** for extensions by zero of complexes along an étale morphism. -/
theorem isUniversalArrowTo_derivedPull (j : U ⟶ X) [Etale j] (K : DerivedCategory (EtaleSheaf κ X))
    (N : DerivedCategory (EtaleSheaf κ U)) :
    (EtaleSheaf.pull κ j).mapDerivedCategory.IsUniversalArrowTo
      ((EtaleSheaf.pull κ j).mapDerivedCategory.obj K ◁
        (EtaleSheaf.shriekPullAdj κ j).mapDerived.unit.app N ≫
          μ (EtaleSheaf.pull κ j).mapDerivedCategory K
            ((EtaleSheaf.shriek κ j).mapDerivedCategory.obj N)) :=
  have := DerivedTensor.isMonoidal_mapDerivedCategoryFactors (EtaleSheaf.pull κ j)
  DerivedTensor.isUniversalArrowTo_whiskerLeft (EtaleSheaf.shriekPullAdj κ j)
    EtaleSheaf.isUniversalArrowTo_whiskerLeft_unit K N

end EtaleDuality
