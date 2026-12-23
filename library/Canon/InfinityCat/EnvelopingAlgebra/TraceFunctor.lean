import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.InfinityCat.BarConeCategories
import Canon.Lemmas.InfinityCat.CatColimits.ElementsRestriction

/-!
# Cones on a bar construction as functors

A cone on a simplicial object of presentable infinity-categories amounts to a functor
`P : M ×_A N ⟶ T` that inverts coCartesian edges: the simplicial object classifies the bar
construction `M ×_A N ⟶ N(Δᵒᵖ)`, and the legs of the cone make up `P` (Lurie, *Higher algebra*,
Lemma 4.8.4.3).  So a relative tensor product, such as the trace of a monoidal presentable
infinity-category, is described by a functor of two variables, with its compatibilities.

## Main definitions

* `InfinityCat.IsConeFunctor C p r l P`: the functor `P` is the cone `C`.
-/

universe w u

open CategoryTheory SSet Simplicial Limits

noncomputable section

namespace InfinityCat

/-- The apex of a cone on the bar construction. -/
abbrev barConeApex : (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1))) _⦋0⦌ :=
  nerveEquiv.symm (Join.right 0)

section Cone

variable (C : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ PrLTensor.{w, u})

/-- The infinity-categories of a cone of presentable ones: a family has the product of its members
as its infinity-category. -/
def coneCategory :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1))) ⟶ CatInfty.{u} :=
  liftedNerveMap (Join.mapPair (DeltaN.changeUniverse 1) (𝟭 (Fin 1))) ≫ C ≫
    PrLTensor.inclusion ≫ CatInftyTimes.product

/-- The infinity-categories of the diagram of a cone. -/
abbrev barCategory : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1) ⟶ CatInfty.{u} :=
  SSet.uliftFunctor.{u + 1, u}.map (nerveMap (Join.inclLeft _ _)) ≫ coneCategory C

/-- The functor `P` *is the cone* `C`: the diagram of the cone classifies the bar construction
`M ×_A N`, and `P` takes an object to its image under the leg of the cone.  The last condition is
expressed by a retraction `R` of everything that the cone classifies onto the part over the apex,
which is `T`.  It inverts the coCartesian edges, and so it gives an object and its image under the
leg the same value.

The identification `f` of the diagram with `M ×_A N` may be any equivalence over `N(Δᵒᵖ)`.  So if
`P` is the cone, `φ ≫ P` is the cone as well for every automorphism `φ` of `M ×_A N` over `N(Δᵒᵖ)`.
The trace of sheaves on a perfect stack does not depend on this:
`DerivedGeometry.Prestack.exists_trace_identification`. -/
def IsConeFunctor {A M N T : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (l : N ⟶ A)
    (P : pullback r l ⟶ T) : Prop :=
  ∃ (f : catElements (barCategory C) ⟶ pullback r l) (R : catElements (coneCategory C) ⟶ T),
    IsClassifyingEquivalence (barCategory C) (barToBase p r l) f ∧
      (∀ e, IsCoCartesianEdge (catElements.proj (coneCategory C)) e →
        T.IsInvertibleEdge (R.app _ e)) ∧
      IsEquivalence (catElements.inclusion (coneCategory C) barConeApex ≫ R) ∧
      AreNaturallyEquivalent (elementsPull CatObj.forget _ (coneCategory C) ≫ R) (f ≫ P)

end Cone

end InfinityCat
