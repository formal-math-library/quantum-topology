import Canon.Lemmas.InfinityCat.BarConeCategories
import Canon.Lemmas.InfinityCat.CatColimits.ElementsRestriction
import Canon.InfinityCat.ClassifyingFibration
import Canon.InfinityCat.StableRelativeTensor
import Canon.InfinityCat.PrLTensor
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.AlgebraSegal

/-!
# Models of bar cones of presentable infinity-categories

A cone on the shape of the bar construction in the operad of presentable infinity-categories has
a cone of infinity-categories, the products of its families.  A model of it is a bar construction
`M ×_A N` classified by its diagram, with a universal balanced functor that the cone induces.

## Main definitions

* `FieldTheoryResults.SurfaceTFT.coneDiagram`, `FieldTheoryResults.SurfaceTFT.barDiagram`: the infinity-categories.
* `FieldTheoryResults.SurfaceTFT.IsBarModel`: a model of a cone.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet Limits
open InfinityCat

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

variable (C : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ PrLTensor.{w, u})

/-- The cone of infinity-categories of a cone of families. -/
abbrev coneDiagram :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1))) ⟶ CatInfty.{u} :=
  liftedNerveMap (Join.mapPair (DeltaN.changeUniverse 1) (𝟭 (Fin 1))) ≫ C ≫
    PrLTensor.inclusion ≫ CatInftyTimes.product

/-- The shape of the bar construction in its cone. -/
abbrev barInclusion : NDelta.{u} 1 ⟶ nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) :=
  nerveMap (Join.inclLeft _ _)

/-- The apex of the cone. -/
abbrev apexVertex : (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1))) _⦋0⦌ :=
  nerveEquiv.symm (Join.right (0 : Fin 1))

/-- The diagram of the cone. -/
abbrev barDiagram : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1) ⟶ CatInfty.{u} :=
  SSet.uliftFunctor.{u + 1, u}.map barInclusion.{u} ≫ coneDiagram C

/-- The map of the elements of the diagram to those of the cone. -/
abbrev barPull : catElements (barDiagram C) ⟶ catElements (coneDiagram C) :=
  elementsPull CatObj.forget barInclusion.{u} (coneDiagram C)

/-- The family over the first object of the bar construction. -/
abbrev endsFamily : PresentableFamily.{w, u} :=
  PrLTensor.vertexFamily (C.app _ ((nerveMap (Join.inclLeft _ (Fin 1))).app _
    (NDelta.pt.{u + 1} fun _ => ⦋0⦌)))

/-- A universal balanced functor `Q` on `M ×_A N` is a model of a cone: `M ×_A N` is classified by
the diagram, with the two members over `[0]` as `M` and `N`, and the retraction of the cone onto
its apex is `Q` there. -/
structure IsBarModel {A M N T : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (r : M ⟶ A) (l : N ⟶ A)
    (Q : pullback r l ⟶ T) : Prop where
  /-- The functor is universal. -/
  isStableRelativeTensor : IsStableRelativeTensor.{w} p r l Q
  /-- The comparison with the cone. -/
  exists_comparison : ∃ f : catElements (barDiagram C) ⟶ pullback r l,
    ∃ hf : IsClassifyingEquivalence (barDiagram C) (barToBase p r l) f,
      (∃ R : catElements (coneDiagram C) ⟶ T, InvertsTransport (coneDiagram C) R ∧
        InfinityCat.IsEquivalence
          (catElements.inclusion (coneDiagram C) apexVertex.{u} ≫ R) ∧
        AreNaturallyEquivalent (barPull C ≫ R) (f ≫ Q)) ∧
      ∃ (i j : Fin (endsFamily C).1) (a : ((endsFamily C).2 i).carrier ⟶
          (tensoredUnderlying p r : SSet.{u}))
        (b : ((endsFamily C).2 j).carrier ⟶ (tensoredUnderlying p l : SSet.{u})),
        i ≠ j ∧ (∀ x, x = i ∨ x = j) ∧ InfinityCat.IsEquivalence a ∧
          InfinityCat.IsEquivalence b ∧
          AreNaturallyEquivalent
            (elements.fibreInclusion CatObj.forget (barDiagram C) (NDelta.pt fun _ => ⦋0⦌) ≫
              fibreMap f hf.2.1 _ ≫ barEnds p r l)
            (CartesianMonoidalCategory.lift
              (piSSetProj (X := (PresentableFamily.toCatFamily (endsFamily C)).member) i ≫ a)
              (piSSetProj (X := (PresentableFamily.toCatFamily (endsFamily C)).member) j ≫ b))

end FieldTheoryResults.SurfaceTFT

end
