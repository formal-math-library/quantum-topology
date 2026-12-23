import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Assembly
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.Inputs
import Canon.Bridge.Proofs.InfinityCat.PresentableTensor.UniversalEvaluation
import Canon.InfinityCat.PresentableTensor.Statements

/-!
# The tensor product of presentable infinity-categories, proved

## Main results

* `InfinityCat.presentableCategories_tensorProduct_proved`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite SSet

namespace InfinityCat

/-- **The tensor product of presentable infinity-categories.**

Route: Higher algebra, Propositions 4.8.1.15 to 4.8.1.17.  Universal maps of two variables come
from presentations: the local objects, among presheaves on a product of two small
infinity-categories, of the images of the two sets of edges
(`InfinityCat.exists_universal_of_presented`).  They make the operad symmetric monoidal with the
spaces as unit.  Their target is identified with `RFun(Cᵒᵖ, D)` by the adjoint in two variables
(`InfinityCat.exists_adjointInTwoVariables`), which is an equivalence: `RFun(Cᵒᵖ, D)`
embeds fully in the presheaves on the product with local values, compatibly with the inclusion of
the target (`InfinityCat.hasUniversalEvaluation`).  Departures: Proposition 4.8.1.17 is proved by
this comparison and not by the functors that both sides corepresent, so that Lemma 4.8.1.16, the
presentability of `RFun(Cᵒᵖ, D)`, is a consequence and not an input; the functoriality in `F` and
`G` is read off universal families of arrows, not off the functors that the tensor product
corepresents; the exponential is obtained by currying, and its presentability from a presentation of
the source (`InfinityCat.isPresentable_cocontinuousMaps`). -/
theorem presentableCategories_tensorProduct_proved :
    IsSymmetricMonoidal PrLTensor.proj.{w, w + 1} ∧
    (∃ (_ : SSet.Quasicategory SSet.infinityCategoryOfSpaces.{w})
      (hS : IsPresentable.{w} SSet.infinityCategoryOfSpaces.{w}),
      IsCoCartesianEdge PrLTensor.proj.{w, w + 1}
        (PrLTensor.objectEdge hS SSet.kanComplexNerve.point.{w})) ∧
    (∃ P : ∀ (C D : SSet.{w + 1}) [C.Quasicategory] [D.Quasicategory],
        IsPresentable.{w} C → IsPresentable.{w} D →
          (C ⊗ D ⟶ (rightAdjointFunctors C.op D : SSet.{w + 1})),
      (∀ (C D : SSet.{w + 1}) [C.Quasicategory] [D.Quasicategory]
          (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D),
        ∃ (_ : SSet.Quasicategory (rightAdjointFunctors C.op D : SSet.{w + 1}))
          (hR : IsPresentable.{w} (rightAdjointFunctors C.op D : SSet.{w + 1}))
          (hP : homEquiv' (C ⊗ D) (rightAdjointFunctors C.op D : SSet.{w + 1}) (P C D hC hD) ∈
            (biCocontinuousFunctors.{w} C D
              (rightAdjointFunctors C.op D : SSet.{w + 1})).obj (op ⦋0⦌)),
          IsCoCartesianEdge PrLTensor.proj
            (PrLTensor.bilinearEdge hC hD hR (P C D hC hD) hP)) ∧
      ∀ (C D C' D' : SSet.{w + 1}) [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory]
          [D'.Quasicategory] (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D)
          (hC' : IsPresentable.{w} C') (hD' : IsPresentable.{w} D') (F : C ⟶ C') (G : D ⟶ D'),
        SSet.PreservesSmallColimits.{w} F → SSet.PreservesSmallColimits.{w} G →
          (∃ GR : D' ⟶ D, IsLeftAdjoint G GR) ∧
          (∃ T : (rightAdjointFunctors C.op D : SSet.{w + 1}) ⟶
              (rightAdjointFunctors C'.op D' : SSet.{w + 1}),
            SSet.PreservesSmallColimits.{w} T ∧
              AreEquivalentFunctors ((F ⊗ₘ G) ≫ P C' D' hC' hD') (P C D hC hD ≫ T)) ∧
          ∀ T : (rightAdjointFunctors C.op D : SSet.{w + 1}) ⟶
              (rightAdjointFunctors C'.op D' : SSet.{w + 1}),
            SSet.PreservesSmallColimits.{w} T →
            AreEquivalentFunctors ((F ⊗ₘ G) ≫ P C' D' hC' hD') (P C D hC hD ≫ T) →
            ∀ GR : D' ⟶ D, IsLeftAdjoint G GR →
              ∃ R : (rightAdjointFunctors C'.op D' : SSet.{w + 1}) ⟶
                  (rightAdjointFunctors C.op D : SSet.{w + 1}),
                R ≫ (rightAdjointFunctors C.op D).ι =
                    (rightAdjointFunctors C'.op D').ι ≫ (ihom C'.op).map GR ≫
                      (MonoidalClosed.pre (SSet.opFunctor.map F)).app D ∧
                  IsLeftAdjoint T R) ∧
    ∀ (C D : SSet.{w + 1}) [C.Quasicategory] [D.Quasicategory],
      IsPresentable.{w} C → IsPresentable.{w} D →
        (∃ _ : SSet.Quasicategory (cocontinuousFunctors.{w} C D : SSet.{w + 1}),
          IsPresentable.{w} (cocontinuousFunctors.{w} C D : SSet.{w + 1})) ∧
        ∀ (A : SSet.{w + 1}) [A.Quasicategory], IsPresentable.{w} A →
          ∃ Φ : ((core ((ihom A).obj (cocontinuousFunctors.{w} C D : SSet.{w + 1})) ⊓
                cocontinuousFunctors.{w} A (cocontinuousFunctors.{w} C D : SSet.{w + 1}) :
                  Subcomplex _) : SSet.{w + 1}) ⟶
              ((core ((ihom (C ⊗ A)).obj D) ⊓ biCocontinuousFunctors.{w} C A D :
                Subcomplex _) : SSet.{w + 1}),
            Φ ≫ Subcomplex.ι _ =
                Subcomplex.ι _ ≫ (ihom A).map (cocontinuousFunctors.{w} C D).ι ≫
                  MonoidalClosed.curry ((α_ C A _).hom ≫ (C ◁ (ihom.ev A).app _) ≫
                    (ihom.ev C).app D) ∧
              InfinityFoundations.IsHomotopyEquivalence Φ :=
  presentableCategories_tensorProduct_of_inputs hasUniversalEvaluation
    fun _ _ _ _ hC hD => isPresentable_cocontinuousMaps_of_isPresentable.{w, w} hC hD

end InfinityCat
