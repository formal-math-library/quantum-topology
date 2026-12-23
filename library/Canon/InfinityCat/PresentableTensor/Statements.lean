import Canon.AlgebraicTopology.Quasicategory.GeometricRealization
import Canon.AlgebraicTopology.SimplicialCategory.CoherentDiagram
import Canon.InfinityCat.EquivalentFunctors
import Canon.InfinityCat.PresentableTensor
import Canon.InfinityFoundations.HomotopyEquivalence

/-!
# The tensor product of presentable infinity-categories

Small means `w`-small and large infinity-categories are the quasicategories of `SSet.{w + 1}`.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed SimplicialCategory
  Simplicial Opposite SSet

namespace InfinityCat

/-- **The tensor product of presentable infinity-categories.**  The operad of presentable
infinity-categories is a symmetric monoidal infinity-category, with unit the spaces, as the
nullary operation at the point.  For presentable `C`, `D` there are functors
`P C D : C × D ⟶ RFun(Cᵒᵖ, D)` that exhibit `RFun(Cᵒᵖ, D)`, which is presentable, as the tensor
product, and under which, for colimit-preserving `F`, `G`, the colimit-preserving `T = F ⊗ G`
exists and is left adjoint to `h ↦ Gᴿ ∘ h ∘ Fᵒᵖ` for every right adjoint `Gᴿ` of `G`, of which
there is one.  The functors `Fun^L(C, D)` form a presentable infinity-category that is an
exponential of `D` by `C`:
composing with evaluation identifies the space of colimit-preserving functors
`A ⟶ Fun^L(C, D)` with the space of binary operations `C × A ⟶ D`.

Catalogue: qt-thm-w-gl-tensor-product-of-presentable-categories
First proved or stated (we believe): Lurie (2007), Derived Algebraic Geometry II: Noncommutative Algebra; Lurie (2007), Derived Algebraic Geometry III: Commutative Algebra.
See more: lurie-ha p.712 ; lurie-ha p.714 ; lurie-ha p.715 -/
theorem presentableCategories_tensorProduct :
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
  sorry

end InfinityCat
