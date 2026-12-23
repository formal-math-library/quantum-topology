import Canon.AlgebraicTopology.Quasicategory.Monad.Module
import Canon.Lemmas.SSet.FunctorComplexHo
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Objects of families of algebras

An object of the family `Alg_{O'/O''}(C)^⊗` over an object `X` is a functor `O' ⟶ C` over `B(-, X)`.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  Opposite

namespace ComplementaryLemmas

variable {C O O' O'' : SSet.{u}}

/-- The functor of an object of a family of algebras over `X` lies over `B(-, X)`. -/
theorem homOfVertex_relativeAlgebraFamily (B : O' ⊗ O ⟶ O'') (q : C ⟶ O'')
    (v : (relativeAlgebraFamily B q) _⦋0⦌) :
    homOfVertex ((pullback.fst ((ihom O').map q) (curry B)).app _ v) ≫ q =
      lift (𝟙 O') (const ((pullback.snd ((ihom O').map q) (curry B)).app _ v)) ≫ B := by
  rw [← homOfVertex_curry_app]
  refine diagramVertex_injective ?_
  rw [← ihom_map_app_diagramVertex, diagramVertex_homOfVertex_eq, diagramVertex_homOfVertex_eq]
  exact congrArg (fun φ : relativeAlgebraFamily B q ⟶ (ihom O').obj O'' => φ.app (op ⦋0⦌) v)
    pullback.condition

end ComplementaryLemmas
