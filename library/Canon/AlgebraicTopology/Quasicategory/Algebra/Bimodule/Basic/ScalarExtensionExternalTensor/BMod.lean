import Canon.AlgebraicTopology.Quasicategory.Algebra.Bimodule.Basic.ScalarExtensionExternalTensor
import Canon.AlgebraicTopology.Quasicategory.Operad.Preoperad

universe u

open CategoryTheory Limits MonoidalCategory Simplicial

noncomputable section

namespace SSet

/-- The bifunctor `∧ ∘ (id × p) : N(Fin∗) × BM^⊗ → N(Fin∗)`, `(⟨k⟩, X) ↦ ⟨k⟩ ∧ p(X)`, through which
`BMod(C)` is symmetric monoidal.
See more: Lurie, Higher Algebra, Notation 4.6.3.3.
Catalogue: ht-not-external-tensor-product-of-bimodule-objects. -/
def bmodTensorBifunctor : finPointedNerve.{u} ⊗ bmNerve.{u} ⟶ finPointedNerve.{u} :=
  finPointedNerve.{u} ◁ bmProj ≫ Preoperad.finPointedSmash

/-- `N ⊠ N'` in `BMod(C)^⊗` for `q : C^⊗ → N(Fin∗)`: a coCartesian edge over an active arrow,
starting at the pair `(N, N')`, with `N`, `N'` over `ρ¹`, `ρ²`, in
`Alg_{BM/Comm}(C)^⊗` of `∧ ∘ (id × p)`. Not claimed: that `N ⊠ N'` is an
`(A ⊗ A')`-`(B ⊗ B')`-bimodule.
See more: Lurie, Higher Algebra, Notation 4.6.3.3.
Catalogue: ht-not-external-tensor-product-of-bimodule-objects. -/
abbrev BModExternalTensorProduct {C : SSet.{u}} (q : C ⟶ finPointedNerve.{u})
    (N N' : (algebraTensorOperad bmProj bmodTensorBifunctor (𝟙 _) q : SSet.{u}) _⦋0⦌) :=
  ExternalTensorProduct bmProj bmodTensorBifunctor (𝟙 _) q N N'

/-- The external tensor product `N ⊠ N'` of bimodule objects, the target of the coCartesian edge.
See more: Lurie, Higher Algebra, Notation 4.6.3.3.
Catalogue: ht-not-external-tensor-product-of-bimodule-objects. -/
def BModExternalTensorProduct.tensorObj {C : SSet.{u}} {q : C ⟶ finPointedNerve.{u}}
    {N N' : (algebraTensorOperad bmProj bmodTensorBifunctor (𝟙 _) q : SSet.{u}) _⦋0⦌}
    (T : BModExternalTensorProduct q N N') :
    (algebraTensorOperad bmProj bmodTensorBifunctor (𝟙 _) q : SSet.{u}) _⦋0⦌ :=
  ExternalTensorProduct.obj T

end SSet
