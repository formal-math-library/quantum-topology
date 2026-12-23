/-
Factorization homology of framed manifolds computed by the cubes inside them.
-/
import Canon.ChainFactorization.CollarAlgebra
import Canon.FactorizationHomology.ChiralHomology
import Canon.InfinityCat.EquivalentOver

/-!
# Factorization homology computed as topological chiral homology

Factorization homology, as a functor of the algebra, is left adjoint to restriction
(`ChainFactorization.IsFactorizationHomology`).  For good targets its value at an algebra is
also computed manifold by manifold, as the topological chiral homology with coefficients in that
algebra.  This file defines that second property.

## Main definition

* `FieldTheoryResults.DefectTriple.IsPointwiseChiralHomology q G`: each value of the functor `G` of
  `E_n`-algebras is topological chiral homology with coefficients in the algebra.
-/

open CategoryTheory Simplicial InfinityCat FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {n : ℕ} {V : SSet.{1}}

/-- The functor `G` from `E_n`-algebras in `V` to symmetric monoidal functors on framed
`n`-manifolds *is pointwise topological chiral homology*: for every algebra `A` the functor
`G(A)` is on unions of cubes naturally equivalent to `A`, and on the underlying ∞-categories
its value at each framed manifold is, through its own action on embeddings, the colimit over
the cubes inside of its values on them.  Thus `G(A)` sends a manifold `M` to `∫_M A` and an
embedding to the induced map of colimits.  This is a predicate on a given `G`, defining what it
is to be computed by that colimit: existence of such a `G`, its adjointness and its full
faithfulness are theorems about it for good targets, and no part of it.

See more: ayala-francis-tanaka-stratified p.18
See more: lurie-classification-tft-cobordism-hypothesis p.91
See more: lurie-classification-tft-cobordism-hypothesis p.90
Convention: formula (2.2.1) with unions of cubes and rectilinear embeddings for framed disks, one algebra at a time; the dependence on the algebra is left to the adjunction of `ChainFactorization.IsFactorizationHomology`; V need only be symmetric monoidal with these colimits, not ⊗-sifted cocomplete. -/
def IsPointwiseChiralHomology (q : V ⟶ NFin.{1})
    (G : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) q : SSet.{1})) : Prop :=
  ∀ A : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) _⦋0⦌,
    ∃ F₁ : (underlying (FrOp.proj.{1} n) : SSet.{1}) ⟶ (underlying q : SSet.{1}),
      F₁ ≫ (underlying q).ι =
          (underlying (FrOp.proj n)).ι ≫ (homVertexEquiv _ _).symm (G.app _ A).1 ∧
        IsChiralHomologyFunctor q
          ((cubeFamilies n).ι ≫ (homVertexEquiv _ _).symm (G.app _ A).1) F₁ ∧
        AreNaturallyEquivalentOver q
          ((cubeFamilies n).ι ≫ (homVertexEquiv _ _).symm (G.app _ A).1)
          ((homVertexEquiv _ _).symm A.1)

end FieldTheoryResults.DefectTriple

end
