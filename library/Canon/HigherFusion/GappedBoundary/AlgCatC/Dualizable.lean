/-
Dual objects and full dualizability in the Morita 3-category of finitely cocomplete categories.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Adjunction
import Canon.HigherFusion.GappedBoundary.AlgCatC.Product

/-!
# Dualizable tensor categories in `Alg₁(Cat_k)`

* `HigherFusion.TensorCatC.Duality A A'`: an evaluation and a coevaluation exhibiting `A'` as a
  dual of `A`.
* `HigherFusion.TensorCatC.FullDualizability A`: a dual whose evaluation and coevaluation lie in
  infinite chains of adjunctions, the units and counits of which lie in infinite chains again.
  The object `A` is 3-dualizable when it has such a structure.
-/

namespace HigherFusion

open CategoryTheory

universe w

variable {k : Type w} [Field k]

namespace TensorCatC

/-- A duality between tensor categories `A` and `A'` in the symmetric monoidal 3-category
`Alg₁(Cat_k)`: products `A ⊠ A'` and `A' ⊠ A`, an evaluation 1-morphism `A ⊠ A' → vect k` and a
coevaluation 1-morphism `vect k → A' ⊠ A`, such that the composite of `id_A ⊠ coev` and
`ev ⊠ id_A` is equivalent to the identity of `A` and that of `coev ⊠ id_A'` and `id_A' ⊠ ev` to
the identity of `A'`, products being identified by the associativity and unit constraints.

Convention: a duality on one side; the symmetry of the product is not formed, so the evaluation has source `A ⊠ A'` and the coevaluation target `A' ⊠ A`, which exhibit `A'` as a dual of `A` in a symmetric monoidal higher category.

See more: dsps-dualizable-tensor-categories p.21
See more: freed-teleman-gapped-boundary-3d p.4 -/
structure Duality (A A' : TensorCatC k) where
  /-- The product `A ⊠ A'`. -/
  prod : TensorCatC k
  /-- `prod` is presented as the product of `A` and `A'`. -/
  prodPresentation : Product A A' prod
  /-- The product `A' ⊠ A`. -/
  prod' : TensorCatC k
  /-- `prod'` is presented as the product of `A'` and `A`. -/
  prodPresentation' : Product A' A prod'
  /-- The evaluation. -/
  ev : BimodCatC k prod (vect k)
  /-- The coevaluation. -/
  coev : BimodCatC k (vect k) prod'
  /-- The zigzag on `A`. -/
  zigzag : ∃ (W : TensorCatC k) (T : Product A prod' W) (T' : Product prod A W)
      (U : Product A (vect k) A) (U' : Product (vect k) A A)
      (I : BimodCatC k A W) (J : BimodCatC k W A) (Z : BimodCatC k A A),
    Product.IsAssociative prodPresentation prodPresentation' T T' ∧ U.IsRightUnit ∧
      U'.IsLeftUnit ∧
        Nonempty (BimodCatC.ExternalProduct (BimodCatC.regular A) coev U T I) ∧
          Nonempty (BimodCatC.ExternalProduct ev (BimodCatC.regular A) T' U' J) ∧
            Nonempty (BimodCatC.Composite I J Z) ∧
              Nonempty (Bicategory.Equivalence Z (BimodCatC.regular A))
  /-- The zigzag on `A'`. -/
  zigzag' : ∃ (W : TensorCatC k) (T : Product A' prod W) (T' : Product prod' A' W)
      (U : Product A' (vect k) A') (U' : Product (vect k) A' A')
      (I : BimodCatC k A' W) (J : BimodCatC k W A') (Z : BimodCatC k A' A'),
    Product.IsAssociative prodPresentation' prodPresentation T T' ∧ U.IsRightUnit ∧
      U'.IsLeftUnit ∧
        Nonempty (BimodCatC.ExternalProduct coev (BimodCatC.regular A') U' T' I) ∧
          Nonempty (BimodCatC.ExternalProduct (BimodCatC.regular A') ev T U J) ∧
            Nonempty (BimodCatC.Composite I J Z) ∧
              Nonempty (Bicategory.Equivalence Z (BimodCatC.regular A'))

/-- A full dualizability structure on a tensor category `A` in the symmetric monoidal
3-category `Alg₁(Cat_k)`: a dual, whose evaluation and coevaluation are each part of an infinite
chain of adjunctions of 1-morphisms such that the unit and the counit of every adjunction in
these chains is part of an infinite chain of adjunctions of 2-morphisms. An object is
3-dualizable, that is fully dualizable, when it has such a structure.

Convention: stated on the cells of `Alg₁(Cat_k)`, with relative and monoidal Deligne–Kelly products presented by their universal properties; the 3-category is not assembled.

See more: dsps-dualizable-tensor-categories p.21
See more: freed-teleman-gapped-boundary-3d p.3 -/
structure FullDualizability (A : TensorCatC k) where
  /-- The dual object. -/
  dual : TensorCatC k
  /-- The evaluation and the coevaluation. -/
  duality : Duality A dual
  /-- The evaluation, and similarly the coevaluation, is part of an infinite chain of
  adjunctions with chains through all units and counits. -/
  chains : (∃ e : BimodCatC.AdjunctionChain duality.ev, e.HasAdjointChains) ∧
    ∃ c : BimodCatC.AdjunctionChain duality.coev, c.HasAdjointChains

end TensorCatC

end HigherFusion
