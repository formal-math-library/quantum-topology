/-
The pivotal structure of bimodules over a pair of symmetric commutative algebras.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.PivotalTensor

/-!
# The pivotal structure of bimodules over a pair

For commutative Δ-separable symmetric Frobenius algebras `A` and `B` of a pivotal braided category
the pivotal isomorphisms of the underlying objects are isomorphisms of bimodules and form a
pivotal structure on bimodules over the pair.

* `DefectTQFT.BimodulesOverPair.pivotalCategory`: this pivotal structure.
-/

universe v u

namespace DefectTQFT.BimodulesOverPair

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] [RightRigidCategory E] [PivotalCategoryB E] {A B : E} [FrobeniusObj A]
  [FrobeniusObj B] [IsCommMonObj A] [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A)
  (hB : Δ[B] ≫ μ[B] = 𝟙 B)

/-- The natural pivotal structure of bimodules over a pair of symmetric algebras: the pivotal
isomorphism of a bimodule is that of its underlying object. -/
@[instance_reducible]
noncomputable def pivotalCategory (sA : IsDeltaSeparableSymmetric A)
    (sB : IsDeltaSeparableSymmetric B) : PivotalCategoryB (BimodulesOverPair hA hB) where
  pivotalIso P :=
    ⟨(pivotalBimodIso sA sB ((bimod hA hB).obj P)).hom,
      (pivotalBimodIso sA sB ((bimod hA hB).obj P)).inv,
      (pivotalBimodIso sA sB ((bimod hA hB).obj P)).hom_inv_id,
      (pivotalBimodIso sA sB ((bimod hA hB).obj P)).inv_hom_id⟩
  pivotalIso_naturality f := pivotalBimodIso_naturality hA hB sA sB f
  pivotalIso_tensor P Q := pivotalBimodIso_tensor hA hB sA sB P Q

end DefectTQFT.BimodulesOverPair
