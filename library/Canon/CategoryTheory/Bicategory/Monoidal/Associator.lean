/-
The associator of a tensor product on a bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic

/-!
# The associator

The tensor product of a monoidal bicategory `M` is a homomorphism `⊗ : M × M ⥤ᵖ M`. Its two
threefold products `(A ⊗ B) ⊗ C` and `A ⊗ (B ⊗ C)` are homomorphisms `M × M × M ⥤ᵖ M`, and an
associator compares them.

* `CategoryTheory.Pseudofunctor.Associator T`: the associators of a tensor product `T`, the
  adjoint equivalences from `(A ⊗ B) ⊗ C` to `A ⊗ (B ⊗ C)`, pseudonatural in `A`, `B`, `C`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {M : Type u} [Bicategory.{w, v} M]

/-- An **associator** for a tensor product `T : M × M ⥤ᵖ M` on a bicategory `M`: an adjoint
equivalence `a : (A ⊗ B) ⊗ C → A ⊗ (B ⊗ C)`, pseudonatural in the objects `A`, `B`, `C` of `M`.

Here `(A ⊗ B) ⊗ C` is the homomorphism `⊗ ∘ (⊗ × 1)` and `A ⊗ (B ⊗ C)` is the homomorphism
`⊗ ∘ (1 × ⊗)`, both from `M × M × M` to `M`, and an adjoint equivalence between them is one in
the bicategory of homomorphisms `M × M × M ⥤ᵖ M`, pseudonatural transformations and
modifications: two pseudonatural transformations `hom` and `inv` in opposite directions with
invertible modifications `unit : 𝟙 ≅ hom ≫ inv` and `counit : inv ≫ hom ≅ 𝟙` that satisfy the
triangle identity. The associator of a monoidal bicategory is an associator for its tensor
product; it is part of the data, and a tensor product may have several or none.

Convention: the triple product `M × M × M` is bracketed as `(M × M) × M`, so that `A ⊗ (B ⊗ C)`
is `⊗ ∘ (1 × ⊗)` after the reassociation `(M × M) × M ⥤ᵖ M × (M × M)`, and `T` may be any
homomorphism `M × M ⥤ᵖ M`, not only the tensor product of a monoidal bicategory.

See more: schommer-pries-thesis-2d-extended-tqft p.298
See more: schommer-pries-thesis-2d-extended-tqft p.298 -/
structure Associator (T : M × M ⥤ᵖ M) extends
  Bicategory.Equivalence (Bicategory.tensorLeftAssoc T) (Bicategory.tensorRightAssoc T)

end CategoryTheory.Pseudofunctor
