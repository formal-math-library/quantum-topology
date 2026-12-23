/-
The left and right unitors of a tensor product with a unit object on a bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Basic

/-!
# The unitors

The tensor product of a monoidal bicategory `M` is a homomorphism `⊗ : M × M ⥤ᵖ M`, and its
monoidal unit is an object `I`. Tensoring with `I` on either side gives two homomorphisms
`M ⥤ᵖ M`, and the unitors compare them with the identity.

* `CategoryTheory.Pseudofunctor.Unitors T I`: the pairs of a left unitor `l : I ⊗ A → A` and a
  right unitor `r : A ⊗ I → A`, adjoint equivalences pseudonatural in `A`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {M : Type u} [Bicategory.{w, v} M]

/-- The **left and right unitors** for a tensor product `T : M × M ⥤ᵖ M` on a bicategory `M`
and a unit object `I` of `M`: a left unitor `l` and a right unitor `r`, each an adjoint
equivalence, pseudonatural in the object `A` of `M`, with components `l_A : I ⊗ A → A` and
`r_A : A ⊗ I → A`.

Here `I ⊗ A` is the homomorphism `M ⥤ᵖ M` that sends `A` to `I ⊗ A` and a 1-cell `f` to
`𝟙 I ⊗ f`, and `A ⊗ I` is the one that sends `A` to `A ⊗ I` and `f` to `f ⊗ 𝟙 I`; each unitor is
an adjoint equivalence from it to the identity homomorphism, in the bicategory of homomorphisms
`M ⥤ᵖ M`, pseudonatural transformations and modifications. The unitors of a monoidal bicategory
are unitors for its tensor product and its monoidal unit; they are part of the structure.

Convention: `T` may be any homomorphism `M × M ⥤ᵖ M` and `I` any object, not only the tensor
product and the unit of a monoidal bicategory; for most pairs there are no unitors.

See more: schommer-pries-thesis-2d-extended-tqft p.300
See more: schommer-pries-thesis-2d-extended-tqft p.300 -/
structure Unitors (T : M × M ⥤ᵖ M) (I : M) where
  /-- The left unitor `l : I ⊗ A → A`. -/
  left : Bicategory.Equivalence
    ((Bicategory.Prod.sectR I M).toPseudofunctor.comp T) (Pseudofunctor.id M)
  /-- The right unitor `r : A ⊗ I → A`. -/
  right : Bicategory.Equivalence
    ((Bicategory.Prod.sectL M I).toPseudofunctor.comp T) (Pseudofunctor.id M)

end CategoryTheory.Pseudofunctor
