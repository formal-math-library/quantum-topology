/-
The tensorator of the tensor product of a monoidal bicategory.
-/
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# The tensorator

The tensor product of a monoidal bicategory `M` is a pseudofunctor `⊗ : M × M ⥤ᵖ M`, so it
respects the composition of 1-morphisms only up to invertible 2-morphisms.  These 2-morphisms are
the tensorators.

* `CategoryTheory.Pseudofunctor.tensorator T f g f' g'`: the invertible 2-morphism
  `(f ⊗ g) ∘ (f' ⊗ g') ⇒ (f ∘ f') ⊗ (g ∘ g')` of a pseudofunctor `T : M × M ⥤ᵖ M`.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Pseudofunctor

variable {M : Type u} [Bicategory.{w, v} M]

/-- The **tensorator** of a tensor product `T : M × M ⥤ᵖ M` on a bicategory `M`, at the
1-morphisms `f' : a ⟶ b`, `f : b ⟶ c`, `g' : a' ⟶ b'` and `g : b' ⟶ c'` of `M`: the invertible
2-morphism

`(f ⊗ g) ∘ (f' ⊗ g') ⇒ (f ∘ f') ⊗ (g ∘ g')`

of `M`, where `f ⊗ g` is the value of `T` at the pair `(f, g)`.  It belongs to the structure of
the pseudofunctor `T`: it is the composition constraint of `T` at the composable pair of
1-morphisms `(f', g') : (a, a') ⟶ (b, b')` and `(f, g) : (b, b') ⟶ (c, c')` of the product
bicategory `M × M`, in which composition is componentwise, read from the composite of the two
values to the value of the composite.  When `T` is the tensor product of a monoidal bicategory,
this is the tensorator of the monoidal bicategory.

Convention: composites are written in diagrammatic order, so the source `(f ⊗ g) ∘ (f' ⊗ g')` is `T.map (f' ×ₘ g') ≫ T.map (f ×ₘ g)`; the 2-morphism is defined for every pseudofunctor `M × M ⥤ᵖ M`, a monoidal bicategory enters only through its tensor product.

See more: schommer-pries-thesis-2d-extended-tqft p.298
See more: schommer-pries-thesis-2d-extended-tqft p.298 -/
def tensorator (T : M × M ⥤ᵖ M) {a b c a' b' c' : M} (f : b ⟶ c) (g : b' ⟶ c') (f' : a ⟶ b)
    (g' : a' ⟶ b') : T.map (f' ×ₘ g') ≫ T.map (f ×ₘ g) ≅ T.map ((f' ≫ f) ×ₘ (g' ≫ g)) :=
  (T.mapComp (f' ×ₘ g') (f ×ₘ g)).symm

end CategoryTheory.Pseudofunctor
