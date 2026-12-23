import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The tensor product over an algebra

For an algebra `A` in a monoidal category, a right `A`-module `M` with action `p : M ⊗ A ⟶ M` and
a left `A`-module `N` with action `q : A ⊗ N ⟶ N`, the tensor product `M ⊗_A N` is the coequalizer
of the two morphisms `p ⊗ id` and `id ⊗ q` from `M ⊗ A ⊗ N` to `M ⊗ N`, with its canonical
morphism from `M ⊗ N`.
-/

namespace CategoryTheory.MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A tensor product `M ⊗_A N` of `M` and `N` over `A`, where `p : M ⊗ A ⟶ M` is the action of an
algebra `A` on a right module `M` and `q : A ⊗ N ⟶ N` its action on a left module `N`: an object
`pt` with a morphism `π : M ⊗ N ⟶ pt`, the canonical morphism, that is a coequalizer of the two
morphisms `p ⊗ id_N` and `id_M ⊗ q` from `(M ⊗ A) ⊗ N` to `M ⊗ N`. That is, `π` has the same
composite with both, and every morphism out of `M ⊗ N` with this property factors through `π` in
exactly one way. The second morphism is written with the associativity isomorphism
`(M ⊗ A) ⊗ N ≅ M ⊗ (A ⊗ N)`, which the source suppresses.
The definition uses neither the algebra structure of `A` nor the module laws of `p` and `q`, and
`C` may be any monoidal category: it is stated for two arbitrary morphisms `p` and `q`.
See more: egno-tensor-categories p.162 -/
structure TensorOver {A M N : C} (p : M ⊗ A ⟶ M) (q : A ⊗ N ⟶ N) where
  /-- The object `M ⊗_A N`. -/
  pt : C
  /-- The canonical morphism `M ⊗ N ⟶ M ⊗_A N`. -/
  π : M ⊗ N ⟶ pt
  /-- The canonical morphism has the same composite with `p ⊗ id_N` and with `id_M ⊗ q`. -/
  condition : p ▷ N ≫ π = (α_ M A N).hom ≫ M ◁ q ≫ π
  /-- Every morphism with the same composite with both factors uniquely through `π`. -/
  existsUnique_desc : ∀ {Z : C} (f : M ⊗ N ⟶ Z),
    p ▷ N ≫ f = (α_ M A N).hom ≫ M ◁ q ≫ f → ∃! g : pt ⟶ Z, π ≫ g = f

end CategoryTheory.MonoidalCategory
