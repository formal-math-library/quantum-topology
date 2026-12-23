import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The Yang–Baxter equation for a family of crossings

Given objects `X i` of a monoidal category, indexed by labels `i`, and a morphism
`R i j : X i ⊗ X j ⟶ X j ⊗ X i` for every pair of labels (a crossing of two lines), the
Yang–Baxter equation says that the two ways of exchanging three objects by three crossings agree.
-/

universe w v u

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type w}

/-- The Yang–Baxter equation for crossings `R i j : X i ⊗ X j ⟶ X j ⊗ X i` between objects `X i`
of a monoidal category, one crossing for each pair of labels `i`, `j`: for all labels `a`, `b`
and `c`, the composite of `R a b ⊗ id`, `id ⊗ R a c` and `R b c ⊗ id` (in this order) equals the
composite of `id ⊗ R b c`, `R a c ⊗ id` and `id ⊗ R a b`, as morphisms from `X a ⊗ X b ⊗ X c` to
`X c ⊗ X b ⊗ X a`.  Both triple products are bracketed to the right and the associator of the
category is inserted between the crossings.

The source's case is that of a fusion category whose labels are its simple objects; here the
category is any monoidal category and the labelled objects are any family.

See more: kitaev-anyons p.80 -/
def YangBaxterEquation (X : ι → C) (R : ∀ i j, X i ⊗ X j ⟶ X j ⊗ X i) : Prop :=
  ∀ a b c : ι,
    (α_ (X a) (X b) (X c)).inv ≫ R a b ▷ X c ≫ (α_ (X b) (X a) (X c)).hom ≫ X b ◁ R a c ≫
        (α_ (X b) (X c) (X a)).inv ≫ R b c ▷ X a ≫ (α_ (X c) (X b) (X a)).hom =
      X a ◁ R b c ≫ (α_ (X a) (X c) (X b)).inv ≫ R a c ▷ X b ≫ (α_ (X c) (X a) (X b)).hom ≫
        X c ◁ R a b

end CategoryTheory.MonoidalCategory
