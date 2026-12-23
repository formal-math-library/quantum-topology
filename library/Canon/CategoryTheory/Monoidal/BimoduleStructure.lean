import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Bimodule structures over two monoid objects

For monoid objects `R` and `R'` of a monoidal category, `CategoryTheory.BimoduleStructure R R' M`
is an `(R, R')`-bimodule structure on the object `M`: a left action of `R` and a right action of
`R'` on `M` which commute.  For the category of `S`-modules under the smash product over the
sphere, whose monoid objects are the `S`-algebras, these are the `(R, R')`-bimodules of `S`-modules.
-/

namespace CategoryTheory

universe v u

open MonoidalCategory MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An `(R, R')`-bimodule structure on an object `M` of a monoidal category, for monoid objects
`R` and `R'`: a left action `R ⊗ M ⟶ M` of `R`, unital and associative, a right action
`M ⊗ R' ⟶ M` of `R'`, unital and associative in the mirrored sense, and the condition that the
two actions commute, that is, the two ways of letting `R` and `R'` act on `R ⊗ M ⊗ R'` agree.

Original citation: Elmendorf, Kriz, Mandell, May (1997), Rings, modules, and algebras in stable homotopy theory, p.72.
See more: Lurie, Higher Algebra, §4.3
Convention: `C` is any monoidal category and `R`, `R'` any monoid objects of it, wider than the usual `S`-algebras in the category of `S`-modules under the smash product over the sphere `S`; the structure is on a fixed object `M`, with the right action written `M ⊗ R' ⟶ M`. -/
structure BimoduleStructure (R R' M : C) [MonObj R] [MonObj R'] where
  /-- The left action of `R` on `M`. -/
  actLeft : R ⊗ M ⟶ M
  /-- The right action of `R'` on `M`. -/
  actRight : M ⊗ R' ⟶ M
  /-- The unit of `R` acts on the left as the identity. -/
  one_actLeft : η[R] ▷ M ≫ actLeft = (λ_ M).hom
  /-- Acting on the left by a product is acting by the two factors in turn. -/
  mul_actLeft : μ[R] ▷ M ≫ actLeft = (α_ R R M).hom ≫ R ◁ actLeft ≫ actLeft
  /-- The unit of `R'` acts on the right as the identity. -/
  actRight_one : M ◁ η[R'] ≫ actRight = (ρ_ M).hom
  /-- Acting on the right by a product is acting by the two factors in turn. -/
  actRight_mul : M ◁ μ[R'] ≫ actRight = (α_ M R' R').inv ≫ actRight ▷ R' ≫ actRight
  /-- The left action and the right action commute. -/
  actLeft_actRight : actLeft ▷ R' ≫ actRight = (α_ R M R').hom ≫ R ◁ actRight ≫ actLeft

end CategoryTheory
