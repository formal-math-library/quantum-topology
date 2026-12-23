import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Comonoids in a monoidal category

A comonoid in a monoidal category is an object with a comultiplication and a counit that satisfy
the duals of the monoid axioms. The laws are written here with the associator and the unitors on
the side of the composite, as an equation between morphisms into `M ⊗ (M ⊗ M)` and two equations
between endomorphisms of `M`.

## Main definitions

* `CategoryTheory.Comonoid V`: the comonoids `(obj, comul, counit)` in the monoidal category `V`.

The tests compare it with Mathlib's `CategoryTheory.Comon V`, whose laws are written with the
inverse unitors.
-/

namespace CategoryTheory

open MonoidalCategory

universe v u

/-- A comonoid in a monoidal category `V`: an object `obj` of `V`, a comultiplication
`comul : obj ⟶ obj ⊗ obj` and a counit `counit : obj ⟶ 𝟙_ V` such that
* `comul`, then `comul ⊗ id`, then the associator `(obj ⊗ obj) ⊗ obj ⟶ obj ⊗ (obj ⊗ obj)` is
  `comul`, then `id ⊗ comul` (coassociativity);
* `comul`, then `counit ⊗ id`, then the left unitor `𝟙_ V ⊗ obj ⟶ obj` is the identity of `obj`;
* `comul`, then `id ⊗ counit`, then the right unitor `obj ⊗ 𝟙_ V ⟶ obj` is the identity of `obj`.

See more: kock-frobenius-algebras-2d-tqft-notes p.43
See more: kock-frobenius-algebras-2d-tqft-notes p.44
See more: lauda-pfeiffer-open-closed-strings p.5 -/
structure Comonoid (V : Type u) [Category.{v} V] [MonoidalCategory V] where
  /-- The underlying object. -/
  obj : V
  /-- The comultiplication. -/
  comul : obj ⟶ obj ⊗ obj
  /-- The counit. -/
  counit : obj ⟶ 𝟙_ V
  /-- Coassociativity. -/
  coassoc : comul ≫ comul ▷ obj ≫ (α_ obj obj obj).hom = comul ≫ obj ◁ comul
  /-- The counit is a left counit for the comultiplication. -/
  counit_left : comul ≫ counit ▷ obj ≫ (λ_ obj).hom = 𝟙 obj
  /-- The counit is a right counit for the comultiplication. -/
  counit_right : comul ≫ obj ◁ counit ≫ (ρ_ obj).hom = 𝟙 obj

end CategoryTheory
