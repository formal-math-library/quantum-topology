import Canon.CategoryTheory.Monoidal.Comonoid
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Cocommutative comonoids

A comonoid in a symmetric monoidal category is cocommutative when exchanging the two factors of
its comultiplication changes nothing. This is the condition dual to commutativity of a monoid.

## Main definitions

* `CategoryTheory.Comonoid.IsCocommutative M`: the comultiplication of `M` followed by the
  symmetry is the comultiplication of `M`.
-/

namespace CategoryTheory.Comonoid

open MonoidalCategory

universe v u

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]

/-- A comonoid `M` in a symmetric monoidal category is cocommutative when its comultiplication
`M ⟶ M ⊗ M`, followed by the symmetry `M ⊗ M ⟶ M ⊗ M` that exchanges the two factors, is its
comultiplication.

See more: kock-frobenius-algebras-2d-tqft-notes p.44
See more: kock-frobenius-algebras-2d-tqft-notes p.43 -/
def IsCocommutative (M : Comonoid V) : Prop :=
  M.comul ≫ (β_ M.obj M.obj).hom = M.comul

end CategoryTheory.Comonoid
