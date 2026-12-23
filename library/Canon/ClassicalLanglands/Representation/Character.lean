import Canon.Comodule.Basic
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# The one-dimensional representations of a diagonalisable group

A character `χ` of the diagonalisable monoid `D(X) = Spec k[X]` is a representation of it on `k`.

## Main definitions

* `FDComod.character`: the representation of a character on the line `k`.
-/

open scoped TensorProduct

universe u v

noncomputable section

namespace FDComod

/-- The representation of `D(X) = Spec k[X]` on the line `k` through the character `χ`: the
coaction is `c ↦ c ⊗ χ`. For a torus `T` with character lattice `X` it is the one-dimensional
representation of weight `χ`.

See more: standard textbooks
Convention: characters are written additively, and `X` may be any additive commutative monoid, the source's case being the character lattice of a torus. -/
def character (k : Type u) [Field k] {X : Type v} [AddCommMonoid X] (χ : X) :
    FDComod k (AddMonoidAlgebra k X) where
  carrier := k
  coact := (TensorProduct.mk k k (AddMonoidAlgebra k X)).flip (AddMonoidAlgebra.single χ 1)
  coassoc := by
    apply LinearMap.ext_ring
    simp
  counit := by
    apply LinearMap.ext_ring
    simp

end FDComod
