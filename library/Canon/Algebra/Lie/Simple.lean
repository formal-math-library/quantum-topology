/-
Simple Lie algebras.
-/
import Mathlib.Algebra.Lie.Abelian

/-!
# Simple Lie algebras

A Lie algebra is *simple* when it is not abelian and has no Lie ideals besides zero and itself.
The first condition excludes the Lie algebra of dimension one, whose bracket vanishes and which
has no other ideals either.

## Main definition

* `IsSimpleLieAlgebra R L`: the Lie algebra `L` over `R` is simple.
-/

/-- A Lie algebra `L` over a commutative ring `R` is simple when it is not abelian, that is, its
bracket is not identically zero, and each of its Lie ideals is the zero ideal or all of `L`.

See more: cdm-vassiliev-book p.463
See more: frenkel-langlands-loop-groups p.392
See more: cdm-vassiliev-book p.463
Convention: the scalars form any commutative ring and no finiteness is asked; the source considers Lie algebras of finite dimension over the complex numbers. -/
def IsSimpleLieAlgebra (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] : Prop :=
  ¬ IsLieAbelian L ∧ ∀ I : LieIdeal R L, I = ⊥ ∨ I = ⊤
