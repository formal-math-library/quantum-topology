import Canon.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.RingTheory.TensorProduct.Basic

open scoped TensorProduct

universe u v

namespace Field

variable (k : Type u) (L : Type v) [Field k] [Field L] [Algebra k L]

/-- A field extension `L/k`, not necessarily algebraic, is *separable* if the ring `L ⊗[k] k'` is
reduced for every field extension `k'` of `k`. For algebraic `L/k` this agrees with the usual
notion `Algebra.IsSeparable k L` (every element has a separable minimal polynomial).

The extensions `k'` range over the fields in the universe of `k`. This loses nothing: the
condition for every `k'` is equivalent to the condition for the single extension
`k' = AlgebraicClosure k`, which lies in that universe.

Original citation: Poonen, Rational Points on Varieties, Definition 2.2.15.
See more: Stacks Project, Commutative Algebra, Lemma 10.44.2; Definitions 10.42.1, 10.43.1.
Catalogue: nt-def-separable-field-extension. -/
def IsSeparableExtension : Prop :=
  ∀ (k' : Type u) [Field k'] [Algebra k k'], IsReduced (L ⊗[k] k')

/-- A field extension `L/k`, not necessarily algebraic, is *primary* if the largest separable
algebraic extension of `k` contained in `L`, the relative separable closure
`separableClosure k L` of `k` in `L`, is `k` itself. Purely inseparable algebraic extensions are
primary, and so are purely transcendental extensions.

Original citation: Poonen, Rational Points on Varieties, Definition 2.2.18.
See more: Wikipedia, Primary extension.
Catalogue: nt-def-primary-field-extension. -/
def IsPrimaryExtension : Prop :=
  separableClosure k L = ⊥

end Field
