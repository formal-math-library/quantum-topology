import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Finite direct sums of full matrix algebras

Up to `*`-isomorphism these are all the finite-dimensional C*-algebras.

## Main definition

* `MultiMatrixAlgebra d`: the complex `*`-algebra `⊕ i, M_{d i}(ℂ)`.
-/

/-- The finite-dimensional C*-algebra `M_{d 0}(ℂ) ⊕ ⋯ ⊕ M_{d (m-1)}(ℂ)`, the finite direct sum
of full complex matrix algebras of the sizes `d i`, with sums, products, scalars and the star
taken blockwise, the star of a block being its conjugate transpose. Every finite-dimensional
C*-algebra is `*`-isomorphic to one of these.

See more: banica-principles-operator-algebras p.115
Convention: the base field is ℂ; a size may be zero, its block being then the zero algebra, and leaving such blocks out gives a *-isomorphic algebra. -/
abbrev MultiMatrixAlgebra {m : ℕ} (d : Fin m → ℕ) : Type :=
  ∀ i : Fin m, Matrix (Fin (d i)) (Fin (d i)) ℂ
