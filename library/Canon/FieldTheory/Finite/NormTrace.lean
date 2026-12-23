import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.Norm.Defs
import Mathlib.RingTheory.Trace.Defs

open Polynomial

namespace Algebra

variable (R : Type*) {S : Type*} [CommRing R] [Ring S] [Algebra R S] [Module.Free R S]
  [Module.Finite R S]

/-- The characteristic polynomial `χ` of an element `x` of a finite free `R`-algebra `S`: the
characteristic polynomial `det(X − m_x)` of the `R`-linear map `m_x : S → S`, `y ↦ x y`. It is
monic of degree `Module.finrank R S`. For a finite extension `E` of degree `l` of a finite
field `F` with Frobenius `σ`, it is Shoup's `χ = ∏_{i<l} (X − σ^i(α)) ∈ F[X]`, the
characteristic polynomial of `α` from `E` to `F`. It equals `φ^{l/k}` with `φ` the minimal
polynomial of `α` over `F`, and for `α ∈ F` it is `(X − α)^l`.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, §19.4, unnumbered
(p. 518).
Catalogue: nt-def-characteristic-polynomial-finite-field-extension. -/
noncomputable def charpoly (x : S) : R[X] :=
  (Algebra.lmul R S x).charpoly

/-- The characteristic polynomial of `x` is the characteristic polynomial of the `R`-linear map
`y ↦ x y`.

See more: Shoup, A Computational Introduction to Number Theory and Algebra, §19.4, unnumbered
(p. 518).
Catalogue: nt-def-characteristic-polynomial-finite-field-extension. -/
@[simp] theorem charpoly_eq_lmul_charpoly (x : S) :
    charpoly R x = (Algebra.lmul R S x).charpoly :=
  rfl

end Algebra
