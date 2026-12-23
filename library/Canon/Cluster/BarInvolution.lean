/-
The bar involution of the based quantum torus of a quantum seed.
-/
import Canon.Cluster.QuantumSeed
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# The bar involution of the quantum torus of a seed

Berenstein and Zelevinsky attach to a quantum seed over `ℤ[q ^ (± 1 / 2)]` the bar involution
of its based quantum torus: the additive map that fixes every monomial `M c` of the toric frame
and exchanges `q ^ (1 / 2)` with its inverse.  Cluster variables, the classes of simple
multicurves in the skein algebra of a marked surface and quantum theta functions are fixed by
it, and a non-zero element has at most one multiple by a power of `q ^ (1 / 2)` that is fixed.

The ground ring is the ring `ℤ[T;T⁻¹]` of Laurent polynomials, with `T` in the part of
`q ^ (1 / 2)`.

## Main definitions

* `Cluster.QuantumSeed.bar Sd`: the bar involution of the based quantum torus of the seed `Sd`,
  as a map of the ambient skew field that vanishes outside the torus.
-/

open scoped LaurentPolynomial

namespace Cluster.QuantumSeed

variable {v : ℤ[T;T⁻¹]ˣ} {K : Type*} [DivisionRing K] [Algebra ℤ[T;T⁻¹] K]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

open Classical in
/-- The *bar involution* of the based quantum torus of the quantum seed `Sd` over the Laurent
polynomials `ℤ[T;T⁻¹]`.  The monomials `M c` of the toric frame form a basis of the torus, and
the bar involution sends an element `∑ r c • M c` to `∑ r̄ c • M c`, where `r ↦ r̄` is the
automorphism of `ℤ[T;T⁻¹]` that exchanges `T` and `T⁻¹`.  So it is additive, it fixes the
monomials, and `T ^ r • M c ↦ T ^ (-r) • M c`.

See more: berenstein-zelevinsky-quantum-cluster p.19
Convention: the ground ring is the ring of Laurent polynomials with integer coefficients in one variable `T`, which stands for `q ^ (1 / 2)`; the involution is given as a map of the whole skew field, with the value `0` at every element outside the based quantum torus. -/
noncomputable def bar (Sd : QuantumSeed v K ex) (y : K) : K :=
  if h : y ∈ Submodule.span ℤ[T;T⁻¹] (Set.range Sd.M) then
    Finsupp.linearCombination ℤ[T;T⁻¹] Sd.M
      (Finsupp.mapRange LaurentPolynomial.invert (map_zero _)
        ((Module.Basis.span Sd.M_linearIndependent).repr ⟨y, h⟩))
  else 0

end Cluster.QuantumSeed
