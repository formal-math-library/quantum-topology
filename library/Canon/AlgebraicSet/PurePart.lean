import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-!
# The part of pure dimension `d` of an affine algebraic set

For a field `K` and a subset `V` of the affine space `σ → K`, the Zariski closure of `V` is the
zero locus of the vanishing ideal of `V`, and its irreducible components are the zero loci of the
minimal primes `P` of that ideal; the component of `P` has dimension the Krull dimension of the
coordinate ring `K[σ] ⧸ P`.

## Main definition

* `MvPolynomial.purePart K d V`: the union of the irreducible components of dimension `d` of the
  Zariski closure of `V`.
-/

namespace MvPolynomial

variable {σ : Type*} (K : Type*) [Field K]

/-- The part of pure dimension `d` of an affine algebraic set: the union of the irreducible
components of dimension `d` of the Zariski closure of `V ⊆ σ → K`. The components are the zero
loci of the minimal primes `P` of the vanishing ideal of `V`, and the dimension of a component is
the Krull dimension of `K[σ] ⧸ P`. For a plane algebraic set (`σ = Fin 2`) the part `V₁` that is
a union of curves is `purePart K 1 V`.

See more: garoufalidis-characteristic-deformation p.4; le-colored-jones-a-polynomial p.11
Convention: for a set `V` that is not Zariski closed, the components are those of its closure. -/
def purePart (d : ℕ) (V : Set (σ → K)) : Set (σ → K) :=
  ⋃ P ∈ {P ∈ (vanishingIdeal K V).minimalPrimes | ringKrullDim (MvPolynomial σ K ⧸ P) = d},
    zeroLocus K P

end MvPolynomial
