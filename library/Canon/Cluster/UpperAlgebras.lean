import Canon.Cluster.XMutationRun
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Regular functions on a cluster Poisson variety and on `A_prin`

The regular functions on a cluster variety are the rational functions that are Laurent
polynomials in the coordinates of every seed.  They are taken here in the field of rational
functions of an initial seed torus, the seeds being reached by sequences of mutations.

## Main definitions

* `Cluster.xUpperAlgebra ε k`: the regular functions on the cluster Poisson variety of `ε`.
* `Cluster.principalARun ε ks z`: the cluster transformations of `A_prin`.
* `Cluster.aPrinUpperAlgebra ε k`: the regular functions on `A_prin`, the upper cluster algebra
  with principal coefficients.
-/

noncomputable section

open MvPolynomial

namespace Cluster

variable {I : Type*} [DecidableEq I]

/-- The **algebra of regular functions on the cluster Poisson variety** of the seed with the
matrix `ε`, over the field `k`: the rational functions in the coordinates `X i` that are, after
every sequence of mutations, Laurent polynomials in the coordinates of the seed that it leads to.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.4
See more: fock-goncharov-cluster-ensembles p.4
Convention: no frozen indices; relabellings of a seed leave its Laurent polynomials alone and are omitted. -/
def xUpperAlgebra (ε : Matrix I I ℤ) (k : Type*) [Field k] :
    Subalgebra k (FractionRing (MvPolynomial I k)) :=
  ⨅ ks : List I,
    let y := xMutationRun ε ks fun i =>
      algebraMap (MvPolynomial I k) (FractionRing (MvPolynomial I k)) (X i)
    Algebra.adjoin k (Set.range y ∪ Set.range fun i => (y i)⁻¹)

variable [Fintype I]

/-- The mutation of `A_prin` at `k`, on the coordinates `A i` and `t i`, the two summands. -/
def principalAMutation {K : Type*} [Field K] (ε : Matrix I I ℤ) (k : I) (z : I ⊕ I → K) :
    I ⊕ I → K :=
  Sum.elim
    (Function.update (z ∘ Sum.inl) k
      ((z (.inl k))⁻¹ * ((z (.inr k) * ∏ j, z (.inl j) ^ (ε k j).toNat) +
        ∏ j, z (.inl j) ^ (-ε k j).toNat)))
    fun i => if i = k then (z (.inr k))⁻¹ else z (.inr i) * z (.inr k) ^ (ε i k).toNat

/-- The **cluster transformation of `A_prin` for a sequence of mutations**, on the coordinates
`A i` and `t i`, the two summands of the index type.  One mutation at `k` changes `A k` to
`(t k * ∏ j, A j ^ [ε k j]₊ + ∏ j, A j ^ [-ε k j]₊) / A k`, keeps the other `A i`, and changes
`t k` to `(t k)⁻¹` and every other `t i` to `t i * t k ^ [ε i k]₊`; the first mutation of the
list comes first, each made with the matrix of the seed that it is applied to.

Two mutations at `k` are not the identity but an automorphism of the torus: `A k` is divided by
`t k`, and `t i` is multiplied by `t k ^ ε i k`.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.36
See more: goncharov-shen-donaldson-thomas-trasnsformations p.37
Convention: the coefficients t are those of the seed itself, the monomials that the source writes with a tilde over X; values are computed in any field and are junk at poles. -/
def principalARun {K : Type*} [Field K] :
    Matrix I I ℤ → List I → (I ⊕ I → K) → I ⊕ I → K
  | _, [], z => z
  | ε, k :: ks, z => principalARun (matrixMutation id ε k) ks (principalAMutation ε k z)

/-- The **upper cluster algebra with principal coefficients** of the seed with the matrix `ε`,
over the field `k`, which is the algebra of regular functions on `A_prin`: the rational functions
in `A i` and `t i` that are, after every sequence of mutations, Laurent polynomials in the
coordinates of the seed that it leads to.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.4
See more: goncharov-shen-donaldson-thomas-trasnsformations p.37
Convention: the coefficients are inverted; those of Fomin and Zelevinsky in a seed differ from these by monomials in the initial ones, so give the same algebra. -/
def aPrinUpperAlgebra (ε : Matrix I I ℤ) (k : Type*) [Field k] :
    Subalgebra k (FractionRing (MvPolynomial (I ⊕ I) k)) :=
  ⨅ ks : List I,
    let y := principalARun ε ks fun i =>
      algebraMap (MvPolynomial (I ⊕ I) k) (FractionRing (MvPolynomial (I ⊕ I) k)) (X i)
    Algebra.adjoin k (Set.range y ∪ Set.range fun i => (y i)⁻¹)

end Cluster

end
