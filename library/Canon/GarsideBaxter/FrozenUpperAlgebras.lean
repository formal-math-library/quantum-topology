import Canon.Cluster.UpperAlgebras

/-!
# Regular functions on cluster varieties with frozen indices

For a seed with the exchange matrix `ε` on all indices and a set `ex` of exchangeable ones, the
mutations take place in `ex` only, and the coordinates of the frozen indices are inverted.

## Main definitions

* `GarsideBaxter.frozenXUpperAlgebra ε ex k`: the regular functions on the cluster Poisson
  variety.
* `GarsideBaxter.frozenAPrinUpperAlgebra ε ex k`: those on `A_prin`, the upper cluster algebra
  with principal coefficients.
-/

noncomputable section

open MvPolynomial

namespace GarsideBaxter

variable {J : Type*} [DecidableEq J]

/-- The **regular functions on the cluster Poisson variety** of a seed with the matrix `ε` and
the exchangeable indices `ex`: the rational functions in all `X i` that are Laurent polynomials
in the coordinates of every seed reached by mutations in `ex`.

See more: fock-goncharov-cluster-ensembles p.4
See more: goncharov-shen-donaldson-thomas-trasnsformations p.4
Convention: the coordinates of frozen indices are inverted, every seed being a torus in all coordinates; relabellings are omitted; with no frozen index it is `Cluster.xUpperAlgebra`. -/
def frozenXUpperAlgebra (ε : Matrix J J ℤ) (ex : Finset J) (k : Type*) [Field k] :
    Subalgebra k (FractionRing (MvPolynomial J k)) :=
  ⨅ ks : List ex,
    let y := Cluster.xMutationRun ε (ks.map Subtype.val) fun i =>
      algebraMap (MvPolynomial J k) (FractionRing (MvPolynomial J k)) (X i)
    Algebra.adjoin k (Set.range y ∪ Set.range fun i => (y i)⁻¹)

variable [Fintype J]

/-- The **upper cluster algebra with principal coefficients** of a seed with the matrix `ε` and
the exchangeable indices `ex`, the algebra of regular functions on its `A_prin`: the rational
functions in `A i` and `t i`, for all indices `i`, that are Laurent polynomials in the
coordinates of every seed reached by mutations in `ex`.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.4
See more: goncharov-shen-donaldson-thomas-trasnsformations p.36
See more: goncharov-shen-donaldson-thomas-trasnsformations p.37
Convention: every index, frozen or not, has a variable `A i` and a coefficient `t i`; frozen variables and coefficients are inverted; the `t` are those of each seed, as in `Cluster.principalARun`; with no frozen index it is `Cluster.aPrinUpperAlgebra`. -/
def frozenAPrinUpperAlgebra (ε : Matrix J J ℤ) (ex : Finset J) (k : Type*) [Field k] :
    Subalgebra k (FractionRing (MvPolynomial (J ⊕ J) k)) :=
  ⨅ ks : List ex,
    let y := Cluster.principalARun ε (ks.map Subtype.val) fun i =>
      algebraMap (MvPolynomial (J ⊕ J) k) (FractionRing (MvPolynomial (J ⊕ J) k)) (X i)
    Algebra.adjoin k (Set.range y ∪ Set.range fun i => (y i)⁻¹)

end GarsideBaxter

end
