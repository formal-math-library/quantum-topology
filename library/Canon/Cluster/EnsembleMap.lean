import Canon.Cluster.CoordinateSeed
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Data.Rat.Floor

/-!
# The cluster ensemble map of a seed

Let `i = (I, I₀, ε, d)` be a seed in coordinate form all of whose values `ε_kj` are integers. Its
seed `A`-torus `A_i`, with cluster coordinates `A_j`, and its seed `X`-torus `X_i`, with cluster
coordinates `X_k`, are both the split torus `(G_m)^I` with one coordinate for each element of `I`.
The cluster ensemble map `p_i : A_i → X_i` is the map of tori under which the coordinate `X_k`
pulls back to the monomial `∏_j A_j ^ ε_kj`.

The split torus is taken over `ℤ`: it is the spectrum of the ring `ℤ[ℤ^I]` of Laurent polynomials
in variables indexed by `I`, that is, of the group ring of the lattice `I →₀ ℤ` of exponents, in
which the coordinate of index `k` is the monomial of the basis vector `e_k`.

## Main definitions

* `Cluster.splitTorus I`: the split torus `(G_m)^I` over `ℤ`.
* `Cluster.CoordinateSeed.ensembleMap`: the map `p_i : A_i → X_i`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace Cluster

/-- The split torus `(G_m)^I` over `ℤ` with one coordinate for each element of `I`: the spectrum
of the ring of Laurent polynomials with integer coefficients in variables indexed by `I`, which
is the group ring `ℤ[I →₀ ℤ]` of the lattice of exponents. The coordinate of index `k` is the
monomial of the basis vector `Finsupp.single k 1`. -/
abbrev splitTorus (I : Type u) : Scheme.{u} :=
  Spec (CommRingCat.of (AddMonoidAlgebra ℤ (I →₀ ℤ)))

namespace CoordinateSeed

variable {I : Type u} [Finite I] (s : CoordinateSeed I)

/-- The integer part `⌊ε_kj⌋` of the value `ε_kj` of the exchange function of a seed. It is
`ε_kj` itself when that value is an integer. -/
def exponent (k j : I) : ℤ := ⌊s.ε k j⌋

/-- The homomorphism of lattices of exponents that sends the basis vector `e_k` to
`∑_j ε_kj e_j`, the vector of exponents of the monomial `∏_j A_j ^ ε_kj`. -/
def ensembleCharacter : (I →₀ ℤ) →+ (I →₀ ℤ) :=
  Finsupp.liftAddHom fun k => zmultiplesHom (I →₀ ℤ) (Finsupp.equivFunOnFinite.symm (s.exponent k))

/-- The homomorphism of rings of Laurent polynomials that sends the variable of index `k` to the
monomial `∏_j A_j ^ ε_kj`, and more generally the monomial with exponents `v` to the monomial
with exponents `ensembleCharacter v`. -/
def ensemblePullback : AddMonoidAlgebra ℤ (I →₀ ℤ) →+* AddMonoidAlgebra ℤ (I →₀ ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ s.ensembleCharacter

/-- The cluster ensemble map `p_i : A_i → X_i` of a seed `i = (I, I₀, ε, d)` all of whose values
`ε_kj` are integers. It goes from the seed `A`-torus, with cluster coordinates `A_j`, to the seed
`X`-torus, with cluster coordinates `X_k`; both are the split torus `(G_m)^I`, with one
coordinate for each element of `I`. It is the morphism under which the coordinate `X_k` pulls
back, for every `k`, to the product `∏_j A_j ^ ε_kj` over all `j` in `I`.

See more: fock-goncharov-cluster-ensembles p.16
See more: fock-goncharov-cluster-ensembles p.6
Convention: the tori are taken over `ℤ`, as spectra of rings of Laurent polynomials; where a value `ε_kj` is not an integer, which the source excludes and which can happen only for `k` and `j` both frozen, the exponent of `A_j` is the integer part `⌊ε_kj⌋`. -/
def ensembleMap : splitTorus I ⟶ splitTorus I :=
  Spec.map (CommRingCat.ofHom s.ensemblePullback)

end CoordinateSeed

end Cluster
