import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum
import Canon.FurtherNotions.OrthogonalRing

/-!
# Commutative ring spectra

A spectrum with a multiplication that is associative and commutative up to coherent homotopy is an
`E_∞`-ring. Orthogonal spectra have a smash product, and their strictly commutative rings are as
good: up to homotopy every `E_∞`-ring is one.

## Main definitions

* `FurtherNotions.CommutativeRingSpectrum`: the category of commutative orthogonal ring spectra.
-/

open CategoryTheory

namespace FurtherNotions

/-- The orthogonal ring spectrum `A` is commutative: its products `A_n × A_m → A_{n+m}` and
`A_m × A_n → A_{m+n}` agree up to the exchange of the two blocks of coordinates. -/
def IsCommutativeRing : ObjectProperty OrthogonalRing :=
  fun A => ∀ n m k (h : n + m = k) (h' : m + n = k) x y,
    A.μ n m k h x y = A.act k (OrthogonalSpectrum.blockSwap n m k h) (A.μ m n k h' y x)

/-- The category of commutative ring spectra, or `E_∞`-rings. Its objects are the commutative
orthogonal ring spectra and its morphisms are the maps of ring spectra. For a ring `A` with
compactly generated weak Hausdorff levels, as in the source, commutativity says that the
multiplication `μ : A ∧ A → A` satisfies `μ ∘ τ = μ`, where `τ` exchanges the factors:
`ComplementaryLemmas.exists_commutativeRingSpectrum_iff`. With such levels these rings are the commutative
monoids for the smash product (`OrthogonalSpectrum.SmashMonoidal.exists_equivalence_commMon`).

See more: schwede-global-homotopy-theory p.363, mmss-diagram-spectra p.6
Convention: `E_∞`-rings are taken in the form of commutative orthogonal ring spectra. -/
abbrev CommutativeRingSpectrum : Type 1 := IsCommutativeRing.FullSubcategory

end FurtherNotions
