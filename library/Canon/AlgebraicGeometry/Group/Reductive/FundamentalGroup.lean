import Canon.LinearAlgebra.RootSystem.GoodPrime
import Mathlib.Algebra.BigOperators.Finprod

noncomputable section

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic] [CharZero R] (b : P.Base)

/-- The product `N_G` of the bad primes of `G`: `N_G = ∏_{p ∈ B} p`, where `B` is the set of
primes `p` that are not very good for the root datum of `G` with base `b`. A prime is very good
when it divides no nonzero coefficient of a highest root and does not divide the determinant of
the Cartan matrix. Explicitly, `B` consists of the divisors of `n + 1` for type `A_n`, of `2` for
the other classical types, of `2, 3` for the exceptional types other than `E₈`, and of `2, 3, 5`
for `E₈`; for a product of simple factors it is the union. Each bad prime occurs once, so
`N_{SL₂ × SL₂} = 2`. For a torus `B = ∅` and `N_G = 1`.
See more: ben-zvi-sakellaridis-venkatesh-relative, equation (3.41), Remark 3.9.4.
Catalogue: rt-not-ng-product-bad-primes-g. -/
def badPrimeProduct [Finite ι] [DecidableEq ι] : ℕ :=
  ∏ᶠ p ∈ {p : ℕ | p.Prime ∧ ¬ b.IsVeryGoodPrime p}, p

end RootPairing.Base
