import Canon.Braid.Perm
import Canon.Lemmas.Braid.Singular

/-!
# Vassiliev invariants of braids

Singular braids carry a permutation and a number of double points, and they are resolved into
the group ring of the braid group by reading each double point as the positive crossing minus the
negative one. An invariant of the braids with a given permutation is a Vassiliev invariant of
order at most `k` when its extension to singular braids by this rule vanishes on the singular
braids with that permutation and more than `k` double points.

## Main definitions

* `Braid.SingularBraidMonoid.toPerm`: the permutation of a singular braid.
* `Braid.SingularBraidMonoid.doublePoints`: the number of double points of a singular braid.
* `Braid.SingularBraidMonoid.desingularize`: the desingularization map into the group ring.
* `Braid.IsVassilievOn`: Vassiliev invariants of order at most `k` on a permutation class.
-/

namespace Braid

namespace SingularBraidMonoid

/-- The braid obtained from a singular braid by replacing each double point `τ_i` with the
power `σ_i ^ k` of the crossing: the positive resolution for `k = 1`, the negative one for
`k = -1`. -/
def resolve (n : ℕ) (k : ℤ) : SingularBraidMonoid n →* BraidGroup n :=
  lift (MonoidHom.id (BraidGroup n)) (fun i => BraidGroup.σ i ^ k) (rel_zpow n k)

/-- The permutation of a singular braid on `n` strands: the elementary singular braid `τ_i`, like
the crossing `σ_i`, exchanges the neighbouring points `i` and `i + 1`. It is the permutation of
the braid that results when every double point is resolved into a positive crossing.

See more: standard textbooks
Convention: as for `Braid.BraidGroup.toPerm`, points are numbered from 0 and permutations multiply by composition. -/
def toPerm (n : ℕ) : SingularBraidMonoid n →* Equiv.Perm (Fin n) :=
  (BraidGroup.toPerm n).comp (resolve n 1)

/-- The number of double points, as a homomorphism to the natural numbers written
multiplicatively: braids have none, and each elementary singular braid has one. -/
def doublePointsHom (n : ℕ) : SingularBraidMonoid n →* Multiplicative ℕ :=
  lift 1 (fun _ => Multiplicative.ofAdd 1) (rel_const n _)

/-- The number of double points of a singular braid: the number of letters `τ_i` in any word
that represents it.

See more: cdm-vassiliev-book p.363 -/
def doublePoints {n : ℕ} (x : SingularBraidMonoid n) : ℕ :=
  Multiplicative.toAdd (doublePointsHom n x)

/-- The multiplicative map from singular braids to the group ring `R[B_n]` that sends a braid to
itself and the elementary singular braid `τ_i` to the combination `a σ_i + b σ_i⁻¹`. -/
noncomputable def resolution (R : Type*) [CommRing R] (n : ℕ) (a b : R) :
    SingularBraidMonoid n →* MonoidAlgebra R (BraidGroup n) :=
  lift (MonoidAlgebra.of R (BraidGroup n))
    (fun i => MonoidAlgebra.single (BraidGroup.σ i) a + MonoidAlgebra.single (BraidGroup.σ i)⁻¹ b)
    (rel_resolution R n a b)

/-- The desingularization map from the singular braid monoid to the group ring `R[B_n]` of the
braid group: the multiplicative map that sends a braid to itself and the elementary singular
braid `τ_i` to `σ_i - σ_i⁻¹`, so that each double point is read as the positive crossing minus
the negative crossing.

See more: birman-brendle-braids-survey p.79
Convention: coefficients lie in any commutative ring `R`; the source takes the integers. -/
noncomputable def desingularize (R : Type*) [CommRing R] (n : ℕ) :
    SingularBraidMonoid n →* MonoidAlgebra R (BraidGroup n) :=
  resolution R n 1 (-1)

end SingularBraidMonoid

/-- The extension of a function `v` on braids, with values in an abelian group, to singular
braids by the Vassiliev skein relation: the value on a singular braid is the integral linear
combination of the values of `v` whose coefficients are those of its desingularization. -/
noncomputable def skeinExtension {n : ℕ} {A : Type*} [AddCommGroup A] (v : BraidGroup n → A)
    (x : SingularBraidMonoid n) : A :=
  Finsupp.linearCombination ℤ v (SingularBraidMonoid.desingularize ℤ n x).coeff

/-- A function `v` on the braid group `B_n`, with values in an abelian group, is a Vassiliev
invariant of order at most `k` of the braids with permutation `s` when its extension to singular
braids by the Vassiliev skein relation vanishes on every singular braid with permutation `s` and
more than `k` double points.

See more: cdm-vassiliev-book p.93 ; cdm-vassiliev-book p.365
Convention: `v` is given on all of `B_n`, and only its values on the braids with permutation `s` enter. -/
def IsVassilievOn {n : ℕ} {A : Type*} [AddCommGroup A] (s : Equiv.Perm (Fin n)) (k : ℕ)
    (v : BraidGroup n → A) : Prop :=
  ∀ x : SingularBraidMonoid n, SingularBraidMonoid.toPerm n x = s →
    k < x.doublePoints → skeinExtension v x = 0

end Braid
