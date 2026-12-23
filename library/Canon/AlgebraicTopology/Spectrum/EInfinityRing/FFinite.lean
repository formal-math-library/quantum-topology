import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.ZMod.Basic

universe u

variable (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) R]

/-- The Frobenius twist `R^{1/p}` of a commutative `𝔽_p`-algebra `R` (`p` prime): the same
commutative ring `R`, regarded as an `R`-algebra via the Frobenius `φ_R : R → R`,
`φ_R(x) = x ^ p` (restriction of scalars along `φ_R`). As a type it is `R`; the ring structure is
that of `R` and the `R`-algebra structure is the instance `PthRootAlgebra.instAlgebra`.
See more: Lurie, Elliptic Cohomology II, Notation 3.3.5.
Catalogue: ht-not-frobenius-twist. -/
def PthRootAlgebra (R : Type u) (_p : ℕ) : Type u := R

namespace PthRootAlgebra

/-- The Frobenius `φ_R : R → R`, `x ↦ x ^ p`, of a commutative `𝔽_p`-algebra `R` (`p` prime), as
a ring homomorphism. It is additive because `(p : R) = 0`, which holds in every `ZMod p`-algebra,
the zero ring included; when `CharP R p` it is Mathlib's `frobenius R p`.
See more: Lurie, Elliptic Cohomology II, Notation 3.3.5.
Catalogue: ht-not-frobenius-twist. -/
def frobeniusHom : R →+* R where
  __ := powMonoidHom p
  map_zero' := zero_pow (Fact.out : p.Prime).ne_zero
  map_add' x y := by
    have hp : (p : R) = 0 := by
      rw [← map_natCast (algebraMap (ZMod p) R), ZMod.natCast_self, map_zero]
    change (x + y) ^ p = x ^ p + y ^ p
    rw [add_pow_prime_eq (Fact.out : p.Prime) x y, hp, zero_mul, zero_mul, zero_mul, add_zero]

/-- The Frobenius twist `R^{1/p}` is a commutative ring: the ring `R` itself.
See more: Lurie, Elliptic Cohomology II, Notation 3.3.5.
Catalogue: ht-not-frobenius-twist. -/
instance instCommRing : CommRing (PthRootAlgebra R p) := inferInstanceAs (CommRing R)

/-- The `R`-algebra structure of the Frobenius twist `R^{1/p}`: `r • x = r ^ p * x`, i.e. the
structure map `R → R^{1/p}` is the Frobenius `φ_R`.
See more: Lurie, Elliptic Cohomology II, Notation 3.3.5.
Catalogue: ht-not-frobenius-twist. -/
instance instAlgebra : Algebra R (PthRootAlgebra R p) := (frobeniusHom R p).toAlgebra

/-- The identification of rings `R ≃ R^{1/p}`, `x ↦ x^{1/p}`: the identity of the underlying ring,
under which the structure map `R → R^{1/p}` sends `x` to `root x ^ p`, so that every element of
`R` has a `p`-th root in `R^{1/p}` (whence the notation).
See more: Lurie, Elliptic Cohomology II, Notation 3.3.5.
Catalogue: ht-not-frobenius-twist. -/
def root : R ≃+* PthRootAlgebra R p := RingEquiv.refl R

end PthRootAlgebra
