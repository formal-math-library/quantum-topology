/-
Algebras that are Azumaya over a set of closed points.
-/
import Mathlib.Algebra.Azumaya.Defs
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Spectrum.Maximal.Defs
import Mathlib.RingTheory.Spectrum.Prime.Defs
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Algebras that are Azumaya over a part of the spectrum

An algebra `A` over a commutative ring `R` is a sheaf of algebras on `Spec R`, with the stalks
`A_p`.

* `Algebra.IsAzumayaOver R A U`: this sheaf is Azumaya over the set `U` of closed points.
-/

open scoped TensorProduct

/-- The algebra `A` over the commutative ring `R`, as a sheaf of algebras on `Spec R`, is **Azumaya
over** the set `U` of closed points: at every prime ideal `p` contained in a maximal ideal that
belongs to `U`, the stalk `A_p` is an Azumaya algebra over the local ring `R_p`.  For an algebra
finite over a subring `R` of its centre, where `R` is finitely generated over an algebraically
closed field, this says that the fibre at every point of `U` is a matrix algebra
(`Algebra.isAzumayaOver_iff_fibre`).

When `R` is a finitely generated algebra over a field and `U` is open, these primes are the points of
the open subscheme of `Spec R` whose closed points are those of `U`.

See more: ganev-jordan-safronov p.6
See more: standard notion (Milne, Étale Cohomology, IV.2)
Convention: asked of the stalks; for a module `A` of finite presentation, as a coherent sheaf on a variety is, this is the same as asking it of the sections over small open sets. -/
def Algebra.IsAzumayaOver (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (U : Set (MaximalSpectrum R)) : Prop :=
  ∀ x ∈ U, ∀ p : PrimeSpectrum R, p.asIdeal ≤ x.asIdeal →
    IsAzumaya (Localization.AtPrime p.asIdeal) (Localization.AtPrime p.asIdeal ⊗[R] A)
