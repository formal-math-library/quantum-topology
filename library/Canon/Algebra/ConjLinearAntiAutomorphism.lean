import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Star.Basic

/-!
# Conjugate-linear anti-automorphisms

A star operation on an algebra over a field with a conjugation, such as `ℂ`, is an involutive
map of the following kind; the notion itself does not ask for involutivity, so that it can be
used where involutivity is a conclusion.

## Main definition

* `Algebra.IsConjLinearAntiAutomorphism s`: the map `s` is a conjugate-linear anti-automorphism.
-/

namespace Algebra

variable {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [Algebra R A]

/-- The map `s` is a *conjugate-linear anti-automorphism* of the `R`-algebra `A`: it is bijective,
additive, sends `c • x` to `c̄ • s x`, where `c̄` is the conjugate of the scalar `c`, and reverses
products, `s (x * y) = s y * s x`.

See more: standard textbooks -/
def IsConjLinearAntiAutomorphism (s : A → A) : Prop :=
  Function.Bijective s ∧ (∀ x y, s (x + y) = s x + s y) ∧
    (∀ (c : R) (x : A), s (c • x) = starRingEnd R c • s x) ∧
    ∀ x y, s (x * y) = s y * s x

end Algebra
