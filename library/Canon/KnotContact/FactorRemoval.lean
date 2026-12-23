/-
Removal of trivial factors from the polynomials of a knot.
-/
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Polynomial.Content

/-!
# Removal of trivial factors

The A-polynomial and the augmentation polynomial of a knot are compared after their trivial
factors are thrown away: either every irreducible factor outside a given class, together with all
multiplicities, or every factor free of a chosen variable.

## Main definitions

* `KnotContact.IsNontrivialPart keep a b`: `b` is the square-free part of `a` without the
  irreducible factors that `keep` rejects.
* `KnotContact.IsPartInvolvingVariable a b`: `b` is the polynomial `a` without the factors that
  are free of its variable.
-/

namespace KnotContact

/-- The element `b` is the non-trivial part of `a`, for the class `keep` of factors to be kept: it
is square-free and its irreducible divisors are those irreducible divisors of `a` that lie in
`keep`.  So `b` is the square-free part of `a` with every irreducible factor outside `keep`
discarded.

See more: standard notion (square-free part of a polynomial, some irreducible factors discarded)
Convention: meant for `a ≠ 0` in a factorial ring and a class `keep` closed under units, where `b` exists and is unique up to a unit; for the Q-deformed A-polynomial the kept factors are those involving both variables. -/
def IsNontrivialPart {R : Type*} [CommMonoidWithZero R] (keep : R → Prop) (a b : R) : Prop :=
  Squarefree b ∧ ∀ p : R, Irreducible p → (p ∣ b ↔ p ∣ a ∧ keep p)

/-- The polynomial `b` is `a` without the factors free of the variable: `a` is a coefficient
times `b`, and `b` has no coefficient factor, that is, it is primitive.

See more: standard notion (primitive part of a polynomial in one of its variables)
Convention: meant for `a ≠ 0` over a factorial ring, where `b` exists, is unique up to a unit and keeps every irreducible factor of positive degree with its multiplicity; the coefficient ring may itself be a polynomial ring in the other variables. -/
def IsPartInvolvingVariable {R : Type*} [CommSemiring R] (a b : Polynomial R) : Prop :=
  b.IsPrimitive ∧ ∃ c : R, a = Polynomial.C c * b

end KnotContact
