import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Algebraic subsets of affine space

The affine space with coordinates indexed by a type `σ` over a field `k` is the function
type `σ → k`.  A subset is algebraic when it is cut out by polynomial equations.
-/

namespace AffineVariety

/-- A subset `V` of the affine space `σ → k` over a field `k` is an algebraic set when there
is a family `S` of polynomials in the variables `σ` whose set of common zeros is exactly `V`.
The index type `σ` is arbitrary; the classical case is `σ = Fin n`.

See more: frohman-gelca-lofaro-a-polynomial p.3 -/
def IsAlgebraicSet {k : Type*} [Field k] {σ : Type*} (V : Set (σ → k)) : Prop :=
  ∃ S : Set (MvPolynomial σ k), V = {x | ∀ p ∈ S, MvPolynomial.eval x p = 0}

end AffineVariety
