/-
Positivity of the universal pairing of closed three-manifolds.
-/
import Canon.Bordism.UniversalPairing.Statements
import Canon.Lemmas.UniversalPairing.Algebra
import Canon.Lemmas.UniversalPairing.ComponentClasses

/-!
# Positivity of the universal pairing of closed manifolds

Closed oriented manifolds embed in a free commutative monoid by counting their components of
each class, so the pairing of a combination with itself is a product in a polynomial ring.
-/

open scoped ComplexConjugate

noncomputable section

namespace BordismB

/-- In every dimension the pairing of a non-zero combination of closed manifolds with itself is
non-zero. -/
theorem closedUniversalPairing_self_ne_zero {n : ℕ} {x : DiffeoClass n →₀ ℂ} (hx : x ≠ 0) :
    closedUniversalPairing n x x ≠ 0 := by
  have h := UniversalPairing.sum_sum_single_ne_zero DiffeoClass.disjointUnion
    DiffeoClass.reverse DiffeoClass.componentCount DiffeoClass.componentCount_injective
    DiffeoClass.reverse_injective DiffeoClass.componentCount_disjointUnion hx
  convert h using 1
  simp [closedUniversalPairing, Finsupp.sum, LinearMap.sum_apply, Finset.smul_sum]

/-- The universal pairing of closed oriented three-manifolds is positive.

Route: the source derives the case of empty surface from unique prime decomposition and a lemma on
polynomial rings; here the decomposition into connected components suffices for the pairing by
disjoint union (`DiffeoClass.componentCount_injective`), and the lemma on polynomial rings is
`UniversalPairing.sum_sum_single_ne_zero`, proved by absence of zero divisors. -/
theorem closedUniversalPairing_positive_proved (x : DiffeoClass 3 →₀ ℂ) (hx : x ≠ 0) :
    closedUniversalPairing 3 x x ≠ 0 :=
  closedUniversalPairing_self_ne_zero hx

end BordismB
