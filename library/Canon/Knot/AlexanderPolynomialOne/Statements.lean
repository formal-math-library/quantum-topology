/-
Knots with Alexander polynomial one bound discs with infinite cyclic complement: statement.
-/
import Canon.Alexander.Module
import Canon.Knot.Complement
import Canon.Knot.Sphere
import Canon.TopManifold.SliceDisc

/-!
# Knots with Alexander polynomial one

Freedman's theorem on knots of the `3`-sphere with trivial Alexander polynomial.

## Main statements

* `Knot.exists_sliceDisc_pi_one_int_of_isAlexanderPolynomial_one`: such a knot bounds a slice
  disc in the `4`-ball whose complement has infinite cyclic fundamental group.
-/

open scoped Manifold
open LaurentPolynomial Metric

namespace Knot

/-- **Freedman's theorem on Alexander polynomial one.**  Let `K` be a smooth knot in the unit
sphere `S³` of `ℝ⁴` such that `1` is an Alexander polynomial of its complement, so that all its
Alexander polynomials are units `± t ^ n`.  Then the image of `K` bounds a slice disc `D` in the
closed unit ball `B⁴`, that is, a locally flat proper disc, and the complement `B⁴ \ D` is path
connected with fundamental group isomorphic to `ℤ` at every base point.

Catalogue: qt-thm-w-step-alexander-polynomial-one-knots-are-slice -/
theorem exists_sliceDisc_pi_one_int_of_isAlexanderPolynomial_one
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : Alexander.IsAlexanderPolynomial ↥K.complement (1 : ℤ[T;T⁻¹])) :
    ∃ D : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1),
      TopManifold.IsSliceDisc D {p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} ∧
        PathConnectedSpace ↥Dᶜ ∧
        ∀ x : ↥Dᶜ, Nonempty (FundamentalGroup ↥Dᶜ x ≃* Multiplicative ℤ) :=
  sorry

end Knot
