/-
The Fox–Milnor obstruction to a knot being concordant to the unknot.
-/
import Canon.Knot.Concordance
import Canon.Knot.Standard
import Canon.Knot.Sphere
import Canon.TopManifold.SliceDisc
import Canon.Alexander.Module

/-!
# The Fox–Milnor obstruction in the knot concordance group: statement

An oriented knot in the `3`-sphere whose Alexander polynomial is not of the form
`± t ^ k * f(t) * f(t⁻¹)` is not concordant to the unknot, and is not slice.
-/

open scoped Manifold
open LaurentPolynomial

namespace FoxMilnor

/-- **The Fox–Milnor obstruction in the knot concordance group.**  Let `K` be an oriented knot in
the unit sphere `S³` of `ℝ⁴` (a parametrized knot) and `Δ` an Alexander polynomial of `K`, that
is, of the complement of `K` in `S³`.

Suppose that `Δ` is not `± t ^ k * f(t) * f(t⁻¹)` for any integer `k` and any integral Laurent
polynomial `f`.  Then `K` is not concordant to the unknot, and `K` is not slice, even
topologically: it bounds no locally flat proper disc in the closed unit ball `B⁴`.

The same two conclusions hold whenever the determinant `|Δ(-1)|` of `K` is not the square of an
integer.

Concordance is an equivalence relation, and the class of the unknot is the identity element of
the knot concordance group (the concordance classes of knots, with the operation induced by
connected sum).  So the first conclusion is the source's: the concordance class of `K` is not
the identity element of that group.

Here the unknot of `S³` is the image of the round circle of `ℝ³` under the inverse stereographic
projection, and concordance is smooth concordance in `S³ × [0, 1]`.

Convention: the conclusion that the concordance class of `K` is not the identity element of the knot concordance group is stated in the equivalent form that the source gives: `K` is not concordant to the unknot.
Catalogue: qt-cor-alexander-polynomial-obstructs-concordance
First proved or stated (we believe): Fox, Milnor (1966), Singularities of 2-spheres in 4-space and cobordism of knots. -/
theorem not_concordant_unknot_of_no_factorization
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (Δ : ℤ[T;T⁻¹]) (hΔ : Alexander.IsAlexanderPolynomial ↥(K.carrier)ᶜ Δ) :
    ((¬ ∃ (f : ℤ[T;T⁻¹]) (k : ℤ), Δ = T k * f * invert f ∨ Δ = -(T k * f * invert f)) →
        ¬ Knot.Concordant K Knot.unknot.toSphere ∧
        ¬ TopManifold.IsTopologicallySlice
          ({p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} :
            Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))) ∧
      (¬ IsSquare |eval₂ (RingHom.id ℤ) (-1) Δ| →
        ¬ Knot.Concordant K Knot.unknot.toSphere ∧
        ¬ TopManifold.IsTopologicallySlice
          ({p | ∃ q ∈ K.carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} :
            Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))) := sorry

end FoxMilnor
