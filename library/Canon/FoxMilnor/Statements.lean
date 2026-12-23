/-
The Fox–Milnor theorem on the Alexander polynomial of a topologically slice knot.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Canon.TopManifold.SliceDisc
import Canon.Alexander.Module
import Canon.TopManifold.HomologyBall

/-!
# The Fox–Milnor theorem: statements

A knot in the boundary of an integral homology `4`-ball that bounds a locally flat disc in the
ball has an Alexander polynomial of the form `± t ^ k * f(t) * f(t⁻¹)` with `f(1) = ± 1`.
-/

open scoped Manifold
open LaurentPolynomial

namespace FoxMilnor

/-- **Fox–Milnor theorem** (Friedl–Nagel–Orson–Powell, Theorem 15.2).  Let `X` be an integral
homology `4`-ball: a compact `4`-manifold with boundary, in the topological category, with the
integral homology of a point.  Its boundary `Y = ∂X` is then an integral homology `3`-sphere;
nothing is assumed about `Y`.  Let `K` be a knot in `Y`, a locally flat embedding of the circle,
that is topologically slice in `X`, i.e. whose image bounds a locally flat proper disc in `X`.
Then every Alexander polynomial `Δ` of `K`, that is, of the complement of its image in `Y`, equals
`± t ^ k * f(t) * f(t⁻¹)` for some integer `k` and some integral Laurent polynomial `f` with
`f(1) = ± 1`.

Catalogue: qt-thm-fox-milnor-theorem
First proved or stated (we believe): Fox, Milnor (1966), Singularities of 2-spheres in 4-space and cobordism of knots; Friedl, Nagel, Orson, Powell (2019), A survey of the foundations of four-manifold theory in the topological category [topological case in homology balls]. -/
theorem fox_milnor {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (hX : TopManifold.IsIntegralHomologyBall 4 X)
    (K : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → (𝓡∂ 4).boundary X)
    (hK : TopManifold.IsLocallyFlatKnot K)
    (hslice : TopManifold.IsTopologicallySlice (Set.range fun t => (K t : X)))
    (Δ : ℤ[T;T⁻¹]) (hΔ : Alexander.IsAlexanderPolynomial ↥(Set.range K)ᶜ Δ) :
    ∃ (k : ℤ) (f : ℤ[T;T⁻¹]),
      (eval₂ (RingHom.id ℤ) 1 f = 1 ∨ eval₂ (RingHom.id ℤ) 1 f = -1) ∧
        (Δ = T k * f * invert f ∨ Δ = -(T k * f * invert f)) := sorry

/-- **Fox–Milnor theorem for knots in the `3`-sphere** (Friedl–Nagel–Orson–Powell,
Theorem 15.2 for `Y = S³`, `X = B⁴`).  Let `K` be a knot in the unit sphere `S³` of `ℝ⁴`, the
boundary of the closed unit ball `B⁴`: a locally flat embedding of the circle in `S³`.  Suppose
that `K` is topologically slice: its image bounds a locally flat proper disc in `B⁴`.  Then for
every Alexander polynomial `Δ` of `K`, that is, of the complement of its image in `S³`, there is
an integral Laurent polynomial `f` with `f(1) = ± 1` such that `Δ` and `f(t) * f(t⁻¹)` agree up to
multiplication by a unit `± t ^ n`.

Catalogue: qt-thm-fox-milnor-theorem-topologically-slice
First proved or stated (we believe): Fox–Milnor (1966), Singularities of 2-spheres in 4-space and cobordism of knots; topological case written out by Friedl, Nagel, Orson, Powell (2019). -/
theorem fox_milnor_sphere
    (K : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hK : TopManifold.IsLocallyFlatKnot K)
    (hslice : TopManifold.IsTopologicallySlice
      ({p | ∃ t, (K t : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (Δ : ℤ[T;T⁻¹]) (hΔ : Alexander.IsAlexanderPolynomial ↥(Set.range K)ᶜ Δ) :
    ∃ f : ℤ[T;T⁻¹],
      (eval₂ (RingHom.id ℤ) 1 f = 1 ∨ eval₂ (RingHom.id ℤ) 1 f = -1) ∧
        ∃ n : ℤ, Δ = T n * (f * invert f) ∨ Δ = -(T n * (f * invert f)) := sorry

/-- **The determinant of a topologically slice knot is the square of an odd integer**
(Beke–Hayden, Corollary 3.16, sharpened by the parity of the root).  Let `K` be a knot in the unit
sphere `S³` of `ℝ⁴`, a locally flat embedding of the circle, that is topologically slice: its
image bounds a locally flat proper disc in the closed unit ball `B⁴`.  The determinant of `K` is
the absolute value `|Δ(-1)|` of an Alexander polynomial `Δ` of `K`, that is, of the complement of
its image in `S³`, at `t = -1`; it is the same for all Alexander polynomials of `K`, which differ
by units `± t ^ n` and by the substitution `t ↦ t⁻¹`.  The claim is that this integer is `m ^ 2`
for an odd integer `m`.

Catalogue: qt-cor-determinant-of-a-slice-knot-is-a-square
First proved or stated (we believe): Fox, Milnor (1966), Singularities of 2-spheres in 4-space and cobordism of knots [result is a direct consequence]; Beke, Hayden (2025), A knot-theoretic tour of dimension four [stated as a square]. -/
theorem determinant_eq_odd_sq_of_isTopologicallySlice
    (K : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hK : TopManifold.IsLocallyFlatKnot K)
    (hslice : TopManifold.IsTopologicallySlice
      ({p | ∃ t, (K t : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)))
    (Δ : ℤ[T;T⁻¹]) (hΔ : Alexander.IsAlexanderPolynomial ↥(Set.range K)ᶜ Δ) :
    ∃ m : ℤ, Odd m ∧ |eval₂ (RingHom.id ℤ) (-1) Δ| = m ^ 2 := sorry

end FoxMilnor
