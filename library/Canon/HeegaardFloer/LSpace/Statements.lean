/-
Knots with positive surgeries that are L-spaces: statements.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.DehnSurgery.Knot
import Canon.Grid.Homology
import Canon.Grid.Link
import Canon.HeegaardFloer.LSpace
import Canon.Knot.Complement
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Knots with L-space surgeries

Consequences of the structure theorem of Ozsváth and Szabó for the knot Floer homology of a knot
`K` of the three-sphere with a surgery `S³_p(K)`, `p ≥ 1`, that is an L-space: each Alexander
grading of the hat knot Floer homology has dimension at most one, and the coefficients of the
normalised Alexander polynomial are `0` or `±1`, alternate in sign and begin with `+1` at the top.

The surgery is any manifold `Y` with `DehnSurgery.IsKnotFilling T p 1 Y`, for any zero-framed
tube `T` of the knot.  The hat knot Floer homology over the field with two elements is read in
its combinatorial form on the grid diagrams of the knot.

## Main statements

* `HeegaardFloer.finrank_hatKnotFloer_le_one_of_isLSpace_knotFilling`
* `HeegaardFloer.alexander_coeff_mem_of_isLSpace_knotFilling`
* `HeegaardFloer.alexander_coeff_mul_neg_of_isLSpace_knotFilling`
* `HeegaardFloer.alexander_coeff_top_eq_one_of_isLSpace_knotFilling`
-/

namespace HeegaardFloer

open scoped Manifold ContDiff DirectSum LaurentPolynomial

universe u

/-- Let `K` be a knot in the three-sphere with an L-space `S³_p(K)` among its surgeries with
integer slope `p ≥ 1`.  Then `K` has a grid diagram, and for every grid diagram `G` of `K`, every
column `i` and every Alexander grading `j`, the hat knot Floer homology over the field with two
elements in grading `j`, the sum over all Maslov gradings `d` of the grid homology of `G` with the
variable of the column `i` set to zero, is finite-dimensional of dimension at most one.

Catalogue: qt-thm-w-knot-floer-homology-of-l-space-knots-has-rank-at

Convention: the hat knot Floer homology is the combinatorial one of a grid diagram, with all signs `1` over the field with two elements and the variable of one column set to zero; the claim is for every diagram and column.
First proved or stated (we believe): Ozsváth, Szabó (2003), On knot Floer homology and lens space surgeries. -/
theorem finrank_hatKnotFloer_le_one_of_isLSpace_knotFilling
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (p : ℤ) (hp : 1 ≤ p) (Y : Type u) [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hY : DehnSurgery.IsKnotFilling T p 1 Y) (hL : IsLSpace Y) :
    (∃ (n : ℕ) (G : Grid.Diagram n), G.Presents K) ∧
      ∀ (n : ℕ) (G : Grid.Diagram n), G.Presents K → ∀ (i : Fin n) (j : ℤ),
        Module.Finite (ZMod 2)
            (⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (j : ℚ)) ∧
          Module.finrank (ZMod 2)
            (⨁ d : ℤ, G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (j : ℚ)) ≤ 1 :=
  sorry

/-- Let `K` be a knot in the three-sphere with an L-space `S³_p(K)` among its surgeries with
integer slope `p ≥ 1`.  Then `K` has a unique Alexander polynomial with `Δ(T⁻¹) = Δ(T)` and
`Δ(1) = 1`, and each of its coefficients is `-1`, `0` or `1`.

Catalogue: qt-thm-w-alexander-polynomial-coefficients-of-knots-with
First proved or stated (we believe): Ozsváth, Szabó (2003), On knot Floer homology and lens space surgeries. -/
theorem alexander_coeff_mem_of_isLSpace_knotFilling
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (p : ℤ) (hp : 1 ≤ p) (Y : Type u) [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hY : DehnSurgery.IsKnotFilling T p 1 Y) (hL : IsLSpace Y) :
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
      ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
        ∀ i : ℤ, Δ.coeff i ∈ ({-1, 0, 1} : Set ℤ) :=
  sorry

/-- Let `K` be a knot in the three-sphere with an L-space `S³_p(K)` among its surgeries with
integer slope `p ≥ 1`.  Then `K` has a unique Alexander polynomial with `Δ(T⁻¹) = Δ(T)` and
`Δ(1) = 1`, and any two consecutive of its non-zero coefficients have opposite signs: if the
coefficients of `T ^ a` and `T ^ b` are not zero, `a < b`, and all those strictly between are
zero, then the product of the two is negative.

Catalogue: qt-thm-w-sign-alternation-of-alexander-coefficients-for-l
First proved or stated (we believe): Ozsváth, Szabó (2003), On knot Floer homology and lens space surgeries. -/
theorem alexander_coeff_mul_neg_of_isLSpace_knotFilling
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (p : ℤ) (hp : 1 ≤ p) (Y : Type u) [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hY : DehnSurgery.IsKnotFilling T p 1 Y) (hL : IsLSpace Y) :
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
      ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
        ∀ a b : ℤ, a < b → Δ.coeff a ≠ 0 → Δ.coeff b ≠ 0 →
          (∀ c : ℤ, a < c → c < b → Δ.coeff c = 0) → Δ.coeff a * Δ.coeff b < 0 :=
  sorry

/-- Let `K` be a knot in the three-sphere with an L-space `S³_p(K)` among its surgeries with
integer slope `p ≥ 1`.  Then `K` has a unique Alexander polynomial with `Δ(T⁻¹) = Δ(T)` and
`Δ(1) = 1`, it has a largest exponent with non-zero coefficient, and that coefficient is `1`.

Catalogue: qt-thm-w-leading-alexander-coefficient-of-an-l-space-knot
First proved or stated (we believe): Ozsváth, Szabó (2003), On knot Floer homology and lens space surgeries. -/
theorem alexander_coeff_top_eq_one_of_isLSpace_knotFilling
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
    (p : ℤ) (hp : 1 ≤ p) (Y : Type u) [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hY : DehnSurgery.IsKnotFilling T p 1 Y) (hL : IsLSpace Y) :
    (∃! Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) ∧
      ∀ Δ : ℤ[T;T⁻¹], Alexander.IsNormalizedAlexanderPolynomial K.complement Δ →
        ∃ d : ℤ, IsGreatest {i : ℤ | Δ.coeff i ≠ 0} d ∧ Δ.coeff d = 1 :=
  sorry

end HeegaardFloer
