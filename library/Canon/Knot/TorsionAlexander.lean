/-
The Alexander polynomial of a knot as the Reidemeister torsion of its exterior.
-/
import Canon.Knot.Tube
import Canon.Manifold3.HomologySphere
import Canon.Triangulation.Torsion
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The Alexander polynomial of a knot through Reidemeister torsion

Let `K` be a knot in an integral homology 3-sphere `Y`, a smooth closed 3-manifold with the
integral homology of the 3-sphere, and `X` the exterior of a tubular neighbourhood of `K`.  The
first homology of `X` is infinite cyclic; an identification of it with the integers gives a
homomorphism `a : π₁(X) → ℤ` and makes the field `ℚ(t)` of rational functions a module over the
group ring of `π₁(X)`, the class `g` acting as `t ^ a(g)`.  The chain complex of the universal
covering of `X` with these coefficients is acyclic and has a Reidemeister torsion, a non-zero
rational function.  A polynomial `Δ` with integer coefficients for which `(t - 1) / Δ` is such a
torsion is an Alexander polynomial of `K`.

## Main definitions

* `Knot.Link.IsTorsionAlexanderPolynomial K Δ`: the polynomial `Δ` is an Alexander polynomial of
  the knot `K` of an integral homology 3-sphere.
* `Knot.IsAlexanderPolynomialOfSphereKnot K Δ`: the same for a knot of the 3-sphere given as a
  subset.
-/

open scoped Manifold ContDiff

namespace Knot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The polynomial `Δ ∈ ℤ[t]` is an **Alexander polynomial** of the knot `K` of the integral
homology 3-sphere `Y`, defined through Reidemeister torsion.

The 3-manifold `Y` is smooth and an integral homology sphere in the sense of
`Manifold3.IsIntegralHomologySphere`: closed and connected with trivial first integral homology
group, so that by Poincaré duality its integral homology is that of the 3-sphere.  There are a
tube `N` of `K`, with exterior `X = Y - N(K)`, a base point `x₀` of `X` and an identification `e`
of the abelianisation of `π₁(X, x₀)`, the first homology of `X`, with the infinite cyclic group,
such that `(t - 1) / Δ` is a Reidemeister torsion of `X` with coefficients in `ℚ(t)`, on which a
class `g` acts as `t ^ a(g)` for the composite `a` of the abelianisation with `e`.

The torsion is computed on a finite triangulation of `X` with lifts of its simplices to the
universal covering: `ρ` is the representation of rank one with `ρ g = t ^ a(g)` and `σ` a torsion
of the twisted chain complex in the sense of `TriangulationB.IsSimplicialTorsion`, which is `0`
exactly when the complex is not acyclic.  The complex has to be acyclic, and the torsion is the
inverse of `σ`: the library's torsion of a based acyclic complex is Turaev's, for which a complex
`F → F` with differential `c` has torsion `c⁻¹`, while here, as for Davis and Kirk, that complex
has torsion `c`.

No representative is singled out, and both identifications with `ℤ` are allowed.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.362.
See more: Kitano, Introduction to twisted Alexander polynomials and related topics, arXiv:1510.03216,
Section 4
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.363.
See more: Kitano, Introduction to twisted Alexander polynomials and related topics, arXiv:1510.03216,
Theorem 4.14
Convention: in a 3-manifold that is not a smooth integral homology sphere no knot has an Alexander polynomial; the orientation of Y is not recorded, as nothing here depends on it. Torsion is the inverse of Turaev's: F → F with differential c has torsion c, as in the source. -/
def Link.IsTorsionAlexanderPolynomial (K : Link (𝓡 3) Y 1) (Δ : Polynomial ℤ) : Prop :=
  IsManifold (𝓡 3) ∞ Y ∧ Manifold3.IsIntegralHomologySphere (𝓡 3) Y ∧
    ∃ (N : Tube K) (x₀ : ↥N.exterior)
      (e : Abelianization (FundamentalGroup ↥N.exterior x₀) ≃* Multiplicative ℤ)
      (ρ : FundamentalGroup ↥N.exterior x₀ →* Matrix.GeneralLinearGroup (Fin 1) (RatFunc ℚ))
      (σ : RatFunc ℚ),
      (∀ g, (ρ g : Matrix (Fin 1) (Fin 1) (RatFunc ℚ)) 0 0 =
        RatFunc.X ^ Multiplicative.toAdd (e (Abelianization.of g))) ∧
        TriangulationB.IsSimplicialTorsion x₀ ρ σ ∧ σ ≠ 0 ∧
        (RatFunc.X - 1) / algebraMap (Polynomial ℚ) (RatFunc ℚ) (Δ.map (Int.castRingHom ℚ)) = σ⁻¹

/-- The polynomial `Δ ∈ ℤ[t]` is an **Alexander polynomial** of the knot `K` of the 3-sphere,
where `K` is a subset of the unit sphere of `ℝ⁴`: the subset `K` is a knot, the image of a smooth
embedding `k` of the circle, and `(t - 1) / Δ` is a Reidemeister torsion of the exterior of a
tubular neighbourhood of `K` with coefficients in `ℚ(t)`, twisted by an identification of the
first homology of the exterior with `ℤ` (`Knot.Link.IsTorsionAlexanderPolynomial k Δ`).

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.362.
See more: Kitano, Introduction to twisted Alexander polynomials and related topics, arXiv:1510.03216,
Section 4
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.363.
See more: Kitano, Introduction to twisted Alexander polynomials and related topics, arXiv:1510.03216,
Theorem 4.14
Convention: a knot is the image of a smooth embedding of the circle, a parametrized knot `Knot.Link` with one component; a subset that is not a knot has no Alexander polynomial. The tube, the base point and the identification of the first homology with ℤ are not fixed. -/
def IsAlexanderPolynomialOfSphereKnot (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (Δ : Polynomial ℤ) : Prop :=
  ∃ k : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
    k.carrier = K ∧ k.IsTorsionAlexanderPolynomial Δ

end Knot
