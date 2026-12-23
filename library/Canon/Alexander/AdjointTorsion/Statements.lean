/-
The torsion of a knot exterior with adjoint coefficients at an abelian flat connection, in terms
of the Alexander polynomial: statement.
-/
import Canon.Knot.Complement
import Canon.Knot.Tube
import Canon.Knot.PeripheralPair
import Canon.Alexander.NormalizedPolynomial
import Canon.Triangulation.Torsion
import Canon.FiniteGauge.PrincipalBundle
import Canon.FiniteGauge.Holonomy
import Canon.Gauge.AdjointNonCartan
import Mathlib.CategoryTheory.Iso
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The torsion of a knot complement at an abelian flat connection

A flat `SU(2)`-connection on the complement of a knot `K` in the 3-sphere is a principal bundle
whose structure group is `SU(2)` as a discrete group: a local system.  With a point `e` of the
fibre over the base point it has a holonomy, a homomorphism `σ` from the fundamental group to
`SU(2)`, and a gauge equivalence is an isomorphism of such bundles.  The connection is reducible
with abelian holonomy when `σ` takes its values in the diagonal torus `U(1)`; it is then
determined, up to gauge equivalence, by the holonomy `diag(e^{πia}, e^{-πia})` around a meridian.

In the adjoint representation on `sl(2, ℂ)` the torus fixes the diagonal (Cartan) part and acts
on the two off-diagonal lines by the characters `u²` and `u⁻²` of `diag(u, u⁻¹)`.  The resulting
local system of rank two is acyclic as soon as the Alexander polynomial of `K` does not vanish at
`e^{2πia}`, and its torsion is, up to sign, the square of `Δ_K(e^{2πia}) / (2 sin(πa))`.

The torsion is computed on the knot exterior, the complement of an open tubular neighbourhood,
which is a compact deformation retract of the knot complement.
-/

open scoped Manifold LaurentPolynomial

namespace Alexander

/-- Let `K` be a smooth knot in the 3-sphere and let `N` and `k ≠ 0` be integers such that
`a = N / k` is not an integer.  The knot has an Alexander polynomial normalised by
`Δ(t⁻¹) = Δ(t)` and `Δ(1) = 1`, and it has a tubular neighbourhood.  For every tubular
neighbourhood `T`, with exterior `M` (the complement of the open neighbourhood) and a base
point `x₀` of `M`, let `f` be the inclusion of `M` in the complement of `K`.  Then:

* there is a flat `SU(2)`-connection on `M`, a principal bundle `P` over `M` with the discrete
  structure group `SU(2)` (`FiniteGauge.PrincipalBundleB`) and a point `e` of its fibre over
  `x₀`, whose holonomy at `e` (`FiniteGauge.PrincipalBundleB.holonomy`) has its values in the
  diagonal torus and sends the meridians of `K` (the elements of `π₁(M, x₀)` whose image in the
  group of the knot is a meridian) to `diag(e^{πia}, e^{-πia})`: the reducible flat connection
  with abelian holonomy;
* it is the only one up to gauge equivalence: any two such `(P, e)` and `(P', e')` are
  isomorphic by an isomorphism of bundles `P ≅ P'` (in the category of principal bundles over
  `M`, whose morphisms `FiniteGauge.PrincipalBundleB.Hom` are the equivariant maps over the
  identity of `M`) that carries the chosen point `e` to the chosen point `e'`;
* for every such `(P, e)`, `ρ` denotes the non-Cartan part of the adjoint representation along
  the holonomy at `e` (`Gauge.adjointNonCartan`), the action of the holonomy on the off-diagonal
  part of `sl(2, ℂ)`; the meridians act through the characters `e^{2πia}` and `e^{-2πia}`, that
  is, `ρ` sends them to `diag(e^{2πia}, e^{-2πia})`;
* and for every normalised Alexander polynomial `Δ` of `K` with `Δ(e^{2πia}) ≠ 0`: the space `M`
  has a torsion with coefficients twisted by `ρ`, computed on a finite triangulation; for every
  finite triangulation of `M` the chain complex with coefficients twisted by `ρ` is acyclic; and
  every such torsion `τ`, taken in Turaev's normalisation, satisfies
  `τ⁻¹ = ± (2 sin(πa) / Δ(e^{2πia}))²`.

Catalogue: qt-thm-milnor-turaev-theorem-relating-reidemeister-torsion-to-the-a

First proved or stated (we believe): Milnor (1962), A duality theorem for Reidemeister torsion; Turaev (1986), Reidemeister torsion in knot theory.
See more: gukov-a-polynomial p.49

Convention: a flat connection is a pointed principal bundle for the discrete group `SU(2)`; the exterior of a tube, a deformation retract, replaces the complement; Ray–Singer torsion is Reidemeister's, on finite triangulations; `T(a)` is `τ⁻¹`, `τ` Turaev's torsion of the non-Cartan part, the Cartan factor 1. -/
theorem inv_torsion_adjoint_eq_sq_sin_div_alexander
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (N k : ℤ) (hk : k ≠ 0) (ha : ¬ k ∣ N) :
    (∃ Δ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomial ↥K.complement Δ) ∧
    Nonempty (Knot.Tube K) ∧
    ∀ (T : Knot.Tube K) (x₀ : ↥T.exterior),
      ∃ f : C(↥T.exterior, ↥K.complement),
        (∀ x : ↥T.exterior,
          ((f x : ↥K.complement) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = x) ∧
        (∃ (P : FiniteGauge.PrincipalBundleB (Matrix.specialUnitaryGroup (Fin 2) ℂ) ↥T.exterior)
          (e : P.proj ⁻¹' {x₀}),
          (∀ g, (P.holonomy e g : Matrix (Fin 2) (Fin 2) ℂ).IsDiag) ∧
          ∀ g, K.IsMeridian 0 (FundamentalGroup.map f x₀ g) →
            (P.holonomy e g : Matrix (Fin 2) (Fin 2) ℂ) =
              Matrix.diagonal ![Complex.exp (Real.pi * Complex.I * (N / k)),
                Complex.exp (-(Real.pi * Complex.I * (N / k)))]) ∧
        ∀ (P : FiniteGauge.PrincipalBundleB (Matrix.specialUnitaryGroup (Fin 2) ℂ) ↥T.exterior)
          (e : P.proj ⁻¹' {x₀})
          (hσ : ∀ g, (P.holonomy e g : Matrix (Fin 2) (Fin 2) ℂ).IsDiag),
          (∀ g, K.IsMeridian 0 (FundamentalGroup.map f x₀ g) →
            (P.holonomy e g : Matrix (Fin 2) (Fin 2) ℂ) =
              Matrix.diagonal ![Complex.exp (Real.pi * Complex.I * (N / k)),
                Complex.exp (-(Real.pi * Complex.I * (N / k)))]) →
          (∀ (P' : FiniteGauge.PrincipalBundleB (Matrix.specialUnitaryGroup (Fin 2) ℂ)
              ↥T.exterior) (e' : P'.proj ⁻¹' {x₀}),
            (∀ g, (P'.holonomy e' g : Matrix (Fin 2) (Fin 2) ℂ).IsDiag) →
            (∀ g, K.IsMeridian 0 (FundamentalGroup.map f x₀ g) →
              (P'.holonomy e' g : Matrix (Fin 2) (Fin 2) ℂ) =
                Matrix.diagonal ![Complex.exp (Real.pi * Complex.I * (N / k)),
                  Complex.exp (-(Real.pi * Complex.I * (N / k)))]) →
            ∃ φ : P ≅ P', φ.hom.toFun e = e') ∧
          (∀ g, K.IsMeridian 0 (FundamentalGroup.map f x₀ g) →
            (Gauge.adjointNonCartan (P.holonomy e) hσ g : Matrix (Fin 2) (Fin 2) ℂ) =
              Matrix.diagonal ![Complex.exp (2 * Real.pi * Complex.I * (N / k)),
                Complex.exp (-(2 * Real.pi * Complex.I * (N / k)))]) ∧
          ∀ Δ : ℤ[T;T⁻¹], IsNormalizedAlexanderPolynomial ↥K.complement Δ →
            LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
              (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k)))
                (Complex.exp_ne_zero _)) Δ ≠ 0 →
            (∃ τ, TriangulationB.IsSimplicialTorsion x₀
              (Gauge.adjointNonCartan (P.holonomy e) hσ) τ) ∧
            (∀ (𝒯 : TriangulationB ↥T.exterior) (γ : ∀ x, Path.Homotopic.Quotient x₀ x),
              (𝒯.twistedChainComplex (Gauge.adjointNonCartan (P.holonomy e) hσ) γ).Acyclic) ∧
            ∀ τ, TriangulationB.IsSimplicialTorsion x₀
                (Gauge.adjointNonCartan (P.holonomy e) hσ) τ →
              τ⁻¹ = (2 * Complex.sin (Real.pi * (N / k)) /
                  LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                    (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k)))
                      (Complex.exp_ne_zero _)) Δ) ^ 2 ∨
                τ⁻¹ = -(2 * Complex.sin (Real.pi * (N / k)) /
                  LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
                    (Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (N / k)))
                      (Complex.exp_ne_zero _)) Δ) ^ 2 :=
  sorry

end Alexander
