/-
Quadratic differentials and infinitesimal deformations of hyperbolic surfaces.
-/
import Canon.Teichmuller.FiniteArea
import Mathlib.NumberTheory.ModularForms.Petersson

/-!
# Quadratic differentials and tangent vectors of the Teichmüller space

A complete hyperbolic metric of finite area on a surface `S`, given by its universal covering
`p : ℍ → S`, makes `S` a Riemann surface.  Its holomorphic quadratic differentials `φ(z) dz²` are
the cotangent vectors of the Teichmüller space at the metric, and their Petersson product is the
Weil–Petersson co-metric.  A tangent vector is given by an infinitesimal deformation of the metric:
a vector field `W` on `ℍ` that differs from its translates by the deck transformations only by
infinitesimal isometries.  Its Beltrami differential `μ = ∂W/∂z̄` lives on `S`, and `φ` takes the
value `∫ μ φ dz ∧ dz̄` on it.

Tangent vectors are taken here as the velocities of maps `X` of a normed space into the
Teichmüller space.  A vector field is a deformation with this velocity when it changes the length of
every closed geodesic at the same rate as `X` does.  The Weil–Petersson form is defined from these
notions in `Canon.FurtherNotions.WeilPetersson.Form`.

## Main definitions

* `FurtherNotions.WeilPetersson.QuadraticDifferential p`: the quadratic differentials.
* `FurtherNotions.WeilPetersson.coMetric p φ ψ`: their Petersson product.
* `FurtherNotions.WeilPetersson.IsDual X y v p ψ`: the quadratic differential `ψ` is dual to the
  velocity of `X` at `y` along `v`.
-/

open UpperHalfPlane MeasureTheory
open scoped MatrixGroups ModularForm ComplexConjugate

noncomputable section

namespace FurtherNotions.WeilPetersson

open Teichmuller

variable {S : Type*} [TopologicalSpace S]

/-- The deck transformations of the projection `p`, as matrices. -/
def deckGroup (p : ℍ → S) : Subgroup SL(2, ℝ) where
  carrier := {γ | ∀ z, p (γ • z) = p z}
  one_mem' z := by rw [one_smul]
  mul_mem' ha hb z := by rw [mul_smul, ha, hb]
  inv_mem' ha z := by rw [← ha, smul_inv_smul]

/-- **Holomorphic quadratic differentials** `φ(z) dz²` on the surface with the metric of `p`: the
function `φ` on `ℍ` is a cusp form of weight `4` for the deck transformations.  That is, `φ` is
holomorphic, `φ(z) dz²` is invariant under them and has at most a simple pole at each puncture:
`FurtherNotions.WeilPetersson.exists_coe_eq_iff`.

See more: gsv-cluster-algebras-weil p.11
See more: goldman-symplectic-nature p.13
Convention: a differential is given by its coefficient on the universal covering `ℍ`; at a puncture it has at most a simple pole, which for the coefficient means that it vanishes at the cusps. -/
abbrev QuadraticDifferential (p : ℍ → S) : Type :=
  CuspForm ((deckGroup p).map Matrix.SpecialLinearGroup.toGL) 4

/-- A measurable set that contains exactly one point over each point of the surface. -/
def sheet (p : ℍ → S) : Set ℍ :=
  Classical.epsilon fun D => MeasurableSet D ∧ Set.BijOn p D Set.univ

/-- The area `dx dy` on the upper half-plane: the Lebesgue measure of `ℂ`. -/
abbrev planeArea : Measure ℍ :=
  (volume : Measure ℂ).comap UpperHalfPlane.coe

/-- **The Weil–Petersson co-metric**: the product `∫ φ ψ̄ y² dx dy` of quadratic differentials over
the surface.  It has the same value over every fundamental domain, that is, every measurable set of
`ℍ` with one point over each point of the surface
(`FurtherNotions.WeilPetersson.coMetric_eq_setIntegral`).  On a punctured surface of finite area it is
positive definite, and so not degenerate
(`FurtherNotions.WeilPetersson.coMetric_self_pos_of_isPuncturedSurface`).

See more: gsv-cluster-algebras-weil p.11
See more: goldman-symplectic-nature p.13
Convention: the second factor is conjugated, because the plain product `φ ψ` gives no area form on the surface; the integral over the surface is taken over a measurable set with one point over each of its points, which exists and may be any; so the product is linear in `φ` and conjugate linear in `ψ`; the hyperbolic metric is `|dz|² / y²`. -/
def coMetric (p : ℍ → S) (φ ψ : QuadraticDifferential p) : ℂ :=
  ∫ z in sheet p, φ z * conj (ψ z) * z.im ^ 2 ∂planeArea

/-- The Beltrami differential `∂W/∂z̄` of a vector field `W` on `ℍ`. -/
def beltrami (W : ℍ → ℂ) (z : ℍ) : ℂ :=
  (fderiv ℝ (W ∘ ofComplex) z 1 + Complex.I * fderiv ℝ (W ∘ ofComplex) z Complex.I) / 2

/-- The value of the quadratic differential `φ` on the vector field `W`: the integral of the form
`μ φ dz ∧ dz̄`, which is `-2i μ φ dx dy`, over the surface, for the Beltrami differential
`μ = ∂W/∂z̄`. -/
def pairing (p : ℍ → S) (W : ℍ → ℂ) (φ : QuadraticDifferential p) : ℂ :=
  -2 * Complex.I * ∫ z in sheet p, beltrami W z * φ z ∂planeArea

/-- The component of the vector field `W` along the geodesic `r ↦ g • (r i)` of `ℍ` at the
parameter `r`. -/
def alongGeodesic (W : ℍ → ℂ) (g : SL(2, ℝ)) (r : {r : ℝ // 0 < r}) : ℝ :=
  ((W ∣[(-2 : ℤ)] (g : GL (Fin 2) ℝ)) (r • I)).im / r

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The vector field `W` on `ℍ` is an infinitesimal deformation over the map `p`, and changes the
lengths of closed geodesics as `X` does at `y` along `v`.  It is continuously differentiable with a
bounded Beltrami differential, and bounded for the metric of the Riemann sphere; a deck
transformation changes it by an infinitesimal isometry `(a z² + b z + c) ∂/∂z`; and it changes the
length of every closed geodesic `c` as `X` does: the change is the difference of the components of
`W` along `c` at the two ends of a lift. -/
def IsDeformation (X : V → FiniteAreaSpace S) (y v : V) (p : ℍ → S) (W : ℍ → ℂ) : Prop :=
  ContDiffOn ℝ 1 (W ∘ ofComplex) {z | 0 < z.im} ∧
    (∃ C : ℝ, ∀ z : ℍ, ‖beltrami W z‖ ≤ C ∧ ‖W z‖ ≤ C * (1 + ‖(z : ℂ)‖ ^ 2)) ∧
    (∀ γ ∈ deckGroup p, ∃ a b c : ℝ, ∀ z : ℍ,
      (W ∣[(-2 : ℤ)] (γ : GL (Fin 2) ℝ)) z - W z = a * (z : ℂ) ^ 2 + b * z + c) ∧
    ∀ (c : C(Circle, S)) (g : SL(2, ℝ)) (L : ℝ), 0 < L →
      (∀ s : ℝ, c (Circle.exp (2 * Real.pi * s)) =
        p (g • (⟨Real.exp (L * s), Real.exp_pos _⟩ : {r : ℝ // 0 < r}) • I)) →
      HasDerivAt (fun t : ℝ => FiniteAreaSpace.lengthFunction c (X (y + t • v)))
        (alongGeodesic W g ⟨Real.exp L, Real.exp_pos L⟩ - alongGeodesic W g ⟨1, one_pos⟩) 0

/-- **A tangent vector of the Teichmüller space**, as a deformation: `p` is a covering of a metric
at the point `X y`, and the vector field `W` on `ℍ` is an infinitesimal deformation of this metric
with the velocity of `X` at `y` along `v`, that is, it changes the length of every closed geodesic
as `X` does.  For a family `X` of metrics given by equivariant homeomorphisms of `ℍ` with the
derivative `W₀`, and a field `W` that the covering transformations change by quadratic polynomials,
both of them continuously differentiable with bounded `∂/∂z̄` and at most quadratic growth, this
holds exactly when `∂W/∂z̄ - ∂W₀/∂z̄` pairs to zero with every quadratic differential, so that `W`
and `W₀` are the same tangent vector
(`FurtherNotions.WeilPetersson.isVelocity_iff_integral_beltrami_sub`).

See more: standard textbooks
Convention: Beltrami differentials are those of vector fields, `∂W/∂z̄`; tangent vectors are told apart by the derivatives of the lengths of closed geodesics alone, and a derivative that does not exist is taken by no field, so a direction along which some length has no derivative is the velocity of no field. -/
def IsVelocity (X : V → FiniteAreaSpace S) (y v : V) (p : ℍ → S) (W : ℍ → ℂ) : Prop :=
  (∃ hp : IsFiniteAreaUniformization p, FiniteAreaSpace.mk p hp = X y) ∧ IsDeformation X y v p W

/-- **The dual of a tangent vector** for the Weil–Petersson co-metric: `p` is a covering of a metric
at the point `X y` of the Teichmüller space, and every quadratic differential `φ` of this metric has
the value `⟨φ, ψ⟩` on the velocity of `X` at `y` along `v`.  On a surface with punctures `ψ` is the
dual exactly when this velocity is that of a field with the harmonic Beltrami differential
`(i / 2) y² ψ̄` (`FurtherNotions.WeilPetersson.isDual_iff_exists_beltrami_eq`).  On a surface with
punctures every tangent vector has exactly one dual
(`FurtherNotions.WeilPetersson.existsUnique_isDual`).

See more: gsv-cluster-algebras-weil p.11
See more: goldman-symplectic-nature p.13
Convention: `φ` has the value `∫ μ φ dz ∧ dz̄` on `μ = ∂W/∂z̄`, for any field `W` with this velocity; so the dual of `ψ` is `-¼ ψ̄ (dA)⁻¹ = (i/2) y² ψ̄`: the scan of the page has lost both fractions and reads `-4` and `2i`, which contradict each other and the duality; vectors are told apart by their derivatives of the lengths of closed geodesics, which must exist; `ψ` depends on the vector conjugate linearly, as the co-metric does on `ψ`. -/
def IsDual (X : V → FiniteAreaSpace S) (y v : V) (p : ℍ → S) (ψ : QuadraticDifferential p) :
    Prop :=
  ∃ W, IsVelocity X y v p W ∧ ∀ φ, pairing p W φ = coMetric p φ ψ

end FurtherNotions.WeilPetersson
