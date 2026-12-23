/-
Integration, push-forward and the cotangent line classes on the Deligne–Mumford spaces.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Maps
import Canon.Lemmas.FurtherTheory.DeligneMumford.Integral

/-!
# Intersection theory of the Deligne–Mumford spaces

Integration of cohomology classes over `M̄_{g,n}` and over products of these spaces, the
push-forward of classes along maps into `M̄_{g,n}`, and the cotangent line classes `ψ_i`.

## Main definitions

* `DeligneMumford.integral`, `DeligneMumford.productIntegral`: integration.
* `DeligneMumford.pushforward`: the push-forward `f_*`.
* `DeligneMumford.psi`: the classes `ψ_i`.
-/

open ModuliIntersectionData

noncomputable section

namespace FurtherTheory.DeligneMumford

open StableNodalCurve (Moduli)

variable {g n : ℕ}

/-- **Integration over the orbifold `M̄_{g,n}`**: the one linear functional on its cohomology that
vanishes in all degrees but the top one, `2(3g - 3 + n)`, and counts points.  A cocycle that
vanishes off the point of a smooth curve has as integral its value on a small positive simplex
around the point, divided by the number of automorphisms of the curve.  This is asked where the
point is the centre of a local universal family.

See more: standard textbooks
Convention: complex orientation; integration is over the orbifold, a point with `a` automorphisms counting `1/a`. For unstable `(g, n)` there is no curve and so no class. -/
def integral (g n : ℕ) : ComplexCohomology (Moduli g n) →ₗ[ℂ] ℂ :=
  (existsUnique_integral g n).choose

/-- One functional integrates cross products of classes. -/
theorem existsUnique_productIntegral {N : ℕ} (gs ns : Fin N → ℕ) :
    ∃! P : ComplexCohomology (∀ i, Moduli (gs i) (ns i)) →ₗ[ℂ] ℂ,
      IntegratesCrossProducts (fun i => integral (gs i) (ns i)) P :=
  existsUnique_integratesCrossProducts gs ns fun i =>
    (existsUnique_integral (gs i) (ns i)).choose_spec.1

/-- Integration over a product of Deligne–Mumford spaces: the integral of a cross product of classes
is the product of their integrals. -/
def productIntegral {N : ℕ} (gs ns : Fin N → ℕ) :
    ComplexCohomology (∀ i, Moduli (gs i) (ns i)) →ₗ[ℂ] ℂ :=
  (existsUnique_productIntegral gs ns).choose

/-- By Poincaré duality every class has one push-forward. -/
theorem existsUnique_pushforward {X : Type 1} [TopologicalSpace X] (f : C(X, Moduli g n))
    (I : ComplexCohomology X →ₗ[ℂ] ℂ) :
    ∃! F : ComplexCohomology X →ₗ[ℂ] ComplexCohomology (Moduli g n),
      ∀ α, IsPushforward f I (integral g n) α (F α) :=
  existsUnique_isPushforward (existsUnique_dual (existsUnique_integral g n).choose_spec.1) f I

/-- The **push-forward** `f_*` along a map `f : X → M̄_{g,n}`, for an integration `I` on `X`: the
class `f_*α` has `∫ f_*α ∪ γ = I(α ∪ f^*γ)` for every class `γ` on `M̄_{g,n}`. -/
def pushforward {X : Type 1} [TopologicalSpace X] (f : C(X, Moduli g n))
    (I : ComplexCohomology X →ₗ[ℂ] ℂ) :
    ComplexCohomology X →ₗ[ℂ] ComplexCohomology (Moduli g n) :=
  (existsUnique_pushforward f I).choose

/-- The **cotangent line class** `ψ_i` on `M̄_{g,n}`, of degree two: minus the self-intersection
`σ_i^*(σ_i)_*1` of the section `σ_i` of the forgetful map at the `i`-th marked point.

See more: teleman-structure-2d-semi p.14
Convention: `ψ_i = σ_i^*c₁(T^*_φ)`, the Chern class of the cotangent line at the `i`-th point, is written as minus the normal class `σ_i^*(σ_i)_*1` of the section, whose conormal line it is. -/
def psi (i : Fin n) : ComplexCohomology (Moduli g n) :=
  -ComplexCohomology.pullback (pointSection i) (pushforward (pointSection i) (integral g n) 1)

end FurtherTheory.DeligneMumford
