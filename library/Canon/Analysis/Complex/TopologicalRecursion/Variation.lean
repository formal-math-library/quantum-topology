import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Topology.DiscreteSubset
/-!
# Variations of spectral curves and their one-forms

A deformation of a spectral curve is a holomorphic family of pairs of meromorphic functions
`(x_t, y_t)` on a Riemann surface. The file defines the variation of a function at a fixed point and
at a fixed value of `x`, the one-form `Ω` of a deformation, the types of such one-forms, and
representations of `Ω` as a contour integral against a bidifferential.
-/

open Complex Filter Set Topology Manifold
open scoped ContDiff Real

noncomputable section

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- The variation at fixed `z` of a family of functions: `δf|_z (p) = ∂_t f_t(p)|_{t=0}`.
See more: eynard-orantin-topological-recursion, §5, unnumbered (Eq. 5-1, 5-2).
Catalogue: qt-def-variation-operator-associated-to-a-deformation-of-the-spectr. -/
def variationAt (f : ℂ → X → ℂ) (p : X) : ℂ :=
  deriv (fun t => f t p) 0

/-- An infinitesimal deformation `E → E + δE` of a pair `(x, y) = (x_0, y_0)`: a
holomorphic family `t ↦ (x_t, y_t)`, `t ∈ ℂ`, of pairs of meromorphic functions on `X`. Off a
discrete set of points (the moving poles) the family is jointly holomorphic in `(t, z)` near
`t = 0` in the charts, and the variations `δx|_z`, `δy|_z` are meromorphic everywhere (so the
variation form `Ω` is a meromorphic one-form). No spectral-curve condition is placed on
`(x_0, y_0)`: it is any pair of meromorphic functions on `X`; compactness of `X`, non-constancy
of `x_0` and simple branch points are not asked, and a use that needs them must carry them.
See more: eynard-orantin-topological-recursion, §5, unnumbered (Eq. 5-1, 5-2).
Catalogue: qt-def-variation-operator-associated-to-a-deformation-of-the-spectr. -/
structure SpectralCurveDeformation (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] where
  /-- `x_t`. -/ x : ℂ → X → ℂ
  /-- `y_t`. -/ y : ℂ → X → ℂ
  /-- Each `x_t` is meromorphic. -/ meromorphicAt_x :
    ∀ t p, MeromorphicAt (x t ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- Each `y_t` is meromorphic. -/ meromorphicAt_y :
    ∀ t p, MeromorphicAt (y t ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- `(t, z) ↦ x_t(z)` is holomorphic at `(0, p)` in the chart at `p`, off a discrete set. -/
  analyticAt_x : ∀ᶠ p in codiscrete X, AnalyticAt ℂ
    (fun w : ℂ × ℂ => x w.1 ((extChartAt 𝓘(ℂ) p).symm w.2)) (0, extChartAt 𝓘(ℂ) p p)
  /-- `(t, z) ↦ y_t(z)` is holomorphic at `(0, p)` in the chart at `p`, off a discrete set. -/
  analyticAt_y : ∀ᶠ p in codiscrete X, AnalyticAt ℂ
    (fun w : ℂ × ℂ => y w.1 ((extChartAt 𝓘(ℂ) p).symm w.2)) (0, extChartAt 𝓘(ℂ) p p)
  /-- `δx|_z` is meromorphic. -/ meromorphicAt_variationAt_x :
    ∀ p, MeromorphicAt (variationAt x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)
  /-- `δy|_z` is meromorphic. -/ meromorphicAt_variationAt_y :
    ∀ p, MeromorphicAt (variationAt y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)

namespace SpectralCurveDeformation

variable (D : SpectralCurveDeformation X)

/-- The variation at fixed `x`: `δf|_x = δf|_z - δx|_z (df/dx)`, with `df/dx` read in the chart at
`p` (it does not depend on the chart); junk where `dx(p) = 0`.
See more: eynard-orantin-topological-recursion, §5, unnumbered (Eq. 5-1, 5-2).
Catalogue: qt-def-variation-operator-associated-to-a-deformation-of-the-spectr. -/
def variationAtFixedX (f : ℂ → X → ℂ) (p : X) : ℂ :=
  variationAt f p - variationAt D.x p *
    (deriv (f 0 ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) /
      deriv (D.x 0 ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p))

/-- The variation one-form `Ω = -(δy|_z dx - δx|_z dy)`, so that `δy|_x dx = -Ω`.
See more: eynard-orantin-topological-recursion, §5, unnumbered (Eq. 5-1, 5-2).
Catalogue: qt-def-variation-operator-associated-to-a-deformation-of-the-spectr. -/
def variationForm (p : X) : ℂ :=
  -(variationAt D.y p * deriv (D.x 0 ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) -
    variationAt D.x p * deriv (D.y 0 ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p))

end SpectralCurveDeformation

/-- The coefficient `η = f(ζ) dζ` of a one-form in the chart `ζ` at `p`, at `ζ = z`:
`η(q) dζ_q/dζ` at `q = ζ⁻¹(z)`.
See more: eynard-orantin-topological-recursion, §5, unnumbered, p. 32.
Catalogue: qt-def-differentials-of-the-first-second-and-third-kind. -/
def chartCoeff (η : X → ℂ) (p : X) (z : ℂ) : ℂ :=
  η ((extChartAt 𝓘(ℂ) p).symm z) *
    deriv (extChartAt 𝓘(ℂ) ((extChartAt 𝓘(ℂ) p).symm z) ∘ (extChartAt 𝓘(ℂ) p).symm) z

/-- The integral `∫_γ η = ∫_0^1 η(γ(t))(γ'(t)) dt` of a one-form along a path (a period of `η`
when `γ` is a cycle).
See more: eynard-orantin-topological-recursion, §5, unnumbered, p. 32.
Catalogue: qt-def-differentials-of-the-first-second-and-third-kind. -/
def integralAlong (η : X → ℂ) (γ : ℝ → X) : ℂ :=
  ∫ t in (0 : ℝ)..1, η (γ t) * deriv (extChartAt 𝓘(ℂ) (γ t) ∘ γ) t

/-- `η` is meromorphic: its coefficient in the chart at each point is meromorphic there.
See more: eynard-orantin-topological-recursion, §5, unnumbered, p. 32.
Catalogue: qt-def-differentials-of-the-first-second-and-third-kind. -/
def IsMeromorphicForm (η : X → ℂ) : Prop :=
  ∀ p, MeromorphicAt (chartCoeff η p) (extChartAt 𝓘(ℂ) p p)

/-- A variation one-form of the first type: holomorphic up to removable singularities (order
`≥ 0` everywhere). The value of `η` at a point is not read, so a junk value at a removable
singularity (e.g. of `Ω` at a pole of `x_0`) does not matter. The classical differentials of the
first kind are declared on another carrier as
`RiemannSurface.MeromorphicOneForm.IsFirstKind` (module
`Canon.Geometry.Manifold.RiemannSurface.Differential`, not imported here): the same notion; no
declaration of this module relates the two carriers.
See more: eynard-orantin-topological-recursion, §5, unnumbered, p. 32.
Catalogue: qt-def-differentials-of-the-first-second-and-third-kind. -/
def IsFirstKind (η : X → ℂ) : Prop :=
  IsMeromorphicForm η ∧ ∀ p, 0 ≤ meromorphicOrderAt (chartCoeff η p) (extChartAt 𝓘(ℂ) p p)

/-- A variation one-form of the second type relative to the `A`-cycles `A i`: meromorphic, with
vanishing residue everywhere (`∮ η = 0` on every small circle) and vanishing `A`-periods. This is
not the classical second kind `RiemannSurface.MeromorphicOneForm.IsSecondKind` (module
`Canon.Geometry.Manifold.RiemannSurface.Differential`, not imported here), which asks residue `0`
at each pole and nothing of the periods.
See more: eynard-orantin-topological-recursion, §5, unnumbered, p. 32.
Catalogue: qt-def-differentials-of-the-first-second-and-third-kind. -/
def IsSecondType {g : ℕ} (A : Fin g → ℝ → X) (η : X → ℂ) : Prop :=
  IsMeromorphicForm η ∧
    (∀ p, ∀ᶠ r in 𝓝[>] (0 : ℝ), circleIntegral (chartCoeff η p) (extChartAt 𝓘(ℂ) p p) r = 0) ∧
    ∀ i, integralAlong η (A i) = 0

/-- A variation one-form of the third type relative to the `A`-cycles `A i`: meromorphic, with
only simple poles and vanishing `A`-periods. This is not the classical third kind
`RiemannSurface.MeromorphicOneForm.IsThirdKind` (module
`Canon.Geometry.Manifold.RiemannSurface.Differential`, not imported here), which asks a residue
other than `0` at some pole and nothing of the periods.
See more: eynard-orantin-topological-recursion, §5, unnumbered, p. 32.
Catalogue: qt-def-differentials-of-the-first-second-and-third-kind. -/
def IsThirdType {g : ℕ} (A : Fin g → ℝ → X) (η : X → ℂ) : Prop :=
  IsMeromorphicForm η ∧
    (∀ p, (-1 : WithTop ℤ) ≤ meromorphicOrderAt (chartCoeff η p) (extChartAt 𝓘(ℂ) p p)) ∧
    ∀ i, integralAlong η (A i) = 0

/-- The one-form `p ↦ Σ_k ∫_{γ_k} B(p, q) Λ_k(q)` for a bidifferential `B`, paths `γ_k` (the
contour `∂Ω = Σ_k γ_k`) and densities `Λ_k` along them.
See more: eynard-orantin-topological-recursion, Eq. (5-13).
Catalogue: qt-def-contour-integral-representation-of-a-variation-one-form. -/
def bergmanContourIntegral (B : X → X → ℂ) {n : ℕ} (γ : Fin n → ℝ → X) (Λ : Fin n → ℝ → ℂ)
    (p : X) : ℂ :=
  ∑ k, ∫ t in (0 : ℝ)..1, B p (γ k t) * Λ k t * deriv (extChartAt 𝓘(ℂ) (γ k t) ∘ γ k) t

/-- A representation `Ω(p) = ∫_{∂Ω} B(p, q) Λ(q)` of the meromorphic one-form `Ω`: a contour `∂Ω`
(finitely many `C¹` paths), a continuous density `Λ` along it, and the side of the contour on which
the identity holds. This side is a non-empty open set `outside` bounded by the contour (a union of
components of its complement), and every branch point `a i` lies in it. So no branch point is on or
near the contour, which excludes hard-edge variations.

Asking it on one side is our reading of the equation. It cannot be asked on every side: with a
double pole of `B` on the diagonal the integral jumps across the contour by a multiple of `dΛ`, and
for a circle round a pole of `Ω`, with `Λ` a local primitive of `Ω` up to a factor, the identity
holds outside the circle only. If `Λ` is constant on each path (a path between two simple poles, a
cycle), nothing jumps and `outside` may be the whole complement. As `Ω` is meromorphic, its values
on one side fix it. Its values at isolated points are not read, as in `IsFirstKind`: the Lean value
of a variation form at a pole of `x_0` is junk.
See more: eynard-orantin-topological-recursion, Eq. (5-13).
Catalogue: qt-def-contour-integral-representation-of-a-variation-one-form. -/
structure ContourRepresentation (B : X → X → ℂ) {ι : Type*} (a : ι → X) (Ω : X → ℂ) where
  /-- The number of paths. -/ n : ℕ
  /-- The paths `γ_k` of `∂Ω`. -/ path : Fin n → ℝ → X
  /-- The density `Λ(γ_k(t))`. -/ density : Fin n → ℝ → ℂ
  /-- The paths are `C¹` on `[0, 1]` (`X` read as a real surface). -/ contMDiffOn_path :
    ∀ k, ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (path k) (Icc 0 1)
  /-- The density is continuous along each path. -/ continuousOn_density :
    ∀ k, ContinuousOn (density k) (Icc 0 1)
  /-- The side of the contour on which `Ω` is represented. -/ outside : Set X
  /-- It is open. -/ isOpen_outside : IsOpen outside
  /-- It is not empty. -/ nonempty_outside : outside.Nonempty
  /-- It does not meet the contour. -/ disjoint_path :
    ∀ k, Disjoint outside (path k '' Icc 0 1)
  /-- It is bounded by the contour. -/ frontier_outside_subset :
    frontier outside ⊆ ⋃ k, path k '' Icc 0 1
  /-- The branch points lie on that side. -/ branchPoint_mem : ∀ i, a i ∈ outside
  /-- `Ω` is meromorphic. -/ isMeromorphicForm : IsMeromorphicForm Ω
  /-- `Ω = ∫_{∂Ω} B Λ` on that side, up to isolated points. -/ eq_integral :
    ∀ᶠ p in codiscreteWithin outside, Ω p = bergmanContourIntegral B path density p

end TopologicalRecursion
