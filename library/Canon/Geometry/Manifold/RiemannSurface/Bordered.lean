import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Riemann surfaces with boundary

A Riemann surface with boundary is a smooth surface with boundary whose changes of charts are
holomorphic at the points of the open half-plane. The model half-plane `EuclideanHalfSpace 2` is
read as the closed upper half-plane of `ℂ` through its second coordinate as real part and its
first coordinate as imaginary part, so that increasing real part runs along the boundary with
the surface on the left.

## Main definitions

* `BorderedRiemannSurface`: Riemann surfaces with boundary.
* `BorderedRiemannSurface.IsBiholomorphism`: a diffeomorphism holomorphic, with its inverse, at
  interior points.
* `BorderedRiemannSurface.boundarySpeed`: the signed speed of a curve along the boundary.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace EuclideanHalfSpace

/-- The complex number `v 1 + i v 0` of a point `v` of the model half-plane. -/
def toComplex (v : EuclideanHalfSpace 2) : ℂ := ⟨v.val 1, v.val 0⟩

/-- The point of the model half-plane of a complex number with non-negative imaginary part; below
the real line the imaginary part is replaced by `0`. -/
def ofComplex (z : ℂ) : EuclideanHalfSpace 2 :=
  (𝓡∂ 2).symm (WithLp.toLp 2 ![z.im, z.re])

end EuclideanHalfSpace

namespace BorderedRiemannSurface

/-- A map `f` between pieces of the model half-plane, defined on `s`, is holomorphic at the points
of `s` in the open half-plane. -/
def IsHolomorphicInside (f : EuclideanHalfSpace 2 → EuclideanHalfSpace 2)
    (s : Set (EuclideanHalfSpace 2)) : Prop :=
  DifferentiableOn ℂ (EuclideanHalfSpace.toComplex ∘ f ∘ EuclideanHalfSpace.ofComplex)
    {z | 0 < z.im ∧ EuclideanHalfSpace.ofComplex z ∈ s}

end BorderedRiemannSurface

open BorderedRiemannSurface (IsHolomorphicInside) in
/-- A Riemann surface with boundary: a Hausdorff space with charts in the closed upper half-plane
whose changes of charts are smooth up to the boundary and holomorphic inside. It need be neither
connected nor compact.

See more: standard textbooks
Convention: as for `RiemannSurface`, a countable basis is not asked for; the half-plane is the upper half-plane through `EuclideanHalfSpace.toComplex`, so the boundary is oriented with the surface on its left. -/
class BorderedRiemannSurface (X : Type*) [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] : Prop extends IsManifold (𝓡∂ 2) ∞ X, T2Space X where
  isHolomorphicInside : ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
    ∀ e' ∈ atlas (EuclideanHalfSpace 2) X, IsHolomorphicInside (e' ∘ e.symm) (e.symm ≫ₕ e').source

namespace BorderedRiemannSurface

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]

/-- A map of Riemann surfaces with boundary is holomorphic: it is continuous up to the boundary
and holomorphic at interior points, in every chart of the source and every chart of the target.
Continuity makes the domain of each chart expression open. -/
def IsHolomorphic (f : X → Y) : Prop :=
  Continuous f ∧ ∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ e' ∈ atlas (EuclideanHalfSpace 2) Y,
    IsHolomorphicInside (e' ∘ f ∘ e.symm) (e.target ∩ e.symm ⁻¹' (f ⁻¹' e'.source))

/-- A biholomorphism of Riemann surfaces with boundary: a diffeomorphism up to the boundary which
is, with its inverse, holomorphic at interior points. -/
def IsBiholomorphism (Φ : X ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ Y) : Prop :=
  IsHolomorphic Φ ∧ IsHolomorphic Φ.symm

/-- The speed at time `t ∈ s` of a curve `γ` along the boundary: the rate of change of the real
part of the coordinate, in the chart at `γ t`. It is positive where `γ` follows the boundary
orientation, the surface lying on its left. -/
def boundarySpeed (γ : ℝ → X) (s : Set ℝ) (t : ℝ) : ℝ :=
  derivWithin (fun u => (chartAt (EuclideanHalfSpace 2) (γ t) (γ u)).val 1) s t

end BorderedRiemannSurface
