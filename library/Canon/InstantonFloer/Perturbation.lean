/-
Holonomy perturbations of the Chern-Simons functional on the complement of a link with an arc in
the 3-sphere, the critical points of the perturbed functional and its extended Hessian.
-/
import Canon.InstantonFloer.Orbifold
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Holonomy perturbations and the perturbed Chern-Simons functional

The gradient of the Chern-Simons functional at a connection `B` is `* F_B`: its derivative in the
direction of a 1-form `b` is the integral of `⟨F_B ∧ b⟩` over the 3-sphere.  A cylinder function
is the average, over a disc of parallel closed curves, of a conjugation invariant function of the
holonomies of `B` around the curves; holonomy perturbations, series of cylinder functions, are
defined in `Canon.InstantonFloer.Homology`.  The derivative of a function `f` at `B` is represented by a 2-form, its variation `ν_B`, so that
`B` is a critical point of the perturbed functional when `F_B + ν_B = 0`, and the extended
Hessian of the perturbed functional is that of `B` plus the derivative of `* ν_B`.

## Main definitions

* `SingularInstanton.sphereIntegral`: the integral of a function over the unit sphere.
* `SingularInstanton.cylinderFunctional`, `SingularInstanton.IsCylinder`: cylinder functions and
  the conditions on their data.
* `SingularInstanton.variation`: the 2-form that represents the derivative of a function of
  connections.
* `SingularInstanton.IsCriticalPoint`: the critical points of the perturbed Chern-Simons functional.
* `SingularInstanton.perturbedHessian`: the extended Hessian of the perturbed functional.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open Metric MeasureTheory

noncomputable section

namespace SingularInstanton

/-- The integral of a function on the unit quaternions over the 3-sphere, for the measure of the
round sphere. -/
def sphereIntegral (F : ℍ[ℝ] → ℝ) : ℝ :=
  ∫ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, F (toQuaternion p)
    ∂(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere

/-- The conditions on the data of a cylinder function on the connections over the open subset
`V` of the sphere.  The maps `q j : S¹ × D² → V`, for `j < l`, are smooth immersions of the solid
torus, `2π`-periodic in the first variable, that agree on the disc `{0} × D²`; the function `h` of
`l` quaternions is smooth and invariant under simultaneous conjugation by a unit quaternion; and
`μ` is a smooth non-negative function on the plane that vanishes outside a smaller disc than the
unit disc `D²` and has integral `1`. -/
def IsCylinder (V : Set ℍ[ℝ]) {l : ℕ} (q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ])
    (h : (Fin l → ℍ[ℝ]) → ℝ) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ j, ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q j p.1 p.2) ∧
    (∀ j y, Function.Periodic (fun τ => q j τ y) (2 * Real.pi)) ∧
    (∀ j τ y, ‖y‖ ≤ 1 → q j τ y ∈ V ∧ Function.Injective
      (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q j p.1 p.2) (τ, y))) ∧
    (∀ j j' y, ‖y‖ ≤ 1 → q j 0 y = q j' 0 y) ∧
    ContDiff ℝ ∞ h ∧
    (∀ (g : ℍ[ℝ]) (w : Fin l → ℍ[ℝ]), ‖g‖ = 1 → h (fun j => g * w j * star g) = h w) ∧
    ContDiff ℝ ∞ μ ∧ (∀ y, 0 ≤ μ y) ∧ (∃ r < 1, ∀ y, r ≤ ‖y‖ → μ y = 0) ∧ ∫ y, μ y = 1

/-- The cylinder function of the data `(q, h, μ)`: the value at the connection form `B` is the
integral over the plane, against the density `μ`, of `h` applied to the holonomies of `B` around
the closed curves `τ ↦ q j τ y`.  The holonomies are those of the `SU(2)` connection on the
complement of the link and the arc, where the bundle is trivial, so they are unit quaternions and
`h` is a function of `l` quaternions; the base point of each circle is `0`. -/
def cylinderFunctional {l : ℕ} (q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ])
    (h : (Fin l → ℍ[ℝ]) → ℝ) (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (B : Form) : ℝ :=
  ∫ y, h (fun j => holonomyAround B fun τ => q j τ y) * μ y

/-- The 2-form `ν` represents the derivative at `B` of the function `f` of connection forms over
the open subset `V` of the sphere: `ν` is smooth on `V` with values in the imaginary quaternions,
it vanishes outside `V`, and for every smooth 1-form `b` with values in the imaginary quaternions
and compact support in `V`, the derivative of `f (B + s b)` at `s = 0` is the integral of
`∑ₐ ⟨ν_a, b_a⟩` over the sphere, that is, of the 3-form `⟨ν ∧ b⟩`. -/
def IsVariation (V : Set ℍ[ℝ]) (f : Form → ℝ) (B ν : Form) : Prop :=
  (∀ a, SmoothOn (ν a) V) ∧ (∀ a x, (ν a x).re = 0) ∧ (∀ a x, x ∉ V → ν a x = 0) ∧
    ∀ b : Form, (∀ a, SmoothOn (b a) (sphere 0 1)) → (∀ a x, (b a x).re = 0) →
      (∃ K ⊆ V, IsCompact K ∧ ∀ a x, x ∉ K → b a x = 0) →
      HasDerivAt (fun s : ℝ => f (B + s • b)) (sphereIntegral fun x => ∑ a, ⟪ν a x, b a x⟫) 0

/-- The variation of the function `f` of connection forms at `B`: the 2-form `ν_B` on the open
subset `V` of the sphere with `df_B(b) = ∫ ⟨ν_B ∧ b⟩` for the 1-forms `b` with compact support in
`V`, so that the gradient of `f` for a metric is `* ν_B`.  It is zero if there is no such 2-form. -/
def variation (V : Set ℍ[ℝ]) (f : Form → ℝ) (B : Form) : Form :=
  open Classical in if h : ∃ ν, IsVariation V f B ν then Classical.choose h else 0

/-- The connection form `B` over the open subset `V` of the sphere is a critical point of the
Chern-Simons functional perturbed by `f`: the sum `F_B + ν_B` of its curvature and of the
variation of `f` at `B` vanishes on `V`.  The Chern-Simons functional enters through its
derivative `b ↦ ∫ ⟨F_B ∧ b⟩` only. -/
def IsCriticalPoint (V : Set ℍ[ℝ]) (f : Form → ℝ) (B : Form) : Prop :=
  ∀ a, ∀ x ∈ V, curvatureForm B a x + variation V f B a x = 0

/-- The extended Hessian at the connection `B` of the Chern-Simons functional perturbed by `f`,
for the metric with Gram matrix `G`: the sum of the extended Hessian of `B` and of the derivative
`b ↦ * (Dν)_B(b)` of the gradient of `f`, acting on the 1-form of a pair `(γ, b)`. -/
def perturbedHessian (V : Set ℍ[ℝ]) (G : Gram) (f : Form → ℝ) (B : Form) (u : Pair) : Pair :=
  extendedHessian G B u +
    (0, starTwo G fun a x => deriv (fun s : ℝ => variation V f (B + s • u.2) a x) 0)

end SingularInstanton
