/-
The cotangent bundle of the three-sphere in coordinates, and conormals of knots in it.
-/
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The cotangent bundle of the three-sphere

By the round metric a covector at a unit vector `q` of `ℝ⁴` is a vector `p` orthogonal to `q`.
In this way the cotangent bundle of the three-sphere is a six-dimensional submanifold of
`ℝ⁴ × ℝ⁴`, and forms on it are restrictions of forms on `ℝ⁴ × ℝ⁴` to its tangent vectors.

## Main definitions

* `ConifoldTransition.cotangentSphere`: the set of pairs `(q, p)`.
* `ConifoldTransition.cotangentSphereTangent`: its tangent vectors at a point.
* `ConifoldTransition.liouvilleOneForm`, `ConifoldTransition.canonicalForm`: `λ = p dq` and
  `ω₀ = dλ`.
* `ConifoldTransition.liouvilleFlow`: the Liouville flow.
* `ConifoldTransition.conormal`, `ConifoldTransition.unitConormal`,
  `ConifoldTransition.displacedConormal`: the conormal of a closed curve, its unit covectors, and
  its displacement by a one-form on the curve.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace ConifoldTransition

/-- The cotangent bundle `T^*S³` of the unit sphere in `ℝ⁴`: the pairs `(q, p)` of a unit vector
`q` and a vector `p` orthogonal to it, the latter standing for the covector `v ↦ ⟪p, v⟫` of the
sphere at `q`.

See more: ekholm-shende-skeins-branes p.4
See more: ekholm-shende-skeins-branes p.44
Convention: covectors are identified with tangent vectors by the round metric; the bundle is a subset of `ℝ⁴ × ℝ⁴`. -/
def cotangentSphere : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
  {x | ‖x.1‖ = 1 ∧ ⟪x.1, x.2⟫ = 0}

/-- The tangent vectors `(u, w)` of `T^*S³ ⊆ ℝ⁴ × ℝ⁴` at `x = (q, p)`: the derivatives of the two
equations `⟪q, q⟫ = 1` and `⟪q, p⟫ = 0` vanish on them.

See more: standard textbooks
Convention: the equations are evaluated at any point of `ℝ⁴ × ℝ⁴`; they cut out the tangent space at points of `T^*S³`. -/
def cotangentSphereTangent (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
  {v | ⟪x.1, v.1⟫ = 0 ∧ ⟪v.1, x.2⟫ + ⟪x.1, v.2⟫ = 0}

/-- The Liouville form `λ = p dq` on `ℝ⁴ × ℝ⁴`: at `(q, p)` it takes `(u, w)` to `⟪p, u⟫`.  Its
restriction to `T^*S³` is the canonical one-form of the cotangent bundle.

See more: ekholm-shende-skeins-branes p.44 -/
def liouvilleOneForm (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ 0
    ((innerSL ℝ x.2).comp (ContinuousLinearMap.fst ℝ _ _))

/-- The canonical symplectic form `ω₀ = dλ` of `T^*S³`, as a form on `ℝ⁴ × ℝ⁴`: the exterior
derivative of the Liouville form, `dp ∧ dq`.

See more: ekholm-shende-skeins-branes p.44
Convention: the sign is that of `ω₀ = d(p dq) = dp ∧ dq`, so `ω₀((u, w), (u', w')) = ⟪w, u'⟫ - ⟪w', u⟫`. -/
def canonicalForm (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 2]→L[ℝ] ℝ :=
  extDeriv liouvilleOneForm x

/-- The Liouville flow `ψ_s (q, p) = (q, e^s p)`: it multiplies the Liouville form and the
canonical form by `e^s`.

See more: ekholm-shende-skeins-branes p.44 -/
def liouvilleFlow (s : ℝ) (x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
  (x.1, Real.exp s • x.2)

/-- The conormal `N_K` of the knot with parametrisation `γ : ℝ → S³ ⊆ ℝ⁴`: the covectors over
the points of the knot that vanish on the velocity of the knot there.

See more: ekholm-shende-skeins-branes p.4
Convention: meant for a knot, an embedded closed curve in `S³` of period `2π` with non-zero velocity; for other curves the same formula stands as a default, the velocity being zero where the curve is not differentiable, so that the whole fibre over such a point is conormal. -/
def conormal (γ : ℝ → EuclideanSpace ℝ (Fin 4)) :
    Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
  {x | x ∈ cotangentSphere ∧ ∃ t, x.1 = γ t ∧ ⟪x.2, deriv γ t⟫ = 0}

/-- The Legendrian lift `Λ_K` of a knot in the unit cotangent bundle of `S³`: the unit covectors
in the conormal of the knot.

See more: ekholm-shende-skeins-branes p.44
Convention: the cosphere bundle is realised as the covectors of norm one; meant for a knot, where this is the torus of unit normals; for other curves the formula stands as a default, with the whole fibre sphere at a zero velocity. -/
def unitConormal (γ : ℝ → EuclideanSpace ℝ (Fin 4)) :
    Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
  {x | x ∈ conormal γ ∧ ‖x.2‖ = 1}

/-- The conormal of the knot `γ` shifted along the one-form `f(t) dt` of the knot: the covectors
over the points `γ t` whose value on the velocity of `γ` is `f t`.  Every one-form on a circle is
closed; for `f = 0` this is the conormal.

See more: ekholm-shende-skeins-branes p.4
Convention: meant for a knot `γ` of period `2π` and `f` of that period, the form being `f(t) dt`, shifted by any covector field restricting to it; outside that the same formula is the default: velocity zero where `γ` is not differentiable, and the shifts of all parameters united. -/
def displacedConormal (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (f : ℝ → ℝ) :
    Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
  {x | x ∈ cotangentSphere ∧ ∃ t, x.1 = γ t ∧ ⟪x.2, deriv γ t⟫ = f t}

end ConifoldTransition
