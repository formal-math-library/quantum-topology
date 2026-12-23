/-
The operators over the cylinder that orient the trajectories of the instanton equations.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Canon.InstantonFloer.Webs.FloerComplex

/-!
# Linearised instanton operators and their complex versions

A unit vector field `ξ` on a 3-dimensional bifold makes left multiplication by `ξ` a complex
structure on the pairs of a section and a 1-form, which commutes with the symbol of the extended
Hessian.  So the linearised operator along a path of connections can be deformed to a complex linear
one.  The operator of a critical connection interpolates over the cylinder between its complex
version at `-∞` and the linearised operator at `+∞`.

The singular set is a link, along which the field is tangent to it, or empty, for a manifold.

## Main definitions

* `InstantonFloer.Admissible.UnitField`: unit vector fields.
* `InstantonFloer.Admissible.UnitField.pairI`: the complex structure.
* `InstantonFloer.Admissible.pathOperator`: the operators along paths of connections.
* `InstantonFloer.Admissible.endOperator`: the operator of a critical connection.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}

/-- A vector field of length one for the metric `g` on a bifold, given by its components in the
charts.  Every link in a compact oriented three-manifold has a bifold atlas on which they are, up to
homotopy and positive factors, the vector fields of the manifold that have no zeros and are tangent
to the link along it (`GaugeAnalysis.TwistedLinkAtlas.exists_bifold_unitField`).  If the singular set is
empty, these are the smooth vector fields of length one: each is the field of exactly one section of
the tangent bundle (`InstantonFloer.Admissible.UnitField.existsUnique_section`), and every such
section arises (`InstantonFloer.Admissible.UnitField.exists_of_contMDiff`).  The changes of charts
include the half turns about the edges of the singular set, so the field is tangent to the edges
along them.

See more: kronheimer-mrowka-unknot-detector p.63
Convention: the source's field without zeros is scaled to length one; it is smooth in the orbifold charts. -/
structure UnitField {A : BifoldAtlas 3 I M S} (g : BifoldMetric A) where
  /-- The components. -/
  toFun : A.Index → Coord 3 → Coord 3
  /-- They are smooth. -/
  contDiffOn_toFun : ∀ i, ContDiffOn ℝ ∞ (toFun i) (A.domain i)
  /-- The length is one. -/
  unit : ∀ i, ∀ x ∈ A.domain i, ∑ μ, ∑ ν, g.gram i x μ ν * toFun i x μ * toFun i x ν = 1
  /-- The changes of charts carry the components into each other. -/
  fderiv_lift : ∀ i j U ψ, A.IsLift i j U ψ → ∀ r ∈ U, fderiv ℝ ψ r (toFun i r) = toFun j (ψ r)

variable {A : BifoldAtlas 3 I M S} {g : BifoldMetric A}

/-- A path of pairs of a section and a 1-form. -/
abbrev FramePairPath (A : BifoldAtlas 3 I M S) : Type :=
  ℝ → FramePair A

/-- The 1-form `ξ♭` of the field. -/
def UnitField.flat (ξ : UnitField g) (i : A.Index) (x : Coord 3) (μ : Fin 3) : ℝ :=
  ∑ ν, g.gram i x μ ν * ξ.toFun i x ν

/-- The complex structure `(γ, b) ↦ (-b(ξ), γ ξ♭ + *(ξ♭ ∧ b))` on pairs: left multiplication by
the field, `(γ, b)` standing for a quaternion.  It is this left multiplication in each orthonormal
frame of the orientation (`InstantonFloer.Admissible.UnitField.quaternion_pairI`), its square is
`-1` (`InstantonFloer.Admissible.UnitField.pairI_pairI`), and it commutes with the symbol of the
extended Hessian (`InstantonFloer.Admissible.UnitField.pairI_hessianCommutator`).  For this
structure the operator `pathOperator` with the parameter one is `∂̄ + ∂̄*` up to a complex linear
term of order zero: `InstantonFloer.Admissible.exists_isOrderZero_pathOperator_one`.

See more: standard textbooks -/
def UnitField.pairI (ξ : UnitField g) (u : FramePair A) : FramePair A :=
  (fun i x => -∑ μ, ξ.toFun i x μ • u.2 i x μ,
    fun i x μ => ξ.flat i x μ • u.1 i x +
      starTwo g (fun j y α β => ξ.flat j y α • u.2 j y β - ξ.flat j y β • u.2 j y α) i x μ)

open Classical in
/-- A pair cut down to the domains of the charts. -/
def restrictPair (u : FramePair A) : FramePair A :=
  (fun i x => if x ∈ A.domain i then u.1 i x else 0,
    fun i x μ => if x ∈ A.domain i then u.2 i x μ else 0)

/-- The derivative in time of a path of pairs. -/
def timeDeriv (u : FramePairPath A) : FramePairPath A :=
  fun t => (fun i x => deriv (fun s => (u s).1 i x) t,
    fun i x μ => deriv (fun s => (u s).2 i x μ) t)

/-- A path of pairs moved by the time `c`. -/
def shift (c : ℝ) (u : FramePairPath A) : FramePairPath A := fun t => u (t - c)

/-- A path of pairs carried by the rotations `τ` of the frames. -/
def conjugate (τ : FrameZeroForm A) (u : FramePairPath A) : FramePairPath A :=
  fun t => (fun i x => τ i x * (u t).1 i x * star (τ i x),
    fun i x μ => τ i x * (u t).2 i x μ * star (τ i x))

/-- The time `t - T + 2 r T` along a trajectory that slides from late to early as `r` runs from
`0` to `1`. -/
def switchTime (T r t : ℝ) : ℝ := t - T + 2 * r * T

section Operators

variable {w : Set M} (ξ : UnitField g) (π : Perturbation A univ w) {P : BifoldBundle A}
  (L : SpinLift P (univ \ (S ∪ w)))

/-- The operator `(1 - s/2) D - (s/2) I D I + s I` for the extended Hessian `D` at `B`: it is `D`
for `s = 0` and the complex linear part of `D` plus `I` for `s = 1`. -/
def deformedHessian (s : ℝ) (B : FrameOneForm A) (u : FramePair A) : FramePair A :=
  (1 - s / 2) • extendedHessian g π L B u -
    (s / 2) • ξ.pairI (extendedHessian g π L B (ξ.pairI u)) + s • ξ.pairI u

/-- **The interpolation between linearised instanton operators and their complex versions** along a
path `B` of connections over the cylinder.  At the time `t` it is `d/dt + D` for the extended
Hessian `D` of `B t` where `s t = 0`, and it is complex linear where `s t = 1`; in between it is
`d/dt + (1 - s/2) D - (s/2) I D I + s I` with the complex structure `I` of the field.  For `s = 1`
it is `∂̄_B + ∂̄_B*`, for the almost complex structure that carries `∂/∂t` to the field, plus a
complex linear term of order zero: `InstantonFloer.Admissible.exists_isOrderZero_pathOperator_one`.

See more: kronheimer-mrowka-unknot-detector p.62 ; kronheimer-mrowka-unknot-detector p.63
Convention: the source's homotopy is the straight line from `D` to its complex linear part plus `I`; for `s = 1` this gives `∂̄ + ∂̄*` up to a complex linear term of order zero, which leaves orientations unchanged; a missing time derivative counts as zero; values outside the charts' domains are zero. -/
def pathOperator (B : ℝ → FrameOneForm A) (s : ℝ → ℝ) (u : FramePairPath A) : FramePairPath A :=
  fun t => restrictPair (timeDeriv u t + deformedHessian ξ π L (s t) (B t) (u t))

/-- **The operator of a critical connection** `α`, whose determinant orients `α`: over the cylinder
it interpolates between the linearised operator of the constant path `α`, which it is after the time
`0`, and its complex version, which it is before the time `-1`. On a closed 3-manifold, with a link
as singular set or without singular points, the orientations of its determinant line are those of
the source's operator, which is `∂̄_α + ∂̄_α*` before the time `-1`, by a homotopy of operators that
are complex linear near `-∞`: `InstantonFloer.Admissible.existsUnique_equiv_dolbeaultEndOperator`.
On a closed 3-manifold the operator is also of first order over the cylinder and bounded from `L²₁`
to `L²`: `FurtherProofs.InstantonKnot.Official.isCylinderOperator_endOperator`.

See more: kronheimer-mrowka-unknot-detector p.63 ; standard
Convention: the complex version, `d/dt` plus the complex linear part of the extended Hessian and the structure `I`, is `∂̄ + ∂̄*` up to a complex linear term of order zero, which leaves the orientations of the determinant unchanged, and only they are used. -/
def endOperator (α : FrameOneForm A) : FramePairPath A → FramePairPath A :=
  pathOperator ξ π L (fun _ => α) fun t => Real.smoothTransition (-t)

end Operators

end InstantonFloer.Admissible
