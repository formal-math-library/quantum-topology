/-
Orientations of the trajectories of the instanton equations of a bundle with w₂ dual to a curve.
-/
import Canon.InstantonFloer.Admissible.FloerData
import Canon.InstantonFloer.Admissible.Orientation.DeterminantLine
import Canon.InstantonFloer.Admissible.Orientation.PathOperators

/-!
# Orientations for admissible bundles

Each generator `β` has the two-element set `Λ(β)` of orientations of the determinant line of an
operator on the cylinder, which is complex linear at `-∞` and the linearised operator of `β` at
`+∞`.  The linearised operator along a trajectory from `x` to `y` has a determinant line too, and
its orientations are the products of those of `x` and `y`.  The kernel of this operator is the
tangent space of the moduli space, so a basis of it takes the orientation of `x` to that of `y` up
to a sign.  A component of dimension one is oriented by the translations in time, and this gives
each of its trajectories a sign.

## Main definitions

* `InstantonFloer.Admissible.OrientationData`: a representative and an orientation for each
  generator.
* `InstantonFloer.Admissible.OrientationData.trajectories`: the moduli spaces of trajectories.
* `InstantonFloer.Admissible.OrientationData.GluesWithSign`: the product `Λ(x, y) = Λ(x) Λ(y)`.
* `InstantonFloer.Admissible.OrientationData.IsFrameSign`: the signs of the bases of a tangent
  space.
* `InstantonFloer.Admissible.OrientationData.IsTrajectorySign`: the signs of the trajectories of
  index one.
-/

open scoped Manifold ContDiff
open Set InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M}

/-- **Orientation data**: an orientation of each generator, an element of the two-element set `Λ(β)`
of orientations of the determinant line of the operator of a representative `β`.  A unit vector
field gives the complex version of the operator.

See more: kronheimer-mrowka-unknot-detector p.63 ; standard
Convention: an element of each two-element set `Λ(β)` turns the Floer complex `⨁ ℤ Λ(β)` into one with the critical classes as basis; another choice changes the signs of generators; representatives are data. -/
structure OrientationData (a : FloerData o w) where
  /-- The unit vector field. -/
  field : UnitField a.metric
  /-- A critical connection in each class. -/
  representative : ∀ x : a.CriticalClass, {c : a.toWebData.CriticalPoint //
    (Quot.mk _ c : a.CriticalClass) = x}
  /-- An orientation of the determinant line of its operator. -/
  orientation : ∀ x, DetOrientation (representative x).1.1.bundle
    (endOperator field a.perturbation (representative x).1.1.spin (representative x).1.1.form)

namespace OrientationData

variable {a : FloerData o w} (d : OrientationData a)

/-- The representative of a generator. -/
def rep (x : a.CriticalClass) : MarkedConnection a.atlas univ w :=
  (d.representative x).1.1

/-- The rotations `τ` are an isomorphism from the marked connection that represents `y` to the
connection `β` on the marked bundle of the representative of `x`. -/
def IsEnd (x y : a.CriticalClass) (τ : FrameZeroForm a.atlas) (β : FrameOneForm a.atlas) : Prop :=
  ∃ h : (d.rep x).bundle.IsConnection β,
    (d.rep y).IsIso ⟨(d.rep x).bundle, β, h, (d.rep x).spin, (d.rep x).isMarking⟩ τ

/-- The trajectories of index `k` from the representative of `x` to a connection in the class `y`:
as the stabiliser of an irreducible connection is the centre, this is the moduli space of
parametrised trajectories of index `k` from `x` to `y`.

See more: kronheimer-mrowka-tait-colorings-instanton p.18 ; standard
Convention: paths of connections in temporal gauge that start exactly at the representative; the dimension of the moduli space at a regular point is the index. -/
def trajectories (x y : a.CriticalClass) (k : ℤ) : Set (ℝ → FrameOneForm a.atlas) :=
  {B | ∃ τ β, d.IsEnd x y τ β ∧
    IsFlowLine a.metric a.perturbation (d.rep x).spin (d.rep x).form β B ∧
      HasIndex a.metric a.perturbation (d.rep x).spin B k}

/-- The velocity of a path of connections, as a path of pairs. -/
def velocity (B : ℝ → FrameOneForm a.atlas) : FramePairPath a.atlas :=
  fun t => (0, fun i x μ => deriv (fun s => B s i x μ) t)

/-- The set `Λ(x, y)` at the path `B` of connections on the bundle of `x`: the orientations of the
determinant line of the linearised operator along `B`. -/
abbrev PathOrientation (x : a.CriticalClass) (B : ℝ → FrameOneForm a.atlas) : Type _ :=
  DetOrientation (d.rep x).bundle
    (pathOperator d.field a.perturbation (d.rep x).spin B fun _ => 0)

/-- **The isomorphism `Λ(x, y) = Λ(x) Λ(y)`**: along the trajectory `B` from `x` to `y`, the
orientation `p` of the determinant line takes the orientation of `x` to `σ` times that of `y`, where
`σ` is `1` or `-1`.  For large times `T`, the operator of `x` early followed by the linearised
operator along `B` late is joined by a path of operators to a complex linear operator early followed
by the operator of `y` late: the place of the switch from the complex linear operator slides along
the trajectory.  Transport along this path carries `p` and the orientation of `x` to the complex
orientation and `σ` times the orientation of `y`, which the isomorphism `τ` of the bundles moves to
the bundle of `x`.

See more: kronheimer-mrowka-unknot-detector p.35 ; kronheimer-mrowka-unknot-detector p.62 ; kronheimer-mrowka-unknot-detector p.63
Convention: an isomorphism of two-element sets, given by its graph; transport along the operators that move the switch to the complex linear operator from before the trajectory to after it; the framing of `p` comes first and adds an even number of unknowns, so that its choice does not change the sign. -/
def GluesWithSign (x y : a.CriticalClass) {B : ℝ → FrameOneForm a.atlas}
    (p : d.PathOrientation x B) (σ : ℤ) : Prop :=
  IsUnit σ ∧ ∃ τ β, d.IsEnd x y τ β ∧
    IsFlowLine a.metric a.perturbation (d.rep x).spin (d.rep x).form β B ∧
      ∃ b f g c, p.IsGivenBy b ∧ Even b.m ∧ (d.orientation x).IsGivenBy f ∧
        (d.orientation y).IsGivenBy g ∧
        IsComplexFraming (d.rep x).bundle
          (pathOperator d.field a.perturbation (d.rep x).spin B fun _ => 1)
          (fun u t => d.field.pairI (u t)) c ∧
        IsTransportSign (d.rep x).bundle
          (fun T r => pathOperator d.field a.perturbation (d.rep x).spin
            (fun t => B (switchTime T r t)) fun t => Real.smoothTransition (-switchTime (-T) r t))
          (fun T => (b.transport (shift T) (shift (-T))).append
            (f.transport (shift (-T)) (shift T)))
          (fun T => (c.transport (shift (-T)) (shift T)).append
            ((g.transport (conjugate τ) (conjugate fun i r => star (τ i r))).transport
              (shift T) (shift (-T))))
          σ

/-- The integer `σ`, which is `1` or `-1`, is the sign of the basis `v` of the tangent space of the
moduli space at the trajectory `B` from `x` to `y`, the kernel of the linearised operator: the
orientation which `v` gives takes the orientation of `x` to `σ` times that of `y`. -/
def IsFrameSign (x y : a.CriticalClass) {k : ℕ} (B : ℝ → FrameOneForm a.atlas)
    (v : Fin k → FramePairPath a.atlas) (σ : ℤ) : Prop :=
  ∃ p : d.PathOrientation x B, p.IsGivenByKernel v ∧ d.GluesWithSign x y p σ

/-- The integer `σ`, which is `1` or `-1`, is the sign of the trajectory `B` of index one from `x`
to `y`.  Its component of the moduli space is a line, which the translations in time orient: its
tangent space has the basis which consists of the velocity of `B`.

See more: kronheimer-mrowka-unknot-detector p.35 ; standard
Convention: a component of dimension one is oriented by the velocity of its trajectories; coherent orientations are those of the complex structure of the unit field; the trajectory's border is put before that of its start; where two choices differ both signs hold. -/
def IsTrajectorySign (x y : a.CriticalClass) (B : ℝ → FrameOneForm a.atlas) (σ : ℤ) : Prop :=
  B ∈ d.trajectories x y 1 ∧ d.IsFrameSign x y B (fun _ : Fin 1 => velocity B) σ

end OrientationData

end InstantonFloer.Admissible
