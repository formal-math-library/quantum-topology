/-
The Chern-Simons functional, the degree of a gauge transformation and the mod 8 grading of the
critical points by spectral flow from the trivial connection.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Canon.Analysis.SpectralFlow
import Canon.InstantonFloer.Closed.Trajectory

/-!
# The mod 8 grading

The grade of a connection `α` is the spectral flow of the extended Hessians along a path of
connections from the trivial connection to `α`, counted modulo eight, where an eigenvalue zero at an
end counts as negative; Floer's grading is that number less three.

## Main definitions

* `InstantonFloer.Closed.chernSimons e A`: the Chern-Simons functional.
* `InstantonFloer.Closed.gaugeDegree e g`: the degree of a gauge transformation.
* `InstantonFloer.Closed.shiftedHessian P π δ A`: the operator `L_A - δ`.
* `InstantonFloer.Closed.IsShift P π δ`: `δ` is below the non-zero eigenvalues of `L` at the
  trivial connection and below all those at the irreducible critical points, in absolute value.
* `InstantonFloer.Closed.IsPath A A' B`: `B` is a smooth path of connections from `A` to `A'`.
* `InstantonFloer.Closed.IsGrade P π α i`: the class `i` is the grade of `α`.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  [MeasurableSpace M] [BorelSpace M]

/-- The Chern-Simons functional `(1 / 8π²) ∫ tr (a ∧ da + (2/3) a ∧ a ∧ a)` of a connection: in
the frame it is `-(1 / 4π²)` times the integral of
`∑ a, ⟨A a, (*F) a - (1/3) [A (a+1), A (a+2)]⟩`, as `tr (XY) = -2 ⟨X, Y⟩`. For a connection it is
`Gauge.chernSimons` of the same `SU(2)` connection, the integral of that three-form for the
orientation of the frame (`InstantonFloer.Closed.gauge_chernSimons_gaugeConnection`).

See more: hikami-quantum-invariant-brieskorn p.1 ; standard
Convention: `tr` is the trace of the two-by-two matrices, twice the real part of a quaternion, and `A` is read in the frame; the integer level of the quantum theory multiplies the functional and is no part of it. Meant for connections on closed manifolds. -/
def chernSimons (A : Form M) : ℝ :=
  -(1 / (4 * Real.pi ^ 2)) *
    l2Inner e A (starCurvature e A - (1 / 3 : ℝ) • fun a x => ⁅A (a + 1) x, A (a + 2) x⁆)

/-- The degree of a gauge transformation `g : M → SU(2) = S³`: the integral of the pull-back of
the volume form of the unit quaternions, divided by the volume `2π²`. On a closed oriented manifold
it is the degree of the map `g : M → S³`, the integer `n` with `g_* [M] = n [S³]`:
`InstantonFloer.Closed.gaugeDegree_eq_iff_exists_boundary`.

See more: standard textbooks
Convention: `S³` is oriented so that `(i, j, k)` is positive at `1`; the formula is meant for gauge transformations of closed manifolds, maps to the unit quaternions, and elsewhere it is just this integral. -/
def gaugeDegree (g : M → ℍ[ℝ]) : ℝ :=
  1 / (2 * Real.pi ^ 2) *
    ∫ x, ⟪(g x)⁻¹ * e.deriv 0 g x, ((g x)⁻¹ * e.deriv 1 g x) * ((g x)⁻¹ * e.deriv 2 g x)⟫
      ∂Manifold.frameVolume e.toFun

variable {e} (P : PerturbationFamily e) (π : P.Element)

/-- The operator `L_A - δ` as a partially defined linear operator whose domain is the smooth pairs
of a 0-form and a 1-form with values in the Lie algebra: its graph is the linear span of the
pairs `(u, L_A u - δ u)`. At a connection the graph is this set of pairs itself
(`InstantonFloer.Closed.mem_graph_shiftedHessian_iff`). Its eigenvectors contain an orthonormal
basis of the square-integrable pairs, and its adjoint has no further eigenvectors
(`FarTopology.InstantonClosed.exists_eigenBasis_shiftedHessian`,
`FarTopology.InstantonClosed.mem_eigenspace_shiftedHessian_of_adjoint`).

See more: standard textbooks
Convention: meant for connections on closed manifolds, where the Hessian is linear on smooth pairs, so that the span is the graph itself and no choice is made; eigenvectors are smooth pairs, as elliptic regularity gives for the closed operator. -/
def shiftedHessian (δ : ℝ) (A : Form M) :
    ((M → ℍ[ℝ]) × Form M) →ₗ.[ℝ] ((M → ℍ[ℝ]) × Form M) :=
  (Submodule.span ℝ
    {p : Pair M × Pair M | IsSmoothPair p.1 ∧ p.2 = hessian P π A p.1 - δ • p.1}).toLinearPMap

/-- The number `δ` is a shift for the perturbation: it is positive, less than the absolute value
of every non-zero eigenvalue of the extended Hessian at the trivial connection and less than that
of every eigenvalue at every irreducible critical point. If the reducible critical points are the
gauge images of the trivial connection, this is to say that `δ` is less than `|μ|` for all
eigenvalues `μ` at every critical point, except for zero at the reducible ones
(`FarTopology.InstantonClosed.isShift_iff_forall_mem_criticalSet`). The flow along a path does not
depend on the shift (`FarTopology.InstantonClosed.isSpectralFlow_shiftedHessian_unique`), and if
there are finitely many irreducible critical points up to gauge, there is a shift exactly when they
are non-degenerate (`FarTopology.InstantonClosed.exists_isShift_iff`).

See more: standard textbooks
Convention: meant for closed integral homology spheres whose only reducible critical points are gauge images of the trivial one, so with its eigenvalues; irreducible ones are non-degenerate, as for generic perturbations: with a degenerate one there is no shift and so no grading. -/
def IsShift (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ (A : Form M) (μ : ℝ), (A = 0 ∧ μ ≠ 0) ∨ (A ∈ criticalSet P π ∧ IsIrreducible e A) →
    (∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian P π A u = μ • u) → δ < |μ|

/-- A smooth path of connections `B` from `A` to `A'`, parametrised by `[0, 1]`. It is a connection
on the cylinder `ℝ × M` in temporal gauge (`InstantonFloer.Closed.isPath_iff_exists_connection`),
and any two connections are joined by one (`InstantonFloer.Closed.exists_isPath_of_isConnection`).
The smooth families of connections over the closed interval are exactly the restrictions of these
paths (`InstantonFloer.Closed.exists_isPath_eqOn_iff`).

See more: standard textbooks
Convention: the path is given at every time; only its times in `[0, 1]` are used. -/
def IsPath (A A' : Form M) (B : ℝ → Form M) : Prop :=
  B 0 = A ∧ B 1 = A' ∧ (∀ t, IsConnection (B t)) ∧
    ∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => B p.1 a p.2

/-- The class `i` modulo eight is the grade of the connection `α`: the spectral flow of the extended
Hessians `L` along a smooth path of connections from the trivial connection to `α`.  An eigenvalue
zero of `L` at an end of the path counts as negative: the flow is that of `L - δ`, for a positive
`δ` less than the absolute value of every non-zero eigenvalue of `L` at the two ends.  A connection
of a closed manifold has exactly one grade (`FarTopology.InstantonClosed.existsUnique_isGrade`), and
along a trajectory of index one the grade falls by one
(`FarTopology.InstantonClosed.grade_eq_add_one_of_hasIndexOne`).  Floer's grading is `i - 3`, of the
other parity.

Convention: the source's restrictions `π = 0` and `α` flat are dropped, as the complex is that of the perturbed functional: `L` has the perturbation's derivative; zero counts as negative at both ends; crossings to positive count `+1`; `i` starts at the trivial connection, Floer's is `i - 3`; no `Z/2` grading.

`L` is the extended Hessian of the perturbed Chern-Simons functional, whose critical points generate
the complex: only with the perturbation in it does the grade fall by one along every trajectory of
index one.  Here `α` may be any connection, also a flat one whose first cohomology is not zero.
Without a perturbation `L` is the odd signature operator, and on a homology sphere `i - 3` is the
class of its flow in `Gauge.IsSpectralFlow`, the invariant of a flat connection that is defined in
ohtsuki-problems-invariants, page 103.  The two are compared for every connection of a closed
manifold in `FarTopology.InstantonClosed.isSpectralFlow_iff_isGrade`.

See more: ohtsuki-problems-invariants p.103 ; poudel-lescop-s-invariant p.3 ; standard -/
def IsGrade (α : Form M) (i : ZMod 8) : Prop :=
  ∃ (δ : ℝ) (B : ℝ → Form M) (n : ℤ),
    (0 < δ ∧ ∀ (A : Form M) (μ : ℝ), A = 0 ∨ A = α → μ ≠ 0 →
      (∃ u, IsSmoothPair u ∧ u ≠ 0 ∧ hessian P π A u = μ • u) → δ < |μ|) ∧ IsPath 0 α B ∧
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n ∧ (n : ZMod 8) = i

end InstantonFloer.Closed
