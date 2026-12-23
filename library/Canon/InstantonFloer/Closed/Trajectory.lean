/-
Critical points and trajectories of the perturbed Chern-Simons functional of an oriented integral
homology 3-sphere, and the admissible perturbations.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Canon.InstantonFloer.Closed.Perturbation

/-!
# Critical points, trajectories and admissible perturbations

The Lie algebra `su(2)` carries the inner product of the imaginary quaternions, half of `-tr (XY)`.
For it the Chern-Simons functional `cs(a) = (1 / 8π²) ∫ tr (a ∧ da + (2/3) a³)` has the gradient
`-(1 / 2π²) *F`.  So the functional perturbed by `π`, namely `CS_π = cs - f_π / 2π²`, has the
gradient `-(1 / 2π²) (*F + grad π)`.  Its critical points are the solutions of
`*F_A + grad π A = 0`, and its downward gradient lines, for a time in which the constant `1 / 2π²`
is absorbed, are the paths with `∂A/∂t = *F_A + grad π A`: the perturbed anti-self-dual connections
on `M × ℝ` in temporal gauge.

## Main definitions

* `InstantonFloer.Closed.criticalSet P π`: the critical connections.
* `InstantonFloer.Closed.hessian P π A`: the extended Hessian of the perturbed functional.
* `InstantonFloer.Closed.IsNondegenerate P π A`: a critical point is non-degenerate.
* `InstantonFloer.Closed.IsFlowLine P π α β A`: a trajectory from `α` to `β`.
* `InstantonFloer.Closed.IsRegular P π A`: a trajectory is transversely cut out.
* `InstantonFloer.Closed.IsSmall P π`, `InstantonFloer.Closed.IsGeneric P π`: the small and the
  generic perturbations; `InstantonFloer.Closed.IsAdmissible P π`: those that are both.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] (P : PerturbationFamily e) (π : P.Element)

/-- A path of pairs of forms. -/
abbrev PairPath (M : Type*) : Type _ := ℝ → Pair M

/-- The vector field `*F_A + grad π A` of the perturbed Chern-Simons functional. -/
def vectorField (A : Form M) : Form M :=
  starCurvature e A + P.gradient π A

/-- The critical points, in the space of all connections, of the perturbed Chern-Simons functional:
the connections `A` with `*F_A + grad π A = 0`.  These are points of the affine space of
connections and not gauge classes: the set is stable under gauge transformations, and the perturbed
representation variety is its quotient `InstantonFloer.Closed.CriticalClass` by the gauge group,
whose irreducible part is `InstantonFloer.Closed.IrreducibleCriticalClass`.  For `π = 0` it is the set of flat connections.

See more: kronheimer-mrowka-dehn-surgery-fundamental p.3 ; standard
Convention: `SU(2)` instanton theory of the trivial bundle over a closed oriented 3-manifold; critical connections themselves, the quotient by gauge being taken afterwards; the functional is `cs - f_π / 2π²`. -/
def criticalSet : Set (Form M) :=
  {A | IsConnection A ∧ vectorField P π A = 0}

/-- The extended Hessian `(γ, b) ↦ (d_A^* b, d_A γ + * d_A b + D(grad π)_A b)` at the `SU(2)`
connection `A` of the perturbed Chern-Simons functional of instanton theory: the operator on
0-forms and 1-forms with values in `su(2)` that joins the Hessian `* d_A + D(grad π)_A` to the
gauge fixing operators.

See more: kronheimer-mrowka-tait-colorings-instanton p.13 ; standard
Convention: `M` is meant closed, with the trivial `SU(2)` bundle and the metric of the frame; the page has `-d_A^*` and `-d_A` where this has `d_A^*` and `d_A`, the same operator after `γ ↦ -γ`; it is written there without a perturbation, whose linearised gradient is added to the block on 1-forms. -/
def hessian (A : Form M) (u : Pair M) : Pair M :=
  extendedHessian e A u + (0, P.gradientDeriv π A u.2)

/-- A smooth pair of a 0-form and a 1-form with values in the imaginary quaternions. -/
def IsSmoothPair (u : Pair M) : Prop :=
  ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u.1 ∧ (∀ x, (u.1 x).re = 0) ∧ IsConnection u.2

/-- A critical point `A` of the perturbed Chern-Simons functional on `SU(2)` connections is
non-degenerate in the directions transverse to its gauge orbit: a smooth pair in the kernel of the
extended Hessian has 1-form zero, and its function is parallel for `A`.  At an irreducible
connection this says that the extended Hessian is injective, and at the trivial connection that
there is no first cohomology.

See more: kronheimer-mrowka-unknot-detector p.31 ; standard
Convention: trivial `SU(2)` bundle, empty link; meant for critical points on a closed `M`, reducible ones included, where the kernel is the sum of the harmonic 0- and 1-forms of the perturbed complex; at other connections it is only this condition on the operator. -/
def IsNondegenerate (A : Form M) : Prop :=
  ∀ u, IsSmoothPair u → hessian P π A u = 0 → u.2 = 0 ∧ covDeriv e A u.1 = 0

/-- The derivative in time of a path of pairs, pointwise. -/
def timeDeriv (u : PairPath M) : PairPath M :=
  fun t => (fun x => deriv (fun s => (u s).1 x) t, fun a x => deriv (fun s => (u s).2 a x) t)

variable (e) in
/-- The path of pairs `u` is exponentially small on the set `S` of times, with all derivatives in
time and along the frame. -/
def IsExpSmall (S : Set ℝ) (u : PairPath M) : Prop :=
  ∃ δ > 0, ∀ (j : ℕ) (w : List (Fin 3)), ∃ C : ℝ, ∀ t ∈ S, ∀ x,
    ‖e.iteratedDeriv w (timeDeriv^[j] u t).1 x‖ ≤ C * Real.exp (-δ * |t|) ∧
      ∀ a, ‖e.iteratedDeriv w ((timeDeriv^[j] u t).2 a) x‖ ≤ C * Real.exp (-δ * |t|)

variable (e) in
/-- The smooth sections over the cylinder `ℝ × M` with values in the imaginary quaternions that
decay exponentially at both ends with all derivatives. -/
def sections : Set (PairPath M) :=
  {u | ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => (u p.1).1 p.2) ∧
      (∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => (u p.1).2 a p.2) ∧
      (∀ t x, ((u t).1 x).re = 0 ∧ ∀ a, ((u t).2 a x).re = 0) ∧ IsExpSmall e univ u}

/-- The linearised operator `d/dt - L_{A t}` of a path of connections, `L` the extended Hessian:
the linearisation of the flow equation together with the gauge fixing condition on the
cylinder. -/
def linearizedOperator (A : ℝ → Form M) (u : PairPath M) : PairPath M :=
  fun t => timeDeriv u t - hessian P π (A t) (u t)

/-- The path `A` is a trajectory of the perturbed functional from `α` at `-∞` to `β` at `+∞`: a
smooth path of connections with `∂A/∂t = *F_A + grad π A` which approaches its two ends
exponentially with all derivatives.  This is a perturbed anti-self-dual connection on `M × ℝ` in
temporal gauge and a downward gradient line of the perturbed functional `cs - f_π / 2π²`, in a
time scaled by `2π²`.

See more: standard textbooks
Convention: `cs = (1/8π²) ∫ tr (a ∧ da + (2/3) a³)`, gradient `-(1/2π²) *F` in the inner product of imaginary quaternions; the downward flow of `cs - f_π / 2π²` in time scaled by `2π²`; cylinder oriented `M × ℝ`; `M` meant closed; exponential convergence, automatic at non-degenerate ends, is part of the notion. -/
def IsFlowLine (α β : Form M) (A : ℝ → Form M) : Prop :=
  (∀ t, IsConnection (A t)) ∧
    (∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A p.1 a p.2) ∧
    (∀ t a x, deriv (fun s => A s a x) t = vectorField P π (A t) a x) ∧
    IsExpSmall e (Iic 0) (fun t => (0, A t - α)) ∧
    IsExpSmall e (Ici 0) (fun t => (0, A t - β))

/-- The trajectory `A` is transversely cut out, that is, its obstruction space (the second
cohomology of the deformation complex) vanishes: every decaying family of 1-forms is the 1-form
part of the linearised operator of some decaying section, so the linearisation of the flow
equation, the self-dual part `d⁺_A` with the linearised perturbation, is onto.  Between
irreducible non-degenerate ends the whole linearised operator, gauge fixing included, is then
onto; the gauge condition is no part of the notion, as no operator with it is onto for the
constant trajectory at the trivial connection, whose stabiliser is `SU(2)`.

See more: standard textbooks
Convention: the linearised equation alone, at irreducible and reducible ends alike; meant for trajectories, else only this condition; decay at some exponential rate stands for small-weight Sobolev spaces, unweighted at non-degenerate irreducible ends; `M` is meant closed. -/
def IsRegular (A : ℝ → Form M) : Prop :=
  ∀ w ∈ sections e, ∃ u ∈ sections e, ∀ t, (linearizedOperator P π A u t).2 = (w t).2

/-- Every trajectory with both ends in the set `S` of connections is transversely cut out. -/
def HasRegularTrajectories (S : Set (Form M)) : Prop :=
  ∀ α ∈ S, ∀ β ∈ S, ∀ A, IsFlowLine P π α β A → IsRegular P π A

/-- The perturbation `π` keeps the trivial connection as the only reducible critical point up to
gauge, and keeps it non-degenerate.

See more: standard textbooks -/
def HasOnlyTrivialReducible : Prop :=
  (0 : Form M) ∈ criticalSet P π ∧ IsNondegenerate P π 0 ∧
    ∀ A ∈ criticalSet P π, ¬ IsIrreducible e A → ∃ g ∈ gaugeGroup M, A = gaugeTransform e g 0

/-- The perturbation `π` is small: it lies in a ball around `0` in the space of perturbations all
of whose elements keep the trivial connection as the only reducible critical point up to gauge and
keep it non-degenerate.

See more: standard textbooks
Convention: small means in such a ball around zero, not only having the two properties; meant for a closed integral homology 3-sphere. -/
def IsSmall : Prop :=
  ∃ r : ℝ, P.norm π < r ∧ ∀ π' : P.Element, P.norm π' < r → HasOnlyTrivialReducible P π'

/-- The perturbation `π` is generic: every critical point of the perturbed functional is
non-degenerate, and every trajectory between two critical points is transversely cut out.

See more: kronheimer-mrowka-tait-colorings-instanton p.18 ; standard
Convention: called good on the page; trivial `SU(2)` bundle over a closed 3-manifold, no web, where critical points may be reducible: there non-degenerate means transversely to the gauge orbit, and a trajectory with such an end is regular for exponentially decaying sections; no smallness is asked. -/
def IsGeneric : Prop :=
  (∀ A ∈ criticalSet P π, IsNondegenerate P π A) ∧ HasRegularTrajectories P π (criticalSet P π)

/-- The perturbation `π` is admissible in Floer's theory of integral homology 3-spheres: it is
small, so that the trivial connection is still, up to gauge, the only reducible critical point, and
it is generic, so that all critical points are non-degenerate and all trajectories, those with an
end at the trivial connection included, are transversely cut out.

See more: standard textbooks
Convention: for the trivial `SU(2)` bundle of a closed integral homology 3-sphere, not a non-integral bundle: its trivial connection is a reducible critical point of every perturbation, and smallness, keeping it the only one, stands in for having none; trajectories to it decay exponentially (weighted spaces). -/
def IsAdmissible : Prop :=
  IsSmall P π ∧ IsGeneric P π

end InstantonFloer.Closed
