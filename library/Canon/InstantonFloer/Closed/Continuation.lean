/-
Continuation maps between the instanton complexes of two choices of metric and perturbation.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Canon.InstantonFloer.Closed.Complex

/-!
# Continuation maps

Two choices `(e, π)`, `(e', π')` of metric and perturbation are joined by a path of frames, equal
to `e` before the time `0` and to `e'` after the time `1`, and a path of perturbations: the two
given ones cut off, plus a path with compact support in the space of the first.  The continuation
map counts the trajectories of index zero of the time dependent equation.  A form at the time `t`
is written in the frame of that time.

## Main definitions

* `InstantonFloer.Closed.Homotopy P π P' π'`: the interpolating data.
* `InstantonFloer.Closed.Homotopy.IsFlowLine`, `InstantonFloer.Closed.Homotopy.IsRegular`: the
  trajectories of the time dependent equation and their transversality.
* `InstantonFloer.Closed.Homotopy.continuationMap`: the continuation map.
* `InstantonFloer.Closed.IsGradedQuasiIso d d' φ`: a chain map preserving degrees which induces
  isomorphisms of the graded homology groups.
-/

open scoped Manifold ContDiff Quaternion
open Set
open SingularInstanton (Border TransportSign)

noncomputable section

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The matrix of the frame `f` in the frame `e` at a point: `f a = ∑ b, T a b • e b`. -/
def OrientedFrame.transition (e f : OrientedFrame o) (x : M) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun a b => e.isFrame.coeff b x (f.toFun a x)

/-- A field of matrices applied to a form, point by point. -/
def matForm (T : M → Matrix (Fin 3) (Fin 3) ℝ) (A : Form M) : Form M :=
  fun a x => ∑ b, T x a b • A b x

variable [MeasurableSpace M] [BorelSpace M] {e e' : OrientedFrame o}

/-- Interpolating data from `(e, π)` to `(e', π')`: a smooth path of frames, equal to `e` up to the
time `0` and to `e'` from the time `1`, and a smooth path of elements of the space of the first,
zero outside the times in `[0, 1]`, each of whose derivatives has bounded norm.

See more: standard textbooks
Convention: the path of perturbations is the cut-off sum of the two given ones plus such a path; the space of the first is rich enough for transversality. -/
structure Homotopy (P : PerturbationFamily e) (π : P.Element) (P' : PerturbationFamily e')
    (π' : P'.Element) where
  /-- The frame at each time. -/
  frame : ℝ → OrientedFrame o
  /-- The path of extra coefficients. -/
  coeff : ℝ → ℕ → ℝ
  /-- The frame before the time `0`. -/
  frame_left : ∀ t ≤ 0, frame t = e
  /-- The frame after the time `1`. -/
  frame_right : ∀ t, 1 ≤ t → frame t = e'
  /-- The frames vary smoothly. -/
  smooth_frame : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : ℝ × M => e.transition (frame p.1) p.2 a b
  /-- The extra coefficients vary smoothly. -/
  smooth_coeff : ∀ i, ContDiff ℝ ∞ fun t => coeff t i
  /-- They vanish outside `[0, 1]`. -/
  coeff_support : ∀ t, t ∉ Icc (0 : ℝ) 1 → coeff t = 0
  /-- Their derivatives have bounded norm. -/
  coeff_bound : ∀ k, ∃ K, ∀ t, (Summable fun i => P.weight i * |iteratedDeriv k (coeff · i) t|) ∧
    ∑' i, P.weight i * |iteratedDeriv k (coeff · i) t| ≤ K

namespace Homotopy

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}
  (H : Homotopy P π P' π')

/-- The transition matrix from the frame `e` to the frame of the time `t`. -/
def matrix (t : ℝ) : M → Matrix (Fin 3) (Fin 3) ℝ :=
  e.transition (H.frame t)

/-- The gradient at the time `t` for the metric of the frame `e`, in components in `e`. -/
def baseGradient (t : ℝ) (A : Form M) : Form M :=
  (1 - Real.smoothTransition t) • P.gradient π A +
    Real.smoothTransition t •
      matForm (fun x => ((e.transition e' x).det)⁻¹ • (e.transition e' x).transpose)
        (P'.gradient π' (matForm (e.transition e') A)) +
    fun a x => ∑' i, H.coeff t i • P.grad i A a x

/-- The gradient at the time `t` for the metric and in the components of the frame of that time. -/
def gradient (t : ℝ) (A : Form M) : Form M :=
  matForm (fun x => (H.matrix t x).det • (H.matrix t x).transpose⁻¹)
    (H.baseGradient t (matForm (fun x => (H.matrix t x)⁻¹) A))

/-- The matrix field `Ṫ T⁻¹` by which components in the moving frame change. -/
def frameVelocity (t : ℝ) (x : M) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun a b => deriv (fun s => H.matrix s x a b) t) * (H.matrix t x)⁻¹

/-- The linearised flow operator at the time `t` and the connection `A`, without the time
derivative: the extended Hessian with the terms of the moving frame, for the gauge condition of
the metric `dt² + g_t`. -/
def operatorAt (t : ℝ) (A : Form M) (u : Pair M) : Pair M :=
  extendedHessian (H.frame t) A u +
    (fun x => (H.frameVelocity t x).trace • u.1 x,
      (fun a x => deriv (fun s : ℝ => H.gradient t (A + s • u.2) a x) 0) +
        matForm (H.frameVelocity t) u.2)

/-- The path `A`, in the components of the moving frame, solves the time dependent flow equation
`∂A/∂t = *F_A + grad π_t A` from `α` to `β`: for each fixed time it is the equation of
`InstantonFloer.Closed.IsFlowLine`, the downward gradient flow of the perturbed functional.

See more: standard textbooks
Convention: `cs = (1/8π²) ∫ tr (a ∧ da + (2/3) a³)`, gradient `-(1/2π²) *F`, perturbed to `cs - f_π / 2π²` and flowed downwards, time scaled by `2π²`, as for `Closed.IsFlowLine`; cylinder oriented `M × ℝ`; components in the moving frame; exponential convergence is part of the notion. -/
def IsFlowLine (α β : Form M) (A : ℝ → Form M) : Prop :=
  (∀ t, IsConnection (A t)) ∧
    (∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A p.1 a p.2) ∧
    (∀ t a x, deriv (fun s => A s a x) t =
      (matForm (H.frameVelocity t) (A t) + starCurvature (H.frame t) (A t) +
        H.gradient t (A t)) a x) ∧
    IsExpSmall e (Iic 0) (fun t => (0, A t - α)) ∧
    IsExpSmall e (Ici 0) (fun t => (0, A t - β))

/-- The linearised operator of a solution. -/
def linearizedOperator (A : ℝ → Form M) (u : PairPath M) : PairPath M :=
  fun t => timeDeriv u t - H.operatorAt t (A t) (u t)

/-- The data are regular: every solution between critical points, the trivial connection included,
is transversely cut out, the linearised flow equation being onto the decaying families of 1-forms
as in `InstantonFloer.Closed.IsRegular`.

See more: standard textbooks
Convention: solutions are the downward flow lines of `InstantonFloer.Closed.Homotopy.IsFlowLine`; surjectivity of the linearised equation alone, the gauge condition omitted, at irreducible and reducible ends alike; decay at some exponential rate stands for small weights. -/
def IsRegular : Prop :=
  ∀ α ∈ criticalSet P π, ∀ β ∈ criticalSet P' π',
    ∀ A, H.IsFlowLine α β A → ∀ w ∈ sections e, ∃ u ∈ sections e,
      ∀ t, (H.linearizedOperator A u t).2 = (w t).2

variable (d : OrientationData P π) (d' : OrientationData P' π')

/-- The solutions of index zero from the representative of `a` to a connection of the class `b`,
each with the gauge transformation at its end. -/
def indexZeroSolutions (a : IrreducibleCriticalClass P π) (b : IrreducibleCriticalClass P' π') :
    Set ((ℝ → Form M) × (M → ℍ[ℝ])) :=
  {p | p.2 ∈ gaugeGroup M ∧ H.IsFlowLine (d.rep a) (gaugeTransform e' p.2 (d'.rep b)) p.1 ∧
    ∀ u ∈ sections e, H.linearizedOperator p.1 u = 0 → u = 0}

/-- The integer `σ` is the sign of the solution `A` of index zero from `a` to `b`, by the rule of
`InstantonFloer.Closed.IsTrajectorySign` without the translations. -/
def IsSolutionSign (a : IrreducibleCriticalClass P π) (b : IrreducibleCriticalClass P' π')
    (A : ℝ → Form M) (σ : ℤ) : Prop :=
  ∃ g, (A, g) ∈ H.indexZeroSolutions d d' a b ∧
  ∃ bA c : Border (PairPath M) (PairPath M),
    bA.m = 0 ∧ bA.n = 0 ∧
      bA.IsFraming (H.linearizedOperator A) (orientationSections e) (orientationSections e)
        (evalForms M) ∧
      c.IsComplexFraming (pathOperator (fun t => H.operatorAt t (A t)) fun _ => 1)
        (fun u t => pairI (u t)) (fun u t => pairI (u t)) (orientationSections e)
        (orientationSections e) (evalForms M) ∧
      ∃ T₀ : ℝ, ∀ T ≥ T₀,
        TransportSign
          (fun r => pathOperator
            (fun t => H.operatorAt (switchTime T r t) (A (switchTime T r t)))
            fun t => Real.smoothTransition (-switchTime (-T) r t))
          (orientationSections e) (orientationSections e) (evalForms M)
          ((bA.transport (shift T) (shift (-T))).append
            ((d.framing a).transport (shift (-T)) (shift T)))
          ((c.transport (shift (-T)) (shift T)).append
            (((d'.framing b).transport (gaugeConj g) (gaugeConj g⁻¹)).transport
              (shift T) (shift (-T))))
          σ

/-- The continuation map: the signed count of the solutions of index zero.

See more: poudel-lescop-s-invariant p.3 ; standard
Convention: infinite sums and non-unique signs give zero, defaults which compactness and orientability exclude for regular data. -/
def continuationMap :
    (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P' π' →₀ ℤ) :=
  matrixMap fun a b =>
    signedSum (Prod.fst '' H.indexZeroSolutions d d' a b) (H.IsSolutionSign d d' a b)

end Homotopy

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

/-- A map `φ` of modules with endomorphisms `D`, `D'` and parts `deg`, `deg'` of each degree
commutes with them, keeps degrees and induces an isomorphism in each degree of the cycles modulo
the boundaries from one degree higher. -/
def IsDegreeQuasiIso {C C' : Type*} [AddCommGroup C] [AddCommGroup C'] (D : C →ₗ[ℤ] C)
    (deg : ZMod 8 → Submodule ℤ C) (D' : C' →ₗ[ℤ] C') (deg' : ZMod 8 → Submodule ℤ C')
    (φ : C →ₗ[ℤ] C') : Prop :=
  φ ∘ₗ D = D' ∘ₗ φ ∧
    ∀ j : ZMod 8, (deg j).map φ ≤ deg' j ∧
      (∀ y ∈ deg' j, D' y = 0 → ∃ x ∈ deg j, D x = 0 ∧ φ x - y ∈ (deg' (j + 1)).map D') ∧
      ∀ x ∈ deg j, D x = 0 → φ x ∈ (deg' (j + 1)).map D' → x ∈ (deg (j + 1)).map D

/-- The map `φ` is a chain map which sends every degree modulo eight to itself and induces an
isomorphism of the homology in each degree: every cycle of the target of degree `j` differs by
the boundary of a chain of degree `j + 1` from the image of a cycle of degree `j`, and a cycle
whose image is such a boundary is one itself.

See more: standard textbooks -/
def IsGradedQuasiIso (d : OrientationData P π) (d' : OrientationData P' π')
    (φ : (IrreducibleCriticalClass P π →₀ ℤ) →ₗ[ℤ] (IrreducibleCriticalClass P' π' →₀ ℤ)) : Prop :=
  IsDegreeQuasiIso (differential d) (degreePart d) (differential d') (degreePart d') φ

end InstantonFloer.Closed
