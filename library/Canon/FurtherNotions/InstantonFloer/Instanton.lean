/-
Perturbed anti-self-dual connections on the cylinder over an oriented 3-manifold.
-/
import Canon.InstantonFloer.Closed.Trajectory

/-!
# Instantons on a cylinder

A connection on `ℝ × Y` in temporal gauge is a path `A` of connections on the oriented 3-manifold
`Y`, with the curvature `dt ∧ ∂A/∂t + F_A`.  For the product metric and the product orientation it
is anti-self-dual when `∂A/∂t + ⋆F_A = 0`, where `⋆` belongs to the orientation of `Y`.  The metric
and the perturbations are given in a frame of the manifold, whose orientation may be that of `Y` or
the opposite one: so the orientation of `Y` is a datum of its own.

## Main definitions

* `FurtherNotions.InstantonFloer.IsInstanton P π oY α β A`: the path `A` is a perturbed anti-self-dual
  connection on `ℝ × Y` from `α` to `β`, where `Y` is the manifold with the orientation `oY`.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonFloer.Closed

noncomputable section

namespace FurtherNotions.InstantonFloer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] (P : PerturbationFamily e) (π : P.Element)

open Classical in
/-- The sum of `⋆F_A` and the gradient of the perturbation for the orientation `oY` of the manifold.
Both change their sign with the orientation, as the Chern-Simons functional does: where `oY` is
opposite to the orientation `o` of the frame, this is minus the sum for `o`. -/
def orientedField (oY : Manifold.Orientation (𝓡 3) M) (A : Form M) : Form M := fun a x =>
  if oY.toFun x = o.toFun x then vectorField P π A a x else -vectorField P π A a x

/-- The path `A` is a perturbed instanton from `α` at `-∞` to `β` at `+∞`: an anti-self-dual
connection on the cylinder `ℝ × Y` in temporal gauge, where `Y` is the manifold with the orientation
`oY`.  It is smooth, satisfies `∂A/∂t + ⋆F_A + grad f_π = 0` and approaches its two ends
exponentially with all derivatives.  Without a perturbation the equation says exactly that the
connection on `ℝ × Y` is anti-self-dual for the product metric
(`FurtherNotions.InstantonFloer.isInstanton_zero_iff_isAntiSelfDual`).  Where all critical points are
non-degenerate the exponential convergence is automatic: a solution on which the perturbed
functional is bounded has it, by
`FurtherNotions.InstantonFloer.exists_isInstanton_of_bounded_chernSimons`.  These paths are exactly the
instantons on `ℝ × Y` that are in temporal gauge
(`FurtherNotions.InstantonFloer.isCylinderInstanton_temporal_iff`), and a gauge transformation carries
every instanton on `ℝ × Y` to one of them
(`FurtherNotions.InstantonFloer.IsCylinderInstanton.exists_temporal`).

See more: abouzaid-manolescu-sheaf-theoretic-model p.2 ; standard
Convention: product orientation and metric on `ℝ × Y`, the frame of `M` being orthonormal; trivial `SU(2)` bundle, no link; the perturbation changes its sign with the orientation `oY`, so that constant instantons are the critical points; exponential convergence, automatic at non-degenerate ends, is part of the notion. -/
def IsInstanton (oY : Manifold.Orientation (𝓡 3) M) (α β : Form M) (A : ℝ → Form M) : Prop :=
  (∀ t, IsConnection (A t)) ∧
    (∀ a, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × M => A p.1 a p.2) ∧
    (∀ t a x, deriv (fun s => A s a x) t + orientedField P π oY (A t) a x = 0) ∧
    IsExpSmall e (Iic 0) (fun t => (0, A t - α)) ∧
    IsExpSmall e (Ici 0) (fun t => (0, A t - β))

end FurtherNotions.InstantonFloer

end
