/-
The limit of a form at a face of a configuration space.
-/
import Canon.FieldTheory.BVBFV.Collapse
import Canon.FieldTheoryResults.BVBFV.BulkFace.RelativePositions
import Canon.FieldTheoryResults.BVBFV.GraphSum

/-!
# The limit of a form at a face

Near a face in the bulk of a configuration space some points of a manifold are close to each other.
Such a configuration is given by the point where they come together, the other points, the relative
positions and a small scale.  A form on configurations has a limit at the face when the scale tends
to zero.
-/

open Filter
open scoped Manifold Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV Supplements

variable {n : ℕ} {P : PolarisedManifold n} {k m j r : ℕ} (e : Fin (j + 2) ⊕ Fin r ≃ Fin k)

/-- The bulk points near a face: those on the left of `e` come together at the first point of `x`,
with the relative positions `u` at the scale `t`, and those on the right are the others of `x`. -/
def facePoints (x : Fin (r + 1) → P.M) (t : ℝ) (u : RelativePositions n j) (a : Fin k) : P.M :=
  (e.symm a).elim (collapsingPoints (x 0) t (0, u)) (Fin.tail x)

/-- The velocity of a configuration near a face when its points of collapse and the other points
move with the velocities `w` and the relative positions with the velocity `v`. -/
def faceVelocity (x : P.M) (t : ℝ) (u v : RelativePositions n j)
    (w : ConfigurationVector n (r + 1) m) : ConfigurationVector n k m :=
  (fun a => (e.symm a).elim
    (fun b => show EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × RelativePositions n j) (𝓡∂ (n + 1))
        (fun z => collapsingPoints x t z b) (0, u) (w.1 0, v)) (Fin.tail w.1), w.2)

/-- The limit of the form `θ` at a face, as a form on the relative positions: its last arguments are
the velocities `w` of the points of the face. -/
def faceLimit (θ : (Fin k → P.M) → (Fin m → P.N) → HomForm (ConfigurationVector n k m))
    (x : Fin (r + 1) → P.M) (y : Fin m → P.N) {q : ℕ} (w : Fin q → ConfigurationVector n (r + 1) m)
    (u : RelativePositions n j) : RelativePositions n j [⋀^Fin (j * (n + 1) + n)]→L[ℝ] ℝ :=
  formOfValues fun v => limUnder (𝓝[>] (0 : ℝ)) fun t => formValue (θ (facePoints e x t u) y)
    (Fin.append (fun i => faceVelocity e (x 0) t u (v i) 0)
      fun i => faceVelocity e (x 0) t u 0 (w i))

end FieldTheoryResults.BVBFV
