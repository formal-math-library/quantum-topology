/-
Trajectories of index one join distinct classes and move at every time.
-/
import Canon.InstantonFloer.Closed.Proofs.Grading.IndexOne
import Canon.InstantonFloer.Closed.Proofs.Grading.Inputs
import Canon.InstantonFloer.Closed.Proofs.Spectral.Grade
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.FreeLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.HalfLines
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyNoBreaking
import Canon.Lemmas.FurtherNotions.InstantonFloer.TrajectoryOrbits

/-!
# The classes of the ends of a trajectory of index one

Connections of one class have one grading, as the flow of a loop is eight times a degree, and the
grading drops by one along a trajectory of index one.  So such a trajectory joins distinct classes.
Its ends are then distinct, so it moves at every time.

## Main results

* `FarTopology.InstantonClosed.ne_of_mem_indexOneTrajectories`: the classes are distinct.
* `FarTopology.InstantonClosed.ne_of_trajectoryOrbits_nonempty`: the form used for the half-lines.
* `FarTopology.InstantonClosed.formVelocity_ne_zero_of_mem_indexOneTrajectories`: it moves.
-/

open Set InstantonFloer.Closed
open FurtherNotions.InstantonFloer (mem_trajectoryOrbits_iff)
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [MeasurableSpace M]
  [BorelSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {δ : ℝ} (d : OrientationData P π)

/-- **A trajectory of index one joins distinct classes.** -/
theorem ne_of_mem_indexOneTrajectories (hδ : IsShift P π δ) {a b : IrreducibleCriticalClass P π}
    {p : (ℝ → Form M) × (M → ℍ[ℝ])} (hp : p ∈ indexOneTrajectories d a b) : a ≠ b := by
  rintro rfl
  obtain ⟨hg, hline, hone⟩ := hp
  have hα : d.rep a ∈ criticalSet P π ∧ IsIrreducible e (d.rep a) :=
    ⟨rep_mem_criticalSet d a, isIrreducible_rep d a⟩
  have hβ : gaugeTransform e p.2 (d.rep a) ∈ criticalSet P π ∧
      IsIrreducible e (gaugeTransform e p.2 (d.rep a)) :=
    ⟨gaugeTransform_mem_criticalSet P π hg hα.1, isIrreducible_gaugeTransform hα.2 hg⟩
  obtain ⟨i, hi, -⟩ := existsUnique_isGrade P π hα.1.1
  have h := grade_eq_add_one_of_hasIndexOne P π hα hβ hline hone hδ hi
    ((isGrade_gaugeTransform_iff P π hα.1.1 hg i).2 hi)
  exact absurd (left_eq_add.1 h) (by decide)

/-- **Classes joined by counted orbits are distinct.** -/
theorem ne_of_trajectoryOrbits_nonempty (hδ : IsShift P π δ) {a b : IrreducibleCriticalClass P π}
    (h : (trajectoryOrbits d a b).Nonempty) : a ≠ b := by
  obtain ⟨O, hO⟩ := h
  obtain ⟨p, hp, -⟩ := mem_trajectoryOrbits_iff.1 hO
  exact ne_of_mem_indexOneTrajectories d hδ hp

/-- **A trajectory of index one moves at every time.** -/
theorem formVelocity_ne_zero_of_mem_indexOneTrajectories (hδ : IsShift P π δ)
    {a b : IrreducibleCriticalClass P π} {p : (ℝ → Form M) × (M → ℍ[ℝ])}
    (hp : p ∈ indexOneTrajectories d a b) (t : ℝ) : formVelocity p.1 t ≠ 0 :=
  formVelocity_ne_zero_of_isFlowLine hp.2.1 (fun heq =>
    ne_of_mem_indexOneTrajectories d hδ hp
      (eq_of_gaugeTransform_rep_eq d hp.1 heq.symm).symm) t

end FarTopology.InstantonClosed

end
