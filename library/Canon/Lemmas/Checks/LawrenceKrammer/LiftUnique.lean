/-
The lift of a homeomorphism of the punctured disc to Bigelow's covering space is determined by the
base point.
-/
import Canon.Braid.Homological.Representation
import Canon.Lemmas.StandardForms.LawrenceKrammer.Covering

/-!
# The lift that fixes the base point

Bigelow lifts a homeomorphism of the punctured disc to the covering space of the pairs and asks only
that the lift fix the base point.  The library asks in addition that it commute with the covering
transformations.  As soon as there is a puncture the covering space is connected, and the two
conditions determine the same map.

## Main result

* `Checks.LiftUnique.eq_lift_iff`
-/

namespace Checks.LiftUnique

open Braid LKCover

/-- **The lift of the source.** Let the disc have at least one puncture.  A self-map of the covering
space is the lift of the homeomorphism `h` exactly when it is continuous, lies above the action of
`h` on the pairs of points and fixes the base point. -/
theorem eq_lift_iff {P : Finset (Metric.ball (0 : ℂ) 1)} (hP : P.Nonempty) (h : discHomeoGroup P)
    (F : LKCover P → LKCover P) :
    F = lift P h ↔ Continuous F ∧ (∀ x, proj P (F x) = PairConfig.map P h (proj P x)) ∧
      F (base P) = base P := by
  have : PathConnectedSpace (LKCover P) :=
    StandardForms.LawrenceKrammer.pathConnectedSpace_lkCover hP
  constructor
  · rintro rfl
    exact ⟨(isLift_liftFun P h).1, (isLift_liftFun P h).2.1, (isLift_liftFun P h).2.2.2⟩
  · rintro ⟨hF, hproj, hbase⟩
    exact (isCoveringMap_proj P).eq_of_comp_eq hF (isLift_liftFun P h).1
      (funext fun x => (hproj x).trans ((isLift_liftFun P h).2.1 x).symm) (base P)
      (hbase.trans (isLift_liftFun P h).2.2.2.symm)

end Checks.LiftUnique
