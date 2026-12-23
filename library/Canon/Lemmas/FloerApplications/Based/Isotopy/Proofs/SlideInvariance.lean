/-
Lemmas only: handleslides keep the hat groups of based diagrams with one basepoint.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.SamePaths
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.SlideCycle
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.ThinSlideCounts
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.ThinSlideUnits
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.HatSquareZero

/-!
# Invariance under handleslides

The pairs of thin slides carry units and their triples have one rigid triangle from each generator
to its translate, and their middle pairs have cycles once isotopies keep the hat groups.  So
handleslides keep the hat groups of based diagrams with one basepoint as soon as isotopies do and
triangles have systems for tamed paths and signed ends.

## Main results

* `FarFloer.Based.isSlideInvariant_of_isotopy`: the invariance.
-/

open scoped ENNReal

noncomputable section

namespace FarFloer.Based

open Isotopy (IsMoveRelation IsSlideInvariant IsTranslateInvariant IsFingerInvariant OneBasepoint)

variable [Fact ((1 : ℝ≥0∞) ≤ 4)]

/-- **Handleslides keep the hat groups**, given systems and signed ends of triangles and the
invariance under translates and fingers. -/
theorem isSlideInvariant_of_isotopy
    (hbase : ∀ {N : MultiDiagram 3} (Δ : MultiAnalyticData N),
      N.IsAdmissible → HasTamedTriangleBase Δ 0 1 2)
    (hends : HasHatSignedEnds) (hR : IsMoveRelation HasSameHatGroups)
    (htr : IsTranslateInvariant (OneBasepoint HasSameHatGroups))
    (hfi : IsFingerInvariant (OneBasepoint HasSameHatGroups)) :
    IsSlideInvariant (OneBasepoint HasSameHatGroups) :=
  isSlideInvariant_hasSameHatGroups (fun _ hD => hasSameHatGroups_self hD)
    (fun _ hD => hasHatSquareZero hD) hasThinSlidePairs
    (hasThinSlideMaps_of_counts hbase hends (hasThinMiddleCycles_of_invariance hR htr hfi)
      hasThinSlideCounts) hR

end FarFloer.Based

end
