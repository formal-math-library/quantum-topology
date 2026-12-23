/-
Lemmas only: the signed ends of the hat triangle maps of based multi-diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.BottomEvaluations
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.MiddleSigns
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.TopVertexEvaluations

/-!
# The signed ends of based triangles

At each of the three vertices the configurations of a regular family of a based multi-diagram are
glued with their signs, so the signs of the broken configurations over a class of index one add
up to zero (Ozsváth and Szabó, proof of Theorem 8.12, with signs).

## Main results

* `FarFloer.Based.hasHatSignedEnds`: the signed ends.
-/

noncomputable section

namespace FarFloer.Based

/-- **The signed ends of the hat triangle maps.** -/
theorem hasHatSignedEnds : HasHatSignedEnds :=
  hasHatSignedEnds_of_gluedSigns fun k => by
    fin_cases k
    exacts [hasHatGluedSigns_top, hasHatGluedSigns_middle, hasHatGluedSigns_bottom]

end FarFloer.Based

end
