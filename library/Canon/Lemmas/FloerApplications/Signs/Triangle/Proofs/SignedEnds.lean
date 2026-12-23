/-
Lemmas only: the signed ends of the triangles of a diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.FirstVertexSigned
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.MiddleVertexSigned
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.SignedEndsAssembly
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.TopVertexEvaluations

/-!
# The signed ends of triangles

The configurations at each of the three vertices are glued with their signs, so the signed ends
of the triangles of index one vanish.

## Main results

* `FarFloer.Signs.hasSignedEnds`: the signed ends.
-/

noncomputable section

namespace FarFloer.Signs

/-- **The signed ends of triangles.** -/
theorem hasSignedEnds : HasSignedEnds :=
  hasSignedEnds_of_gluedSigns
    fun | 0 => hasGluedSigns_top | 1 => hasGluedSigns_middle | 2 => hasGluedSigns_first

end FarFloer.Signs

end
