/-
The maps of cobordisms shift a rational grading as the source says.
-/
import Canon.Lemmas.AdditionalLemmas.AbsoluteGrading.Proofs.Uniqueness
import Canon.Lemmas.HeegaardFloer.CobordismMap.Proofs.CobordismDegree

/-!
# Rational gradings and the maps of cobordisms

Ozsváth and Szabó characterise their absolute grading by the degrees of the maps `F_{W,s}` of
cobordisms and by that of the homology of the three-sphere.  `FloerAnalysis.IsRationalGrading` asks
for these degrees on the pieces of a cobordism: on the triangles of a two-handle and on the sums
with `S¹ × S²`.  They follow for the maps of all cobordisms.

## Main results

* `AdditionalLemmas.AbsoluteGrading.shiftsDegree_of_isRationalGrading`: the degree of the map of a
  cobordism.
-/

open scoped Polynomial
open FloerAnalysis IsCobordismMap

namespace AdditionalLemmas.AbsoluteGrading

variable {deg : DegreeFamily} {X X' : BasedThreeManifold} {t : X.SpinClass} {t' : X'.SpinClass}
  {n : FloerVertex X .plus t} {n' : FloerVertex X' .plus t'}
  {W : BordismB X.toClosedOrientedManifold X'.toClosedOrientedManifold}
  {s : SpinCStructure W.orientation} {F : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}

/-- **The map of every cobordism** shifts a rational grading by `(c₁(s)² - 2 χ(W) - 3 σ(W)) / 4`,
for structures with torsion first Chern class at the ends. -/
theorem shiftsDegree_of_isRationalGrading (hdeg : IsRationalGrading deg) (h : IsCobordismMap W s F)
    (ht : HasTorsionChernClass X.orientation t) (ht' : HasTorsionChernClass X'.orientation t')
    (hn : 0 < n.diagram.genus) (hn' : 0 < n'.diagram.genus) :
    ∃ r, HasNumber W s r ∧ ShiftsDegree deg F r :=
  (h.shiftsDegree (isAbsoluteGrading_iff.2 hdeg) ht ht' hn hn').2

end AdditionalLemmas.AbsoluteGrading
