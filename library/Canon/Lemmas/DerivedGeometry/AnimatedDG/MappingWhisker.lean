import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingInvariance
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MapsToPoints
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.Lemmas.InfinityCat.CoherentStrictSquare

/-!
# Composition in the simplicial category of semifree algebras as composition of algebras

Composition with a map of semifree algebras on the mapping objects is the map of mapping spaces
given by the map of algebras.

## Main results

* `DerivedGeometry.eHomWhiskerLeft_homOfMap`
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {Y Z : (semifreeAlgebras k).Obj}

/-- Composition with a map of algebras on the mapping objects is composition on the mapping
spaces. -/
theorem eHomWhiskerLeft_homOfMap (X : (semifreeAlgebras k).Obj) (f : Y.1 ⟶ Z.1) :
    eHomWhiskerLeft SSet X (homOfMap f) = mapsPostcomp X.1 f := by
  ext d φ
  apply (mapsUnderFormsEquiv X.1 Z.1 d).injective
  refine Eq.trans ?_ (mapsUnderFormsEquiv_postcomp f d φ).symm
  refine (congrArg (mapsUnderFormsEquiv X.1 Z.1 d)
    (CoherentNerve.eHomWhiskerLeft_app X (homOfMap f) d φ)).trans ?_
  exact mapsUnderFormsEquiv_sComp φ _

end DerivedGeometry
