import Canon.Lemmas.DerivedGeometry.DG.TupleFibration
import Canon.Lemmas.InfinityCat.CoherentIndexed

/-!
# The family of modules is an inner fibration

Over a `ℚ`-algebra the family of modules maps by an inner fibration to semifree algebras times
pointed finite sets, and its total space is a quasicategory.

## Main results

* `DerivedGeometry.innerFibration_moduleFamilyProj`.
* `DerivedGeometry.quasicategory_moduleFamily`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet HomotopicalAlgebra SSet.modelCategoryQuillen
  MonoidalCategory CartesianMonoidalCategory

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The structure map of the family of modules is the map given by the pair of its simplicial
functor to algebras and its functor to pointed finite sets. -/
lemma moduleFamilyProj_app (d : SimplexCategoryᵒᵖ) (S : (moduleFamily k).obj d) :
    (moduleFamilyProj k).app d S = ((CoherentNerve.mapOfEnriched.{u, u + 1}
      (moduleTuplesToAlgebras k)).app d S,
      CoherentNerve.toNerveApp (isConstantOnEdges_moduleTuplesToFinPtd k) d.unop.len S) :=
  rfl

variable [Algebra ℚ k]

/-- The family of modules is an inner fibration over semifree algebras times pointed finite
sets. -/
theorem innerFibration_moduleFamilyProj : InnerFibration (moduleFamilyProj k) :=
  CoherentNerve.innerFibration_pairing.{u, u + 1} (moduleTuplesToAlgebras k) (moduleTuplesToFinPtd k)
    (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k) (moduleFamilyProj_app k)
    fibration_moduleTuplesToAlgebras_map

/-- The simplices of maps between two tuples of semifree modules form a Kan complex. -/
theorem kanComplex_moduleTuples_hom (X Y : (moduleTuples k).Obj) :
    KanComplex (SimplicialCategory.sHom X Y) := by
  have : KanComplex ((moduleTuplesToAlgebras k).obj X ⟶[SSet.{u}]
      (moduleTuplesToAlgebras k).obj Y) :=
    kanComplex_mapsUnderForms (SemifreeTuple.alg Y).1 (SemifreeTuple.alg X).2
  have := fibration_moduleTuplesToAlgebras_map X Y
  exact isFibrant_of_fibration ((moduleTuplesToAlgebras k).map X Y)

/-- The total space of the family of modules is a quasicategory. -/
theorem quasicategory_moduleFamily : Quasicategory (moduleFamily k) :=
  have : ∀ X Y : (moduleTuples k).Obj, KanComplex (SimplicialCategory.sHom X Y) :=
    kanComplex_moduleTuples_hom k
  CoherentNerve.quasicategory_simplicialNerve

end DerivedGeometry
