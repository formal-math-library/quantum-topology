import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedClasses

/-!
# The map of the edge of a map of semifree algebras

The edge of a map of semifree algebras remembers the map.

## Main results

* `DerivedGeometry.simplexMap_algebraEdge`: the map between the vertices of the edge is the map.
-/

universe u

open CategoryTheory Opposite Simplicial SSet

namespace DerivedGeometry

open CommDGAlgCat

variable {k : Type u} [CommRing k] {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The map of dg algebras of the map of semifree algebras of `φ` is `φ`. -/
theorem underlyingAlgMap_algebraMapHom (φ : R.1 ⟶ S.1) :
    underlyingAlgMap (algebraMapHom φ) = φ := by
  have hpv : constants S.1 (op ⦋0⦌) ≫ pointValue S.1 = 𝟙 S.1 :=
    ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun x =>
      (AlgEquiv.ofBijective _ (bijective_constants_zero S.1)).symm_apply_apply x))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pointValue S.1) (constIncl_formsMap φ (op ⦋0⦌))).trans
      ((Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) hpv).trans (Category.comp_id φ))))

/-- The map of dg algebras between the vertices of the edge of `φ` is `φ`. -/
theorem simplexMap_algebraEdge (φ : R.1 ⟶ S.1) :
    simplexMap ((algebraEdge φ).edge : (DGAlgebra k).obj (op ⦋1⦌)) (Fin.zero_le (1 : Fin 2)) =
      φ := by
  refine Eq.trans (congrArg underlyingAlgMap ?_) (underlyingAlgMap_algebraMapHom φ)
  exact CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _

end DerivedGeometry
