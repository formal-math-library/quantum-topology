import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.CycleMaps
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FibreProductMaps
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ClassComponents

/-!
# Cycles with nilpotent image under a map of algebras

## Main results

* `DerivedGeometry.isNilpotent_mapsClass_homOfMap_iff`: the classes of the vertex of a map of
  algebras are those of the images.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A map of algebras makes a cycle nilpotent, as a vertex of the mapping space, exactly when the
image of the cycle is nilpotent in homology. -/
theorem isNilpotent_mapsClass_homOfMap_iff {X Y : (semifreeAlgebras k).Obj} (φ : X.1 ⟶ Y.1)
    (f : zeroCycles X.1) :
    IsNilpotent (ReducedPoints.mapsClass (S := Y.1) (homEquiv' X Y (homOfMap φ)) (𝟙 _) f) ↔
      IsNilpotent (toZeroHomology Y.1 (zeroCyclesMap φ f)) := by
  have := isIso_of_bijective_toAlgHom _ (bijective_constants_zero Y.1)
  let c := constants Y.1 (op ⦋0⦌)
  have h : ReducedPoints.mapsClass (S := Y.1) (homEquiv' X Y (homOfMap φ)) (𝟙 _) f =
      zeroHomologyMap c (toZeroHomology Y.1 (zeroCyclesMap φ f)) := by
    unfold ReducedPoints.mapsClass
    rw [mapsUnderFormsEquiv_homOfMap, (tensorForms Y.1).map_id, Category.comp_id]
    rfl
  rw [h]
  refine ⟨fun h => ?_, fun h => h.map _⟩
  have h' := h.map (zeroHomologyMap (inv c))
  rwa [← AlgHom.comp_apply, ← zeroHomologyMap_comp, IsIso.hom_inv_id, zeroHomologyMap_id] at h'

end DerivedGeometry
