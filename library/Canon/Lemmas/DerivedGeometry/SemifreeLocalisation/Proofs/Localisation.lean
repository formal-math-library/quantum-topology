import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyClasses
import Canon.Lemmas.DerivedGeometry.SemifreeLocalisation.ConstantForms
import Canon.Lemmas.DerivedGeometry.SemifreeLocalisation.PathObjects
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.StrictPathDiagram
import Canon.Lemmas.InfinityCat.LocalizationBridge
import Canon.Lemmas.InfinityCat.PathObjects.Proofs.Localization
import Canon.Lemmas.InfinityCat.ReplacementAdjunction
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Dg algebras as a localisation

Over a `ℚ`-algebra the infinity-category of connective commutative dg algebras is the localisation
of the ordinary category of semifree algebras at the maps that are bijective on homology, and so is
the infinity-category of animated algebras.

## Main results

* `DerivedGeometry.isLocalizationAt_semifreeAlgebras`, and `isLocalizationAt_algebraConstantForms`
  for the category with the maps of dg algebras
* `DerivedGeometry.isLocalizationAt_semifreeAlgebras_toAnimated`
-/

universe u

open CategoryTheory SSet Opposite Simplicial SimplicialCategory CoherentNerve InfinityCat
  InfinityCat.LocalizationExistence

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- The maps of semifree algebras that are bijective on homology. -/
def semifreeQuasiIsos : MorphismProperty (semifreeAlgebras k).Obj :=
  fun _ _ f => IsHomologyBijective (underlyingAlgMap f)

/-- The maps of dg algebras of morphisms of semifree algebras, as a functor. -/
def semifreeToMaps : (semifreeAlgebras k).Obj ⥤ SemifreeAlgebraMaps k where
  obj R := R
  map f := InducedCategory.homMk (underlyingAlgMap f)
  map_id R := InducedCategory.hom_ext
    ((congrArg underlyingAlgMap homOfMap_id.symm).trans (underlyingAlgMap_homOfMap (𝟙 R.1)))
  map_comp f g := InducedCategory.hom_ext (underlyingAlgMap_comp f g)

variable [Algebra ℚ k]

/-- The projections of the path objects are bijective on homology. -/
theorem semifreeQuasiIsos_proj (Y : (semifreeAlgebras k).Obj) (m : SimplexCategory)
    (t : Fin (m.len + 1)) : semifreeQuasiIsos k ((semifreePathObjects k).proj Y m t) := by
  have e : underlyingAlgMap ((semifreePathObjects k).proj Y m t) ≫ constants Y.1 (op ⦋0⦌) =
      resolutionProj _ ≫ (tensorForms Y.1).map (SimplexCategory.const ⦋0⦌ m t).op := by
    refine (mapsUnderFormsEquiv_homOfMap (X := (semifreePathObjects k).obj Y m) _).symm.trans ?_
    rw [homOfMap_underlyingAlgMap, PathObjects.proj, Equiv.apply_symm_apply]
    refine (mapsUnderFormsEquiv_map _ _).trans (congrArg (· ≫ _) ?_)
    exact Equiv.apply_symm_apply _ _
  refine (isHomologyBijective_constants Y.1 0).of_trans (e ▸ ?_)
  refine (isHomologyBijective_resolutionProj_of_exact fun j hj a ha hda => ?_).trans
    (isHomologyBijective_tensorForms_map Y.1 _)
  exact exists_tensorForms_primitive_of_neg (eq_zero_of_isSemifree_of_neg Y.2) m j hj a ha hda

/-- **Dg algebras as a localisation.**  The map from the ordinary category of semifree algebras to
the infinity-category of dg algebras is the localisation at the maps bijective on homology. -/
theorem isLocalizationAt_semifreeAlgebras :
    IsLocalizationAt (nerveEdges (semifreeQuasiIsos k)) (ofNerve (semifreeAlgebras k).Obj) := by
  have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  refine (semifreePathObjects k).isLocalizationAt_ofNerve _ (semifreeQuasiIsos_proj k)
    fun X Y f hf => (invertsEdge_iff (ofNerve _) _).1 ?_
  refine isInvertibleEdge_of_edge_eq (f := edgeOfHom X Y (homOfMap (underlyingAlgMap f))) ?_
    (IsHomologyBijective.isInvertibleEdge hf)
  exact congrArg (fun f => (edgeOfHom X Y f).edge) (homOfMap_underlyingAlgMap f)

/-- The localisation, from the category of semifree algebras and maps of dg algebras. -/
theorem isLocalizationAt_algebraConstantForms :
    IsLocalizationAt
      (nerveEdges ((semifreeQuasiIsos k).inverseImage (algebraConstantForms k)))
      (nerveMap (algebraConstantForms k) ≫ ofNerve (semifreeAlgebras k).Obj) := by
  have : Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have hid (R : (semifreeAlgebras k).Obj) : semifreeQuasiIsos k (𝟙 R) := by
    rw [← homOfMap_id, semifreeQuasiIsos, underlyingAlgMap_homOfMap]
    exact CommDGAlgCat.isHomologyBijective_id R.1
  exact isLocalizationAt_nerveMap_comp_of_zigzag (isLocalizationAt_semifreeAlgebras k)
    (algebraConstantForms k) (semifreeToMaps k) (fun _ _ _ hf => hf)
    (fun X Y f hf => by
      show semifreeQuasiIsos k (homOfMap (X := X) (Y := Y) (underlyingAlgMap f))
      rwa [homOfMap_underlyingAlgMap])
    (𝟙 (𝟭 _))
    { app := fun R => 𝟙 R
      naturality := fun R S f => (Category.comp_id _).trans ((InducedCategory.hom_ext
        (underlyingAlgMap_homOfMap f.hom)).trans (Category.id_comp f).symm) }
    (fun R => hid R) (fun R => hid R) (𝟙 (𝟭 _))
    { app := fun R => 𝟙 R
      naturality := fun R S f => (Category.comp_id _).trans
        ((homOfMap_underlyingAlgMap f).trans (Category.id_comp f).symm) }
    hid hid

/-- **Animated algebras as a localisation.**  The animated algebras of semifree algebras localise
the category of semifree algebras at the maps bijective on homology. -/
theorem isLocalizationAt_semifreeAlgebras_toAnimated :
    IsLocalizationAt (nerveEdges (semifreeQuasiIsos k))
      (ofNerve (semifreeAlgebras k).Obj ≫ toAnimated k) :=
  isLocalizationAt_comp_of_isEquivalence (isLocalizationAt_semifreeAlgebras k)
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)

end DerivedGeometry

end
