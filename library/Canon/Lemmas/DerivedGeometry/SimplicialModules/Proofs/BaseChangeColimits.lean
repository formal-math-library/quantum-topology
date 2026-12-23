import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.FibreColimits
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PullbackColimits
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FamilyTransport
import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows

/-!
# Base change of modules over simplicial algebras preserves colimits

Base change along a map of simplicial algebras has a right adjoint, so it preserves colimits.
With the colimits of the fibres this shows that pullback of quasi-coherent sheaves preserves
small colimits over any commutative ring.

## Main results

* `DerivedGeometry.exists_isAssociatedFunctor_preservesColimitsOfShape_simplicialModuleFamilyProj`.
* `DerivedGeometry.Prestack.preservesSmallColimits_qcPullback_of_commRing`, with its monoidal
  form.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization CobordismGeneral.Localisation

namespace DerivedGeometry

open SimplicialModuleTuple

variable (k : Type u) [CommRing k]

/-- **Base change along a map of simplicial algebras preserves colimits.** -/
theorem exists_isAssociatedFunctor_preservesColimitsOfShape_simplicialModuleFamilyProj
    (L : SSet.{u + 1}) {A B : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌}
    (φ : Edge A B) :
    ∃ F, IsAssociatedFunctor (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1)) φ F ∧
      PreservesColimitsOfShape L F := by
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective A
  obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective B
  obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective φ
  obtain ⟨DA, DB, i, j, F, eA, eB, hA, hB, hP, hF⟩ := exists_isAssociatedFunctor_pushFunctor k φ
  obtain ⟨G, R, hG, -, ⟨adj⟩⟩ := exists_adjunction_pushFunctor φ hA hB
  have : Quasicategory DA.obj := DA.property
  have : Quasicategory DB.obj := DB.property
  have hFG : AreNaturallyEquivalent G.hom F :=
    areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hA DB.property
      (natEquiv_trans (areNaturallyEquivalent_iff_natEquiv.1 hG)
        (natEquiv_symm (areNaturallyEquivalent_iff_natEquiv.1 hP))))
  have hF' : PreservesColimitsOfShape L F := fun c x hc =>
    (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hFG hc.1).1 (adj.isColimitCocone_comp hc)
  exact ⟨_, hF, PreservesColimitsOfShape.iso_comp_iso eA eB hF'⟩

namespace Prestack

variable {k} {X Y : Prestack k}

/-- **Pullback of quasi-coherent sheaves preserves small colimits**, over any commutative ring. -/
theorem preservesSmallColimits_qcPullback_of_commRing (f : X ⟶ Y) :
    PreservesSmallColimits.{u}
      (fibreMap (qcPullback f) (qcPullback_proj f) (NFin.pt.{u + 1} 1)) :=
  preservesSmallColimits_qcPullback (isCoCartesianFamily_simplicialModuleFamilyProj k)
    (hasColimitsOfShape_fibre_familyAt_simplicialModuleFamilyProj k)
    (fun L _ _ _ φ =>
      exists_isAssociatedFunctor_preservesColimitsOfShape_simplicialModuleFamilyProj k L φ) f

/-- **Monoidal pullback preserves small colimits**, over any commutative ring. -/
theorem preservesSmallColimits_qcMonoidalPullback_of_commRing (f : X ⟶ Y) :
    PreservesSmallColimits.{u} (fibreMap (qcMonoidalPullback f) (qcMonoidalPullback_proj f)
      (NDelta.corolla.{u + 1} 1)) :=
  preservesSmallColimits_qcMonoidalPullback (isCoCartesianFamily_simplicialModuleFamilyProj k)
    (hasColimitsOfShape_fibre_familyAt_simplicialModuleFamilyProj k)
    (fun L _ _ _ φ =>
      exists_isAssociatedFunctor_preservesColimitsOfShape_simplicialModuleFamilyProj k L φ) f

end Prestack

end DerivedGeometry
