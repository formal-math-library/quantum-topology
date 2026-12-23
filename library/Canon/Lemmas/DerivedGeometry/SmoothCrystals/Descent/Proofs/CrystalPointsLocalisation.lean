import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.PointSections
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.Proofs.AffineCrystalFamilies
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.Proofs.SectionsLocalisation

/-!
# The crystals of complexes localise to sections over classical points

Let `X` be smooth, separated and of finite type over a field of characteristic zero. The crystals
of K-flat complexes of D-modules, as sections over all classical points, are a localisation at
quasi-isomorphisms: on affine opens they are the resolved comparisons of the sections.

## Main results

* `DerivedGeometry.ReductionPoint.isLocalizationAt_crystalPointSections`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry MarkedPair
open DerivedGeometry.SmoothCrystals (ClassicalPoint finiteTypePoints openSectionsComplex
  qcQuasiIso fromKFlat PointModels smooth_functions)

noncomputable section

namespace DerivedGeometry.ReductionPoint

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] SmoothCrystals.functionsModule sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]
  (X : P.FullSubcategory)

/-- The family of a crystal at the points of the functions on an open, restricted. -/
theorem whisker_crystalPointSections_sectionFamily {C : Type (u + 1)} [Category.{u} C]
    (G : C ⥤ ReductionPoint X.obj) :
    nerveMap G ▷ _ ≫ _ ◁ crystalPointSections X ≫ sectionFamily (moduleOneProj k)
        (fst (nerve (ReductionPoint X.obj)) Δ[0] ≫ nerveMap (forget X.obj) ≫ resolvedPoints k)
        (stdSimplex.obj₀Equiv.symm 0) ≫
      (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι =
      nerveProdMap C (isKFlatDModuleComplex X.obj).FullSubcategory ≫
        nerveMap (G.prod (𝟭 _)) ≫ crystalFamily X := by
  rw [crystalPointSections_sectionFamily X, ← reassoc_of% (nerveProdMap_natural G (𝟭 _))]
  rfl

/-- **The crystals of complexes localise to sections over the classical points.** -/
theorem isLocalizationAt_crystalPointSections (hX : smoothSeparatedFiniteType k X.obj) :
    IsLocalizationAt (nerveEdges ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
      (crystalPointSections X) := by
  refine SmoothCrystals.isLocalizationAt_sections_of_etaleCharts hX (crystalPointSections X)
    (isInvertibleEdge_crystalPointSections X)
    (fun hW K hK z N η hη => isCartesianEdge_crystalPointSections X hW K hK hη) fun {W} hW => ?_
  have := smooth_functions (k := k) hW
  let F := (finiteTypePoints k Γ(X.obj.left, W)).ι.prod (openSectionsComplex hW)
  have h' := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveProdMap _ _)
    (SmoothCrystals.areNaturallyEquivalentOver_crystalFamily_openSections (X := X) hW)
  have e : nerveMap (finiteTypePoints k Γ(X.obj.left, W)).ι ▷ _ ≫
      _ ◁ nerveMap (openSectionsComplex hW) ≫ PointModels.pointPairs =
        nerveProdMap _ _ ≫ nerveMap F :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  rw [whisker_crystalPointSections_sectionFamily X, reassoc_of% e]
  exact h'

end DerivedGeometry.ReductionPoint

end
