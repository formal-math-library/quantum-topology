import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.AffinePointSections
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.EtaleCharts
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.Proofs.AffinePartLocalisation
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.Proofs.SectionsParts

/-!
# Complexes of D-modules localise to sections over classical points through étale coordinates

Let `X` be smooth, separated and of finite type over a field of characteristic zero and let `Ψ`
send K-flat complexes of quasi-coherent D-modules to sections of the modules over the classical
points. If `Ψ` inverts quasi-isomorphisms, has Cartesian values at complexes supported in affine
opens, and on the points in an affine open with étale coordinates has the family of the resolved
comparison of the sections over the open, then `Ψ` is a localisation at quasi-isomorphisms.

## Main results

* `DerivedGeometry.SmoothCrystals.isLocalizationAt_sections_of_etaleCharts`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry MarkedPair

noncomputable section

namespace DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] functionsModule sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- **Complexes of D-modules localise to sections over the classical points** when supported ones
have Cartesian values and the families on affine opens with étale coordinates are those of the
resolved comparison. -/
theorem isLocalizationAt_sections_of_etaleCharts [Smooth X.hom]
    (hX : smoothSeparatedFiniteType k X)
    (Ψ : nerve (isKFlatDModuleComplex X).FullSubcategory ⟶
      sectionsOver (moduleOneProj k) (nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k))
    (hΨ : ∀ e, nerveEdges ((qcQuasiIso X).inverseImage (fromKFlat X)) e →
      (sectionsOver (moduleOneProj k)
        (nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k)).IsInvertibleEdge (Ψ.app _ e))
    (hcart : ∀ {W : X.left.Opens}, IsAffineOpen W →
      ∀ K : (isKFlatDModuleComplex X).FullSubcategory,
      (∀ i, IsAffineOpen.IsSupported W (((forgetActionComplex X).obj K.obj).X i)) →
      ∀ (z : ReductionPoint X) (N : (ReductionPoint.landsIn W).FullSubcategory)
        (η : z ⟶ (ReductionPoint.landsIn W).ι.obj N),
        (ReductionPoint.landsIn W).ι.IsUniversalArrowTo η →
        SSet.IsCartesianEdge (moduleOneProj k)
          ((sectionsAt.value (moduleOneProj k)
            (fst (nerve (ReductionPoint X)) Δ[0] ≫
              nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k)
            (stdSimplex.obj₀Equiv.symm 0) (Ψ.app _ (ComposableArrows.mk₀ K))).app _
              (ComposableArrows.mk₁ η)))
    (hfamily : ∀ {W : X.left.Opens} (hW : IsAffineOpen W),
      haveI := smooth_functions (k := k) hW
      AreNaturallyEquivalentOver (moduleFamilyProj k)
      (nerveMap (ClassicalPoint.toReductionPoint (openPoint hW)) ▷ _ ≫ _ ◁ Ψ ≫
        sectionFamily (moduleOneProj k)
          (fst _ Δ[0] ≫ nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k)
          (stdSimplex.obj₀Equiv.symm 0) ≫
        (InfinityCat.fibre (moduleFamilyToNFin k) (NFin.pt.{u + 1} 1)).ι)
      (nerveMap (finiteTypePoints k Γ(X.left, W)).ι ▷ _ ≫ _ ◁ nerveMap (openSectionsComplex hW) ≫
        PointModels.pointPairs ≫ (PointModels.standard k Γ(X.left, W)).resolvedComparison)) :
    IsLocalizationAt (nerveEdges ((qcQuasiIso X).inverseImage (fromKFlat X))) Ψ := by
  have := isNoetherian_of_smoothSeparatedFiniteType hX
  obtain ⟨n, W, hcover, hW, hσ⟩ := exists_finite_formallyEtale_cover X
  refine isLocalizationAt_sections_of_affine_parts hX W hW hcover Ψ hΨ (fun m => ?_)
    fun m => hcart (hW m)
  obtain ⟨σ, _, _, _, _⟩ := hσ m
  exact exists_affinePart_localisation (σ := σ) (hW m) (openSectionsComplex (hW m)) Ψ
    (hfamily (hW m))

end DerivedGeometry.SmoothCrystals

end
