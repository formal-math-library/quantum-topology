import Canon.AlgebraicTopology.SingularHomology.UniversalCoefficient
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.PrincipalIdealDomain

universe u v

noncomputable section

namespace SingularHomology.UniversalCoefficient.Agreement

open CategoryTheory Limits AlgebraicTopology TopCat

abbrev uliftIntRestrict : ModuleCat.{0} (ULift.{0} ℤ) ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars (ULift.ringEquiv.{0, 0} (R := ℤ)).symm.toRingHom

theorem uliftIntRestrict_preservesHomology : uliftIntRestrict.PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

def sigmaConstRestrictIso (R : ModuleCat.{0} (ULift.{0} ℤ)) :
    sigmaConst.obj (uliftIntRestrict.obj R) ≅ sigmaConst.obj R ⋙ uliftIntRestrict :=
  NatIso.ofComponents
    (fun S => (PreservesCoproduct.iso uliftIntRestrict (fun _ : S => R)).symm)
    (by
      intro S S' g
      apply Sigma.hom_ext
      intro s
      simp only [Iso.symm_hom, PreservesCoproduct.inv_hom, Functor.comp_map]
      change Sigma.ι _ s ≫ Sigma.map' g (fun _ => 𝟙 _) ≫ sigmaComparison _ _ =
        Sigma.ι _ s ≫ sigmaComparison _ _ ≫ uliftIntRestrict.map (Sigma.map' g (fun _ => 𝟙 _))
      rw [Sigma.ι_comp_map'_assoc, ι_comp_sigmaComparison, ι_comp_sigmaComparison_assoc,
        ← Functor.map_comp, Sigma.ι_comp_map', Category.id_comp, Category.id_comp])

def singularChainComplexRestrictIso (X : TopCat.{0}) :
    (uliftIntRestrict.mapHomologicalComplex _).obj
        ((singularChainComplex (ULift.{0} ℤ)).obj X) ≅
      (singularChainComplex ℤ).obj X :=
  eqToIso (Functor.congr_obj (map_alternatingFaceMapComplex uliftIntRestrict)
      (((SimplicialObject.whiskering _ _).obj
          (sigmaConst.obj (ModuleCat.of (ULift.{0} ℤ) (ULift.{0} ℤ)))).obj
            (TopCat.toSSet.obj X))) ≪≫
    (alternatingFaceMapComplex _).mapIso
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (TopCat.toSSet.obj X)
        ((sigmaConstRestrictIso _).symm ≪≫
          sigmaConst.mapIso
            (ModuleCat.restrictScalarsIsoOfEquiv (ULift.ringEquiv.{0, 0} (R := ℤ)).symm)))

def singularHomologyRestrictIso (X : TopCat.{0}) (q : ℕ) :
    (singularHomology ℤ q).obj X ≅
      uliftIntRestrict.obj ((singularHomology (ULift.{0} ℤ) q).obj X) :=
  haveI := uliftIntRestrict_preservesHomology
  (HomologicalComplex.homologyFunctor _ _ q).mapIso (singularChainComplexRestrictIso X).symm ≪≫
    (((singularChainComplex (ULift.{0} ℤ)).obj X).sc q).mapHomologyIso uliftIntRestrict

end SingularHomology.UniversalCoefficient.Agreement
