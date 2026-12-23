/-
Bicomplexes with one column.
-/
import Canon.Lemmas.Algebra.Homology.Totalisation

/-!
# Bicomplexes with one column

The total complex of a bicomplex with one column is that column, so the totalisation of a
complex-valued functor at an object in degree `0` is the value there.

## Main results

* `HomologicalComplex₂.totalOfColumnIso`
* `HomologicalComplex₂.totalisationObjSingleIso`
-/

open CategoryTheory Limits

noncomputable section

universe v u v' u'

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

/-- The bicomplex with one column, flipped, is the bicomplex with one row. -/
def flipOfColumnIso (K : CochainComplex C ℤ) :
    flip ((HomologicalComplex.single (CochainComplex C ℤ) (ComplexShape.up ℤ) 0).obj K) ≅
      (ofRow C).obj K :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (HomologicalComplex.singleMapHomologicalComplex
      (HomologicalComplex.eval C (ComplexShape.up ℤ) q) (ComplexShape.up ℤ) 0).app K)
    fun q q' _ => by
      ext p : 1
      by_cases hp : p = 0
      · subst hp
        erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
          HomologicalComplex.single_map_f_self,
          HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
          HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
        simp only [HomologicalComplex.eval_map]
        erw [Category.assoc, Iso.inv_hom_id_assoc]
        exact (reassoc_of% (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 K).hom.comm
          q q') _
      · exact ((HomologicalComplex.eval C (ComplexShape.up ℤ) q).map_isZero
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 K p hp)).eq_of_src _ _

/-- The total complex of a bicomplex with one column is that column. -/
def totalOfColumnIso (K : CochainComplex C ℤ)
    [∀ L : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ),
      L.HasTotal (ComplexShape.up ℤ)] :
    HomologicalComplex₂.total
      ((HomologicalComplex.single (CochainComplex C ℤ) (ComplexShape.up ℤ) 0).obj K)
      (ComplexShape.up ℤ) ≅ K :=
  (totalFlipIso _ (ComplexShape.up ℤ)).symm ≪≫
    total.mapIso (flipOfColumnIso K) (ComplexShape.up ℤ) ≪≫ totalOfRowIso K

variable {A : Type u'} [Category.{v'} A] [Preadditive A] [HasZeroObject A]
  [∀ K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ),
    K.HasTotal (ComplexShape.up ℤ)]

/-- The totalisation at an object in degree `0` is the value there. -/
def totalisationObjSingleIso (Φ : A ⥤ CochainComplex C ℤ) [Φ.PreservesZeroMorphisms] (M : A) :
    (totalisation Φ).obj ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj M) ≅ Φ.obj M :=
  total.mapIso ((HomologicalComplex.singleMapHomologicalComplex Φ (ComplexShape.up ℤ) 0).app M)
    (ComplexShape.up ℤ) ≪≫ totalOfColumnIso (Φ.obj M)

end HomologicalComplex₂
