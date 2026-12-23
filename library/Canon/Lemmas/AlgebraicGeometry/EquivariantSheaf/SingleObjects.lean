/-
External products of sheaves in one degree.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductExact
import Canon.Lemmas.Algebra.Homology.ColumnBicomplex

/-!
# External products of sheaves in one degree

The total external product of two sheaves in degree `0` is their external product in degree `0`.

## Main results

* `AlgebraicGeometry.GradedRingDiagram.externalTotalSingleIso`
-/

open CategoryTheory CategoryTheory.Linear Limits ComplexShape

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- The bicomplex of external products of a sheaf in degree `0` and a complex has one column. -/
def externalBicomplexSingleIso (M : X.Modules) (L : CochainComplex Y.Modules ℤ) :
    (((externalProduct X Y).mapBifunctorHomologicalComplex (up ℤ) (up ℤ)).obj
      ((HomologicalComplex.single X.Modules (up ℤ) 0).obj M)).obj L ≅
    (HomologicalComplex.single (CochainComplex (X.prod Y).Modules ℤ) (up ℤ) 0).obj
      ((((externalProduct X Y).obj M).mapHomologicalComplex (up ℤ)).obj L) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => if hp : p = 0 then
      (show _ ≅ (((externalProduct X Y).obj M).mapHomologicalComplex (up ℤ)).obj L from
        HomologicalComplex.Hom.isoOfComponents
          (fun q => ((externalProduct X Y).mapIso
            (HomologicalComplex.singleObjXIsoOfEq (up ℤ) 0 M p hp)).app (L.X q))
          (fun q q' _ => (((externalProduct X Y).mapIso
            (HomologicalComplex.singleObjXIsoOfEq (up ℤ) 0 M p hp)).hom.naturality (L.d q q')).symm))
        ≪≫ (HomologicalComplex.singleObjXIsoOfEq (up ℤ) 0 _ p hp).symm
    else
      IsZero.iso ((IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun q =>
          ((((externalProduct X Y).flip.obj (L.X q)).map_isZero
            (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 M p hp)).eq_of_src _ _)))
        (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 _ p hp))
    fun p p' h => by
      change p + 1 = p' at h
      by_cases hp : p = 0
      · exact (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 _ p' (by omega)).eq_of_tgt _ _
      · exact ((IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun q =>
          ((((externalProduct X Y).flip.obj (L.X q)).map_isZero
            (HomologicalComplex.isZero_single_obj_X (up ℤ) 0 M p hp)).eq_of_src _ _))).eq_of_src _ _

/-- **The total external product of sheaves in degree `0`** is their external product there. -/
def externalTotalSingleIso (M : X.Modules) (N : Y.Modules) :
    ((externalTotal X Y).obj ((HomologicalComplex.single X.Modules (up ℤ) 0).obj M)).obj
        ((HomologicalComplex.single Y.Modules (up ℤ) 0).obj N) ≅
      (HomologicalComplex.single (X.prod Y).Modules (up ℤ) 0).obj
        (((externalProduct X Y).obj M).obj N) :=
  (HomologicalComplex₂.totalFunctor _ (up ℤ) (up ℤ) (up ℤ)).mapIso
      (externalBicomplexSingleIso M ((HomologicalComplex.single Y.Modules (up ℤ) 0).obj N)) ≪≫
    HomologicalComplex₂.totalOfColumnIso _ ≪≫
    (HomologicalComplex.singleMapHomologicalComplex ((externalProduct X Y).obj M) (up ℤ) 0).app N

end AlgebraicGeometry.GradedRingDiagram

end
