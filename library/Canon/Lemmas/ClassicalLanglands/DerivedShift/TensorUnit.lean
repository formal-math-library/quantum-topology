/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.KFlatDegree
import Canon.Lemmas.ClassicalLanglands.KFlatFamily.ShiftComplex
import Canon.Lemmas.ClassicalLanglands.Mukai.DerivedAdjunctionModel
import Canon.Lemmas.ClassicalLanglands.Mukai.KFlatTensorFunctor

/-!
# Tensoring K-flat complexes with the structure sheaf in a degree

The tensor product of a K-flat complex of quasi-coherent sheaves with the structure sheaf in degree
`-n` is the translate of the complex by `n`, naturally in the complex.

## Main definitions

* `CochainComplex.map₂SingleShiftIso`: the same for every bifunctor that is the identity at an
  object.
* `AlgebraicGeometry.Scheme.Modules.tensorUnitDegree`: tensoring with the structure sheaf in a
  degree.
* `AlgebraicGeometry.Scheme.Modules.ofKFlatShiftIso`: it is the translate.
-/

universe u

open CategoryTheory Limits HomologicalComplex ComplexShape

noncomputable section

namespace CochainComplex

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject D] (F : C ⥤ D ⥤ C) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K : CochainComplex C ℤ) (L : CochainComplex D ℤ), CochainComplex.HasMapBifunctor K L F]

/-- If a bifunctor is the identity at an object, then its value at this object in degree `-n` is
the shift by `n`, naturally in the complex. -/
def map₂SingleShiftIso {P : D} (e : F.flip.obj P ≅ 𝟭 C) (n : ℤ) :
    F.map₂CochainComplex.flip.obj ((single D (up ℤ) (-n)).obj P) ≅
      CategoryTheory.shiftFunctor (CochainComplex C ℤ) n := by
  let M := F.map₂CochainComplex
  let P₀ := (single D (up ℤ) 0).obj P
  let a : (single D (up ℤ) (-n)).obj P ≅ P₀⟦n⟧ :=
    (((CochainComplex.singleFunctors D).shiftIso n (-n) 0 (by lia)).app P).symm
  let b : M.flip.obj (P₀⟦n⟧) ≅ M.flip.obj P₀ ⋙ CategoryTheory.shiftFunctor _ n :=
    NatIso.ofComponents (fun K => ((M.obj K).commShiftIso n).app P₀) fun {K L} f =>
      (NatTrans.shift_app_comm (M.map f) n P₀).symm
  let c : (F.flip.obj P).mapHomologicalComplex (up ℤ) ≅ M.flip.obj P₀ :=
    NatIso.ofComponents (fun K => @asIso _ _ _ _ (mapBifunctorSingleRight F P K)
      (isIso_mapBifunctorSingleRight F P K))
      fun f => mapBifunctorSingleRight_naturality F P f
  exact M.flip.mapIso a ≪≫ b ≪≫ Functor.isoWhiskerRight (c.symm ≪≫
    NatIso.mapHomologicalComplex e (up ℤ) ≪≫ Functor.mapHomologicalComplexIdIso _ _)
      (CategoryTheory.shiftFunctor _ n) ≪≫ Functor.leftUnitor _

/-- The value of the bifunctor at a complex and this object in degree `-n`. -/
def mapBifunctorSingleShiftIso {P : D} (e : F.flip.obj P ≅ 𝟭 C) (n : ℤ) (K : CochainComplex C ℤ) :
    HomologicalComplex.mapBifunctor K ((single D (up ℤ) (-n)).obj P) F (up ℤ) ≅ K⟦n⟧ :=
  (map₂SingleShiftIso F e n).app K

/-- It is natural. -/
theorem mapBifunctorSingleShiftIso_naturality {P : D} (e : F.flip.obj P ≅ 𝟭 C) (n : ℤ)
    {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    mapBifunctorMap f (𝟙 ((single D (up ℤ) (-n)).obj P)) F (up ℤ) ≫
        (mapBifunctorSingleShiftIso F e n L).hom =
      (mapBifunctorSingleShiftIso F e n K).hom ≫ f⟦n⟧' :=
  (map₂SingleShiftIso F e n).hom.naturality f

end CochainComplex

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u}) (n : ℤ)

/-- The tensor product of complexes of modules exists. -/
theorem hasMapBifunctor_up (K L : CochainComplex X.Modules ℤ) :
    CochainComplex.HasMapBifunctor K L (tensorFunctor X) :=
  inferInstance

/-- The modules have a zero object. -/
theorem hasZeroObject_modules : HasZeroObject X.Modules :=
  inferInstance

attribute [local instance 2000] hasMapBifunctor_up hasZeroObject_modules

/-- The tensor product of a complex with the structure sheaf in degree `-n` is the translate. -/
def tensorSingleUnitIso (K : CochainComplex X.Modules ℤ) :
    tensorComplex K ((single X.Modules (up ℤ) (-n)).obj (structureModule X)) ≅ K⟦n⟧ :=
  CochainComplex.mapBifunctorSingleShiftIso (tensorFunctor X) (tensorStructureIso X) n K

/-- It is natural in the complex. -/
theorem tensorSingleUnitIso_naturality {K L : CochainComplex X.Modules ℤ} (f : K ⟶ L) :
    tensorComplexMap f (𝟙 ((single X.Modules (up ℤ) (-n)).obj (structureModule X))) ≫
      (tensorSingleUnitIso X n L).hom = (tensorSingleUnitIso X n K).hom ≫ f⟦n⟧' :=
  CochainComplex.mapBifunctorSingleShiftIso_naturality _ (tensorStructureIso X) n f

/-- The structure sheaf in degree `-n`, as a K-flat complex. -/
abbrev unitDegree : (isKFlatQuasicoherent X).FullSubcategory :=
  ⟨_, isKFlatQuasicoherent_single_unit_degree X (-n)⟩

/-- Tensoring a K-flat complex with the structure sheaf in degree `-n`. -/
abbrev tensorUnitDegree :
    (isKFlatQuasicoherent X).FullSubcategory ⥤ (isKFlatQuasicoherent X).FullSubcategory :=
  (𝟭 _).prod' ((Functor.const _).obj (unitDegree X n)) ⋙ kFlatTensor X

/-- Tensoring a K-flat complex with the structure sheaf in degree `-n` is the shift by `n`. -/
def tensorUnitDegreeIso :
    tensorUnitDegree X n ⋙ (isKFlatQuasicoherent X).ι ≅
      (isKFlatQuasicoherent X).ι ⋙ shiftFunctor (CochainComplex X.Modules ℤ) n :=
  NatIso.ofComponents (fun K => tensorSingleUnitIso X n K.obj) fun f =>
    tensorSingleUnitIso_naturality X n f.hom

variable [X.IsSeparated]

/-- The same for the underlying complexes of quasi-coherent modules. -/
def ofKFlatShiftIso : tensorUnitDegree X n ⋙ ofKFlat X ≅ ofKFlat X ⋙
    shiftFunctor (CochainComplex (qcProp X).FullSubcategory ℤ) n :=
  let ι := (qcProp X).ι.mapHomologicalComplex (up ℤ)
  ((Functor.FullyFaithful.ofFullyFaithful ι).whiskeringRight _).preimageIso
    (tensorUnitDegreeIso X n ≪≫ Functor.isoWhiskerLeft (ofKFlat X) (ι.commShiftIso n).symm)

end AlgebraicGeometry.Scheme.Modules
