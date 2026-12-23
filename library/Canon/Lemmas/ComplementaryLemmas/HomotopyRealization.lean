/-
The 2-functor of homotopy categories.
-/
import Canon.CategoryTheory.Bicategory.TwoCategory.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.Triangulated

/-!
# The 2-functor of homotopy categories

The homotopy category of cochain complexes in an additive category is triangulated.  An additive
functor acts on complexes degree by degree, and so does a natural transformation.  Both are
compatible with the shifts, and so are the comparisons of the functor of a composite with the
composite of the functors.  This gives a 2-functor from additive categories to triangulated ones.

## Main definitions

* `ComplementaryLemmas.homotopyTriangulatedCat`: the homotopy category of an additive category.
* `ComplementaryLemmas.homotopyRealization`: the 2-functor.
-/

universe v u

open CategoryTheory Limits

namespace ComplementaryLemmas

section

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Preadditive C] [Preadditive D]
  [Preadditive E]

/-- A natural transformation between functors on a homotopy category commutes with shifts if it does
so on complexes. -/
theorem commShift_of_whiskerLeft_quotient {T : Type*} [Category* T] [HasShift T ℤ]
    {F G : HomotopyCategory C (.up ℤ) ⥤ T} [F.CommShift ℤ] [G.CommShift ℤ] (τ : F ⟶ G)
    (hτ : NatTrans.CommShift ((HomotopyCategory.quotient C (.up ℤ)).whiskerLeft τ) ℤ) :
    NatTrans.CommShift τ ℤ where
  shift_comm a := by
    ext K
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    have h := NatTrans.shift_app_comm ((HomotopyCategory.quotient C (.up ℤ)).whiskerLeft τ) a K
    simp only [Functor.commShiftIso_comp_hom_app, Functor.whiskerLeft_app, Category.assoc] at h
    rw [← cancel_epi (F.map (((HomotopyCategory.quotient C (.up ℤ)).commShiftIso a).hom.app K))]
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    exact h.trans (τ.naturality_assoc _ _).symm

section Map

variable {F G : C ⥤ D} [F.Additive] [G.Additive] (α : F ⟶ G)

theorem commShift_mapHomologicalComplex :
    NatTrans.CommShift (NatTrans.mapHomologicalComplex α (.up ℤ)) ℤ where
  shift_comm a := by
    ext K n
    simp only [NatTrans.comp_app, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_commShiftIso_hom_app_f]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

attribute [local instance] commShift_mapHomologicalComplex

/-- The natural transformation on homotopy categories induced by one of additive functors commutes
with shifts. -/
theorem commShift_mapHomotopyCategory :
    NatTrans.CommShift (NatTrans.mapHomotopyCategory α (.up ℤ)) ℤ := by
  refine commShift_of_whiskerLeft_quotient _ ?_
  have h : (HomotopyCategory.quotient C (.up ℤ)).whiskerLeft
      (NatTrans.mapHomotopyCategory α (.up ℤ)) = (F.mapHomotopyCategoryFactors (.up ℤ)).hom ≫
        Functor.whiskerRight (NatTrans.mapHomologicalComplex α (.up ℤ)) _ ≫
          (G.mapHomotopyCategoryFactors (.up ℤ)).inv := by
    ext K
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [h]
  infer_instance

end Map

section Id

/-- The identity functor induces the identity of the homotopy category. -/
def mapHomotopyCategoryId (C : Type*) [Category* C] [Preadditive C] :
    (𝟭 C).mapHomotopyCategory (.up ℤ) ≅ 𝟭 (HomotopyCategory C (.up ℤ)) :=
  NatIso.ofComponents (fun K ↦ (HomotopyCategory.quotient C (.up ℤ)).mapIso
    ((Functor.mapHomologicalComplexIdIso C (.up ℤ)).app K.as)) fun {K L} f ↦ by
      obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient C (.up ℤ)).map_surjective f
      refine ((HomotopyCategory.quotient C (.up ℤ)).map_comp _ _).symm.trans ?_
      refine Eq.trans ?_ ((HomotopyCategory.quotient C (.up ℤ)).map_comp _ _)
      exact congrArg _ ((Functor.mapHomologicalComplexIdIso C (.up ℤ)).hom.naturality f)

theorem commShift_mapHomologicalComplexIdIso :
    NatTrans.CommShift (Functor.mapHomologicalComplexIdIso C (.up ℤ)).hom ℤ where
  shift_comm a := by
    ext K n
    simp only [NatTrans.comp_app, HomologicalComplex.comp_f,
      Functor.mapHomologicalComplex_commShiftIso_hom_app_f, Functor.whiskerLeft_app,
      Functor.mapHomologicalComplexIdIso_hom_app_f, Functor.commShiftIso_id_hom_app]
    exact (Category.id_comp _).trans (Category.id_comp _).symm

attribute [local instance] commShift_mapHomologicalComplexIdIso

theorem commShift_mapHomotopyCategoryId :
    NatTrans.CommShift (mapHomotopyCategoryId C).hom ℤ := by
  refine commShift_of_whiskerLeft_quotient _ ?_
  have h : (HomotopyCategory.quotient C (.up ℤ)).whiskerLeft (mapHomotopyCategoryId C).hom =
      ((𝟭 C).mapHomotopyCategoryFactors (.up ℤ)).hom ≫
        Functor.whiskerRight (Functor.mapHomologicalComplexIdIso C (.up ℤ)).hom _ ≫
          (Functor.leftUnitor _).hom ≫ (Functor.rightUnitor _).inv := by
    ext K
    exact ((Category.id_comp _).trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
      (Category.comp_id _))).symm
  rw [h]
  infer_instance

end Id

section Comp

variable (F : C ⥤ D) (G : D ⥤ E) [F.Additive] [G.Additive]

theorem commShift_mapHomologicalComplexCompIso :
    NatTrans.CommShift
      (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom ℤ where
  shift_comm a := by
    ext K n
    simp only [NatTrans.comp_app, HomologicalComplex.comp_f, Functor.commShiftIso_comp_hom_app,
      Functor.mapHomologicalComplex_commShiftIso_hom_app_f]
    exact ((congrArg (· ≫ _) ((Category.comp_id _).trans (G.map_id _))).trans
      (Category.id_comp _)).trans (Category.comp_id _).symm

attribute [local instance] commShift_mapHomologicalComplexCompIso

/-- The comparison of the functors on homotopy categories induced by `F` and `G` with the one
induced by their composite commutes with shifts. -/
theorem commShift_mapHomotopyCategoryCompIso :
    NatTrans.CommShift
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom ℤ := by
  refine commShift_of_whiskerLeft_quotient _ ?_
  have h : (HomotopyCategory.quotient C (.up ℤ)).whiskerLeft
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom =
        (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (F.mapHomotopyCategoryFactors (.up ℤ)).hom _ ≫
            (Functor.associator _ _ _).hom ≫
              (F.mapHomologicalComplex _).whiskerLeft (G.mapHomotopyCategoryFactors (.up ℤ)).hom ≫
                (Functor.associator _ _ _).inv ≫
                  Functor.whiskerRight
                    (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).hom _ ≫
                      ((F ⋙ G).mapHomotopyCategoryFactors (.up ℤ)).inv := by
    ext K
    refine Eq.symm ?_
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp]
    exact (congrArg (· ≫ _) ((G.mapHomotopyCategory _).map_id _)).trans ((Category.id_comp _).trans
      ((Category.id_comp _).trans (Category.comp_id _)))
  rw [h]
  infer_instance

attribute [local instance] commShift_mapHomotopyCategoryCompIso

theorem commShift_mapHomotopyCategoryCompIso_inv :
    NatTrans.CommShift
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv ℤ :=
  inferInstance

end Comp

end

/-- The 1-morphisms between additive categories are additive functors. -/
instance additive_toFunctor {A B : AdditiveCat.{v, u}} (F : A ⟶ B) : F.hom.toFunctor.Additive :=
  F.mem

/-- The triangulated category of cochain complexes in an additive category up to homotopy. -/
noncomputable def homotopyTriangulatedCat (A : AdditiveCat.{v, u}) :
    TriangulatedCat.{v, max u v} :=
  haveI : HasZeroObject A.carrier := hasZeroObject_of_hasFiniteBiproducts _
  haveI := hasBinaryBiproducts_of_finite_biproducts A.carrier
  { carrier := .of (HomotopyCategory A.carrier (.up ℤ))
    preadditive := inferInstanceAs (Preadditive (HomotopyCategory A.carrier (.up ℤ)))
    hasZeroObject := inferInstanceAs (HasZeroObject (HomotopyCategory A.carrier (.up ℤ)))
    hasShift := inferInstanceAs (HasShift (HomotopyCategory A.carrier (.up ℤ)) ℤ)
    shiftFunctor_additive := fun n ↦ inferInstanceAs
      (shiftFunctor (HomotopyCategory A.carrier (.up ℤ)) n).Additive
    pretriangulated := inferInstanceAs (Pretriangulated (HomotopyCategory A.carrier (.up ℤ)))
    isTriangulated := inferInstanceAs (IsTriangulated (HomotopyCategory A.carrier (.up ℤ))) }

/-- The triangulated functor between homotopy categories induced by an additive functor. -/
noncomputable def homotopyTriangulatedFunctor {A B : AdditiveCat.{v, u}} (F : A ⟶ B) :
    homotopyTriangulatedCat A ⟶ homotopyTriangulatedCat B :=
  haveI : HasZeroObject A.carrier := hasZeroObject_of_hasFiniteBiproducts _
  haveI := hasBinaryBiproducts_of_finite_biproducts A.carrier
  haveI : HasZeroObject B.carrier := hasZeroObject_of_hasFiniteBiproducts _
  haveI := hasBinaryBiproducts_of_finite_biproducts B.carrier
  (TriangulatedCat.Hom.mk (F.hom.toFunctor.mapHomotopyCategory (.up ℤ)).toCatHom
    (commShift := inferInstanceAs ((F.hom.toFunctor.mapHomotopyCategory (.up ℤ)).CommShift ℤ))
    (isTriangulated := inferInstanceAs
      (F.hom.toFunctor.mapHomotopyCategory (.up ℤ)).IsTriangulated) :
    TriangulatedCat.Hom (homotopyTriangulatedCat A) (homotopyTriangulatedCat B))

/-- Two 2-morphisms between functors of homotopy categories are equal if they agree on every
complex. -/
theorem homotopyHom₂_ext {A B : AdditiveCat.{v, u}}
    {F G : homotopyTriangulatedCat A ⟶ homotopyTriangulatedCat B} {η θ : F ⟶ G}
    (h : ∀ K : CochainComplex A.carrier ℤ,
      (TriangulatedCat.Hom₂.hom η).toNatTrans.app ((HomotopyCategory.quotient _ _).obj K) =
        (TriangulatedCat.Hom₂.hom θ).toNatTrans.app ((HomotopyCategory.quotient _ _).obj K)) :
    η = θ := by
  refine TriangulatedCat.hom₂_ext (Cat.Hom₂.ext (NatTrans.ext (funext fun K ↦ ?_)))
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  exact h K

/-- **The 2-functor of homotopy categories**, from additive categories to triangulated ones. -/
noncomputable def homotopyRealization :
    Pseudofunctor AdditiveCat.{v, u} TriangulatedCat.{v, max u v} where
  obj := homotopyTriangulatedCat
  map := homotopyTriangulatedFunctor
  map₂ η := TriangulatedCat.Hom₂.mk (NatTrans.mapHomotopyCategory
    (Bicategory.LocallyInduced.Hom₂.hom η).toNatTrans (.up ℤ)).toCatHom₂
    (commShift := commShift_mapHomotopyCategory _)
  mapId A := TriangulatedCat.isoMk (Cat.Hom.isoMk (mapHomotopyCategoryId A.carrier))
    (hc := commShift_mapHomotopyCategoryId)
  mapComp F G := TriangulatedCat.isoMk (Cat.Hom.isoMk (Functor.mapHomotopyCategoryCompIso
    (Iso.refl (F.hom.toFunctor ⋙ G.hom.toFunctor)) (.up ℤ)).symm)
    (hc := commShift_mapHomotopyCategoryCompIso_inv _ _)
  map₂_id F := homotopyHom₂_ext fun K ↦
    congrArg (HomotopyCategory.quotient _ _).map (HomologicalComplex.hom_ext _ _ fun n ↦ rfl)
  map₂_comp η θ := homotopyHom₂_ext fun K ↦
    congrArg (HomotopyCategory.quotient _ _).map (HomologicalComplex.hom_ext _ _ fun n ↦ rfl)
  map₂_whisker_left F _ _ η := homotopyHom₂_ext fun K ↦
    congrArg (HomotopyCategory.quotient _ _).map (HomologicalComplex.hom_ext _ _ fun n ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  map₂_whisker_right η F := homotopyHom₂_ext fun K ↦
    congrArg (HomotopyCategory.quotient _ _).map (HomologicalComplex.hom_ext _ _ fun n ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  map₂_associator F G H := homotopyHom₂_ext fun K ↦
    congrArg (HomotopyCategory.quotient _ _).map (HomologicalComplex.hom_ext _ _ fun n ↦
      have h (X) : 𝟙 (H.hom.toFunctor.obj X) =
          𝟙 _ ≫ H.hom.toFunctor.map (𝟙 X) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ := by simp
      h (G.hom.toFunctor.obj (F.hom.toFunctor.obj (K.X n))))
  map₂_left_unitor F := homotopyHom₂_ext fun K ↦
    congrArg (HomotopyCategory.quotient _ _).map (HomologicalComplex.hom_ext _ _ fun n ↦
      ((Category.id_comp _).trans ((Category.comp_id _).trans (F.hom.toFunctor.map_id _))).symm)
  map₂_right_unitor F := homotopyHom₂_ext fun K ↦
    congrArg (HomotopyCategory.quotient _ _).map (HomologicalComplex.hom_ext _ _ fun n ↦
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

end ComplementaryLemmas
