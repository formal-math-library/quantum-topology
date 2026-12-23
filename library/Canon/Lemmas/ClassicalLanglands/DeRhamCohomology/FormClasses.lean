import Canon.Lemmas.ClassicalLanglands.DeRhamCohomology.Hypercohomology

/-!
# Hypercohomology classes of horizontal sections

A map from `O_X` to a left `D_X`-module is a horizontal global section, a closed form of degree
zero. Its class in the hypercohomology of the de Rham complex is the class of this form.

## Main results

* `ClassicalLanglands.homToHypercohomology_apply`
* `ClassicalLanglands.hypercohomologyOne_eq`
-/

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry Opposite TopCat.SheafComplex

noncomputable section

namespace HomologicalComplex

open Limits

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  (e : c.Embedding c') {i : ι} {i' : ι'} (h : e.f i = i') {C : Type*} [Category C]

/-- The extension by zero of a map out of a complex in one degree, in this degree. -/
theorem extendSingleIso_inv_f_extendMap_f [DecidableEq ι] [DecidableEq ι'] [HasZeroMorphisms C]
    [HasZeroObject C] {A : C} {K : HomologicalComplex C c} (g : (single C c i).obj A ⟶ K) :
    ((extendSingleIso e A i i' h).inv ≫ extendMap g e).f i' ≫ (K.extendXIso e h).hom =
      (singleObjXSelf c' i' A).hom ≫ (singleObjXSelf c i A).inv ≫ g.f i := by
  simp [extendSingleIso_inv_f, extendMap_f _ _ h]

/-- The comparison of extension and an additive functor, in one degree. -/
theorem mapExtendIso_hom_f_extendMap_f [Preadditive C] [HasZeroObject C] {D : Type*} [Category D]
    [Preadditive D] [HasZeroObject D] (F : C ⥤ D) [F.Additive] (K : HomologicalComplex C c)
    {L : HomologicalComplex D c} (g : (F.mapHomologicalComplex c).obj K ⟶ L) :
    ((mapExtendIso F K e).hom ≫ extendMap g e).f i' ≫ (L.extendXIso e h).hom =
      F.map (K.extendXIso e h).hom ≫ g.f i := by
  change ((mapExtendXIso F K e i').hom ≫ (extendMap g e).f i') ≫ _ = _
  rw [mapExtendXIso_eq F K e h, extendMap_f _ _ h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc
    (extendXIso ((F.mapHomologicalComplex c).obj K) e h) _))

end HomologicalComplex

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The form of degree zero of a map out of `O_X`, in the complex of forms. -/
theorem homToFormsFunctor_f_zero :
    ((homToFormsFunctor X).app M).f 0 ≫ (formsFunctorIntEvalIso X 0).hom.app M =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫ (homToForms X).app M := by
  refine (HomologicalComplex.extendSingleIso_inv_f_extendMap_f ComplexShape.embeddingUpNat
    (i := 0) (i' := 0) rfl (homToFormsFunctorNat M)).trans (congrArg (_ ≫ ·) ?_)
  simp [homToFormsFunctorNat]
  rfl

/-- The global sections of the terms. -/
theorem deRhamSheafSectionsIso_f (j : ℕ) :
    ((deRhamSheafSectionsIso X).hom.app M).f j ≫ (formsFunctorIntEvalIso X j).hom.app M =
      (globalSections k X.left.toTopCat).map ((deRhamSheafEvalIso X j).hom.app M) ≫
        (formsSheafSectionsIso X j).hom.app M :=
  HomologicalComplex.mapExtendIso_hom_f_extendMap_f ComplexShape.embeddingUpNat (i := j) (i' := j)
    rfl (globalSections k X.left.toTopCat) ((deRhamSheafNat X).obj M)
      ((deRhamSheafNatSectionsIso X).hom.app M)

variable {M}

/-- **The class of a map out of `O_X`** is the class of its form of degree zero. -/
theorem homToHypercohomology_apply (f : structureModule X ⟶ M)
    (z : LinearMap.ker (diff ((deRhamSheaf X).obj M).obj (0 : ℕ) ((0 : ℕ) + 1) ⊤))
    (hz : (((deRhamSheafEvalIso X 0).hom.app M).hom.app (op ⊤)).hom z.1 = homForm f) :
    ((homToHypercohomology X).app M).hom f = sectionClass ((deRhamSheaf X).obj M) 0 z := by
  obtain ⟨c, hc, h⟩ := exists_sectionClass_zero_eq z
  let A := ((linearCoyoneda k (SheafOfModules.{u} (differentialOperatorSheaf X))).obj
    (op (structureModule X))).obj M
  let φ : (HomologicalComplex.single (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).obj A ⟶
    globalSectionsComplex k X.left.toTopCat ((deRhamSheaf X).obj M) :=
      (homToFormsFunctor X).app M ≫ (deRhamSheafSectionsIso X).inv.app M
  let c' := (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) (0 : ℤ) A).inv.hom f
  let s := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) A).inv.hom f
  have hs : ((deRhamSheafSectionsIso X).hom.app M).f 0 z.1 =
      ((homToFormsFunctor X).app M).f 0 s := by
    refine (ConcreteCategory.bijective_of_isIso ((formsFunctorIntEvalIso X 0).hom.app M)).1 ?_
    refine (ConcreteCategory.congr_hom (deRhamSheafSectionsIso_f M 0) z.1).trans ?_
    refine Eq.trans hz ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (homToFormsFunctor_f_zero M) s).symm
    exact congrArg ((homToForms X).app M).hom (ConcreteCategory.congr_hom
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) A).inv_hom_id f).symm
  have hc' : c = (HomologicalComplex.cyclesMap φ 0).hom c' := by
    refine (ModuleCat.mono_iff_injective ((globalSectionsComplex k X.left.toTopCat _).iCycles 0)).1
      inferInstance (hc.trans ?_)
    have e₃ := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ 0) c'
    have e₄ := ConcreteCategory.congr_hom (HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles
      (ComplexShape.up ℤ) (0 : ℤ) A) f
    have e₅ := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      ((deRhamSheafSectionsIso X).hom_inv_id_app M) 0) z.1
    exact e₅.symm.trans ((congrArg (((deRhamSheafSectionsIso X).inv.app M).f 0).hom hs).trans
      ((congrArg (φ.f 0).hom e₄.symm).trans e₃.symm))
  rw [h, hc']
  refine congrArg
    ((sectionsToHypercohomology k X.left.toTopCat 0).app ((deRhamSheaf X).obj M)).hom ?_
  have e₁ := ConcreteCategory.congr_hom (HomologicalComplex.singleObjCyclesSelfIso_inv_homologyπ
    (ComplexShape.up ℤ) (0 : ℤ) A) f
  have e₂ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ 0) c'
  exact (congrArg (HomologicalComplex.homologyMap φ 0).hom e₁.symm).trans e₂

/-- The class of the function `1` is the class of the constant form `1`. -/
theorem hypercohomologyOne_eq
    (z : LinearMap.ker (diff ((deRhamSheaf X).obj (structureModule X)).obj (0 : ℕ) ((0 : ℕ) + 1) ⊤))
    (hz : (((deRhamSheafEvalIso X 0).hom.app (structureModule X)).hom.app (op ⊤)).hom z.1 =
      homForm (𝟙 (structureModule X))) :
    hypercohomologyOne X = sectionClass ((deRhamSheaf X).obj (structureModule X)) 0 z :=
  homToHypercohomology_apply (𝟙 (structureModule X)) z hz

end ClassicalLanglands

end
