import Canon.Lemmas.ClassicalLanglands.DeRham.ClosedFunctions
import Mathlib.Algebra.Homology.Functor
import Mathlib.Algebra.Homology.Embedding.Extend

/-!
# The complex of global forms as a functor

The global forms with values in a left `D_X`-module form a complex, functorially in the module.
The maps out of `O_X` map to it in degree zero, and for an injective module they resolve it.

## Main results

* `ClassicalLanglands.formsFunctor`: the functor to complexes in degrees `0, 1, …`.
* `ClassicalLanglands.formsFunctorInt`: the same in all integer degrees.
* `ClassicalLanglands.homToFormsFunctor`: the augmentation.
* `ClassicalLanglands.quasiIso_homToFormsFunctor`: it is a quasi-isomorphism on injective modules.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

/-- Placing an object in one degree and extending by zero is natural in the object. -/
@[reassoc]
theorem HomologicalComplex.extendSingleIso_inv_naturality {ι ι' : Type*} [DecidableEq ι]
    [DecidableEq ι'] {c : ComplexShape ι} {c' : ComplexShape ι'} (e : c.Embedding c')
    {C : Type*} [Category C] [HasZeroMorphisms C] [HasZeroObject C] {A B : C} (f : A ⟶ B) (i : ι)
    (i' : ι') (h : e.f i = i') :
    (HomologicalComplex.single C c' i').map f ≫
        (HomologicalComplex.extendSingleIso e B i i' h).inv =
      (HomologicalComplex.extendSingleIso e A i i' h).inv ≫
        HomologicalComplex.extendMap ((HomologicalComplex.single C c i).map f) e := by
  refine HomologicalComplex.from_single_hom_ext ?_
  simp [HomologicalComplex.extendSingleIso, HomologicalComplex.single_map_f_self,
    HomologicalComplex.extendMap_f _ e h]

namespace ClassicalLanglands

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- The de Rham complex of global forms, as a functor of the module. -/
def formsFunctor : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    CochainComplex (ModuleCat.{u} (CommRingCat.of k)) ℕ :=
  (CochainComplex.of (globalForms X) (globalFormsD X) globalFormsD_comp).asFunctor

theorem formsFunctor_obj_d (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (j : ℕ) :
    ((formsFunctor X).obj M).d j (j + 1) = (globalFormsD X j).app M := by
  exact congr_app (CochainComplex.of_d (globalForms X) (globalFormsD X) j) M

instance : (formsFunctor X).Additive where
  map_add := HomologicalComplex.hom_ext _ _ fun j => (globalForms X j).map_add

/-- The de Rham complex of global forms in integer degrees. -/
def formsFunctorInt : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    CochainComplex (ModuleCat.{u} (CommRingCat.of k)) ℤ :=
  formsFunctor X ⋙ ComplexShape.embeddingUpNat.extendFunctor _

instance : (formsFunctorInt X).Additive := by
  unfold formsFunctorInt
  infer_instance

/-- There are no forms of negative degree. -/
theorem isZero_formsFunctorInt_X (M : SheafOfModules.{u} (differentialOperatorSheaf X)) {q : ℤ}
    (hq : q < 0) : IsZero (((formsFunctorInt X).obj M).X q) :=
  HomologicalComplex.isZero_extend_X _ ComplexShape.embeddingUpNat q fun j (hj : (j : ℤ) = q) => by
    omega

/-- The terms of the complex of forms. -/
def formsFunctorIntEvalIso (j : ℕ) :
    formsFunctorInt X ⋙ HomologicalComplex.eval _ _ (j : ℤ) ≅ globalForms X j :=
  NatIso.ofComponents
    (fun M => ((formsFunctor X).obj M).extendXIso ComplexShape.embeddingUpNat rfl)
    fun f => by
      refine (congrArg (· ≫ _) (HomologicalComplex.extendMap_f ((formsFunctor X).map f)
        ComplexShape.embeddingUpNat (i := j) rfl)).trans ?_
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))))

variable {X}

/-- The form of a map out of `O_X` in degree zero of the complex. -/
def homToFormsFunctorNat (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (CochainComplex.single₀ (ModuleCat.{u} (CommRingCat.of k))).obj
        (((linearCoyoneda k (SheafOfModules.{u} (differentialOperatorSheaf X))).obj
          (op (structureModule X))).obj M) ⟶ (formsFunctor X).obj M :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨(homToForms X).app M, by
    rw [formsFunctor_obj_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun f => dForm_homForm f)⟩

variable (X) in
/-- The maps out of `O_X` augment the complex of forms. -/
def homToFormsFunctor :
    ((linearCoyoneda k (SheafOfModules.{u} (differentialOperatorSheaf X))).obj
        (op (structureModule X))) ⋙
      HomologicalComplex.single (ModuleCat.{u} (CommRingCat.of k)) (ComplexShape.up ℤ) 0 ⟶
        formsFunctorInt X where
  app M := (HomologicalComplex.extendSingleIso ComplexShape.embeddingUpNat _ 0 0 rfl).inv ≫
    HomologicalComplex.extendMap (homToFormsFunctorNat M) _
  naturality M N g := by
    have e : (CochainComplex.single₀ (ModuleCat.{u} (CommRingCat.of k))).map
        (((linearCoyoneda k (SheafOfModules.{u} (differentialOperatorSheaf X))).obj
          (op (structureModule X))).map g)
          ≫ homToFormsFunctorNat N = homToFormsFunctorNat M ≫ (formsFunctor X).map g := by
      refine HomologicalComplex.from_single_hom_ext ?_
      simp [homToFormsFunctorNat]
      exact (homToForms X).naturality g
    refine (HomologicalComplex.extendSingleIso_inv_naturality_assoc _ _ _ _ _ _).trans
      ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    exact (HomologicalComplex.extendMap_comp _ _ _).symm.trans
      ((congrArg (HomologicalComplex.extendMap · _) e).trans
        (HomologicalComplex.extendMap_comp _ _ _))

variable [CharZero k] [Smooth X.hom]

/-- On an injective module the augmentation is a quasi-isomorphism. -/
theorem quasiIso_homToFormsFunctor (I : SheafOfModules.{u} (differentialOperatorSheaf X))
    [Injective I] : QuasiIso ((homToFormsFunctor X).app I) := by
  have : QuasiIso (homToFormsFunctorNat I) := by
    refine ⟨fun n => ?_⟩
    cases n with
    | zero =>
      rw [quasiIsoAt_iff' _ 0 0 1 (by simp) (by simp)]
      refine (ShortComplex.quasiIso_iff_of_zeros _ rfl rfl
        (((formsFunctor X).obj I).shape 0 0 (by simp))).2 ⟨?_, ?_⟩
      · rw [ShortComplex.moduleCat_exact_iff]
        intro (η : (globalForms X 0).obj I) hη
        have hη' : (globalFormsD X 0).app I η = 0 :=
          (ConcreteCategory.congr_hom (formsFunctor_obj_d X I 0) η).symm.trans hη
        obtain ⟨f, hf⟩ := exists_homForm_eq (ofGlobalForms η) hη'
        refine ⟨f, Eq.trans ?_ hf⟩
        simp [homToFormsFunctorNat]
        rfl
      · rw [ModuleCat.mono_iff_injective]
        intro f g h
        simp [homToFormsFunctorNat] at h
        exact injective_homForm h
    | succ n =>
      rw [quasiIsoAt_iff_exactAt _ _ (CochainComplex.exactAt_succ_single_obj _ n),
        HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 1 + 1) (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]
      intro (η : (globalForms X (n + 1)).obj I) hη
      have hη' : (globalFormsD X (n + 1)).app I η = 0 := by
        rw [← formsFunctor_obj_d]
        exact hη
      obtain ⟨ξ, hξ⟩ := exists_globalFormsD_eq I n η hη'
      rw [← formsFunctor_obj_d] at hξ
      exact ⟨ξ, hξ⟩
  have h := (HomologicalComplex.quasiIso_extendMap_iff (homToFormsFunctorNat I)
    ComplexShape.embeddingUpNat).2 this
  exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ inferInstance h

end ClassicalLanglands

end
