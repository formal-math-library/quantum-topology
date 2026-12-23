import Canon.Lemmas.Algebra.Homology.MapExtend
import Canon.Lemmas.ClassicalLanglands.DeRham.DeRhamFunctor
import Canon.Lemmas.ClassicalLanglands.DeRham.SheafExact
import Canon.Lemmas.ClassicalLanglands.Hypercohomology.SectionClass

/-!
# The hypercohomology of the de Rham complex of an injective D-module

The global sections of the de Rham complex of sheaves are the complex of global forms. For an
injective D-module the sheaves are flasque and the global forms resolve the maps out of `O_X`, so
the hypercohomology consists of these maps, in degree zero.

## Main results

* `ClassicalLanglands.isIso_homToHypercohomology_app`
* `ClassicalLanglands.isZero_hypercohomology_deRhamSheaf_of_injective`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry DerivedGeometry

universe u

namespace ClassicalLanglands

section Constant

variable {R : CommRingCat.{u}} {Y : Scheme.{u}} (f : Y ⟶ Spec R)

/-- The global sections of the underlying sheaf of modules over the constants. -/
def constantSectionsEquiv (M : Y.Modules) :
    (((Scheme.Modules.toConstantScalars f).obj M).obj.obj (op ⊤) : ModuleCat.{u} R) ≃ₗ[R]
      (Scheme.Modules.sectionsFunctor f).obj M where
  toFun m := m
  invFun m := m
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r m := congrArg (fun φ : Γ(Y, ⊤) ⟶ Γ(Y, ⊤) =>
    (φ.hom (Scheme.Modules.globalScalars f r) : Γ(Y, ⊤)) • (show Γ(M, ⊤) from m))
      (Y.presheaf.map_id (op ⊤))

/-- The global sections of the underlying sheaf of modules over the constants, naturally. -/
def constantSectionsIso : Scheme.Modules.toConstantScalars f ⋙ globalSections R Y.toTopCat ≅
    Scheme.Modules.sectionsFunctor f :=
  NatIso.ofComponents (fun M => (constantSectionsEquiv f M).toModuleIso) fun _ => rfl

end Constant

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The global sections of the sheaves of forms are the global forms. -/
def formsSheafSectionsIso (j : ℕ) :
    formsSheaf X j ⋙ globalSections k X.left.toTopCat ≅ globalForms X j :=
  Functor.isoWhiskerLeft (forgetAction X ⋙ relativeForms (𝟙 X) j)
    (constantSectionsIso (R := CommRingCat.of k) (structureMap X))

theorem deRhamSheafNat_obj_d (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (j : ℕ) :
    ((deRhamSheafNat X).obj M).d j (j + 1) = (formsSheafD X j).app M := by
  exact congr_app (CochainComplex.of_d (formsSheaf X) (formsSheafD X) j) M

/-- The global sections of the de Rham complex, in degrees `0, 1, …`. -/
def deRhamSheafNatSectionsIso : deRhamSheafNat X ⋙
    (globalSections k X.left.toTopCat).mapHomologicalComplex (ComplexShape.up ℕ) ≅
      formsFunctor X :=
  NatIso.ofComponents (fun M => HomologicalComplex.Hom.isoOfComponents
    (fun j => (formsSheafSectionsIso X j).app M) fun i j hij => by
      obtain rfl : i + 1 = j := hij
      refine (congrArg (_ ≫ ·) (formsFunctor_obj_d X M i)).trans (Eq.trans ?_
        (congrArg (fun φ => (globalSections k X.left.toTopCat).map φ ≫ _)
          (deRhamSheafNat_obj_d X M i)).symm)
      rfl) fun {M N} g => HomologicalComplex.hom_ext _ _ fun j =>
        (formsSheafSectionsIso X j).hom.naturality g

/-- The global sections of the de Rham complex, in all integer degrees. -/
def deRhamSheafSectionsIso : deRhamSheaf X ⋙ CochainComplex.Plus.ι _ ⋙
    (globalSections k X.left.toTopCat).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      formsFunctorInt X :=
  NatIso.ofComponents (G := (deRhamSheafNat X ⋙ (globalSections k
      X.left.toTopCat).mapHomologicalComplex _) ⋙ ComplexShape.embeddingUpNat.extendFunctor _)
    (fun M => HomologicalComplex.mapExtendIso
      (globalSections k X.left.toTopCat) ((deRhamSheafNat X).obj M) ComplexShape.embeddingUpNat)
    (fun g => HomologicalComplex.mapExtendIso_hom_naturality
      (globalSections k X.left.toTopCat) ComplexShape.embeddingUpNat ((deRhamSheafNat X).map g)) ≪≫
    Functor.isoWhiskerRight (deRhamSheafNatSectionsIso X)
      (ComplexShape.embeddingUpNat.extendFunctor _)

/-- The maps out of `O_X` map to the hypercohomology of the de Rham complex in degree zero. -/
def homToHypercohomology :
    (linearCoyoneda k (SheafOfModules.{u} (differentialOperatorSheaf X))).obj
      (op (structureModule X)) ⟶ deRhamSheaf X ⋙ hypercohomology k X.left.toTopCat 0 :=
  Functor.whiskerLeft ((linearCoyoneda k (SheafOfModules.{u} (differentialOperatorSheaf X))).obj
      (op (structureModule X)))
      (HomologicalComplex.homologyFunctorSingleIso (ModuleCat.{u} k) (ComplexShape.up ℤ) 0).inv ≫
    Functor.whiskerRight (homToFormsFunctor X ≫ (deRhamSheafSectionsIso X).inv)
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} k) (ComplexShape.up ℤ) 0) ≫
    Functor.whiskerLeft (deRhamSheaf X) (sectionsToHypercohomology k X.left.toTopCat 0)

variable {X} [CharZero k] [Smooth X.hom]

/-- On injective modules the map to the hypercohomology in degree zero is an isomorphism. -/
theorem isIso_homToHypercohomology_app (I : SheafOfModules.{u} (differentialOperatorSheaf X))
    [Injective I] : IsIso ((homToHypercohomology X).app I) := by
  have := quasiIso_homToFormsFunctor I
  have h₁ : QuasiIso ((homToFormsFunctor X ≫ (deRhamSheafSectionsIso X).inv).app I) :=
    quasiIso_comp ((homToFormsFunctor X).app I) ((deRhamSheafSectionsIso X).inv.app I)
  have h₂ := isIso_sectionsToHypercohomology isAcyclicClass_isFlasque ((deRhamSheaf X).obj I)
    (isFlasque_deRhamSheaf (isFlasque_forgetAction_of_injective I)) 0
  have h₃ : IsIso (HomologicalComplex.homologyMap
    ((homToFormsFunctor X ≫ (deRhamSheafSectionsIso X).inv).app I) 0) := inferInstance
  have h₄ := IsIso.comp_isIso' h₃ h₂
  exact IsIso.comp_isIso' inferInstance h₄

/-- The de Rham complex of an injective module has no higher hypercohomology. -/
theorem isZero_hypercohomology_deRhamSheaf_of_injective (n : ℕ)
    (I : SheafOfModules.{u} (differentialOperatorSheaf X)) [Injective I] :
    IsZero ((hypercohomology k X.left.toTopCat (n + 1 : ℕ)).obj ((deRhamSheaf X).obj I)) := by
  have := quasiIso_homToFormsFunctor I
  have h₁ : QuasiIso ((homToFormsFunctor X ≫ (deRhamSheafSectionsIso X).inv).app I) :=
    quasiIso_comp ((homToFormsFunctor X).app I) ((deRhamSheafSectionsIso X).inv.app I)
  have h₂ := isIso_sectionsToHypercohomology isAcyclicClass_isFlasque ((deRhamSheaf X).obj I)
    (isFlasque_deRhamSheaf (isFlasque_forgetAction_of_injective I)) (n + 1 : ℕ)
  have h₃ : IsIso (HomologicalComplex.homologyMap
    ((homToFormsFunctor X ≫ (deRhamSheafSectionsIso X).inv).app I) (n + 1 : ℕ)) := inferInstance
  have h₄ := IsIso.comp_isIso' h₃ h₂
  refine IsZero.of_iso ?_ (asIso (HomologicalComplex.homologyMap
    ((homToFormsFunctor X ≫ (deRhamSheafSectionsIso X).inv).app I) (n + 1 : ℕ) ≫
      (sectionsToHypercohomology k X.left.toTopCat (n + 1 : ℕ)).app ((deRhamSheaf X).obj I))).symm
  exact HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 _ _ (by omega)

end ClassicalLanglands

end
