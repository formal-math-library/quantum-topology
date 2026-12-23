import Canon.Lemmas.ClassicalLanglands.DeRham.SheafExact
import Canon.Lemmas.ClassicalLanglands.Hypercohomology.SectionClass

/-!
# Closed forms and maps to the de Rham complex

A map from a sheaf to the closed forms of degree `j` with values in a left `D_X`-module is a map to
the de Rham complex from the complex with the sheaf in degree `j`. The forms on the whole scheme are
the global sections of the de Rham complex.

## Main definitions

* `ClassicalLanglands.closedFormMap`: the map of complexes.
* `ClassicalLanglands.formSection`: a form as a global section.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
  TopCat.SheafComplex ComplementaryLemmas.Hypercohomology

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

variable {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {G G' : TopCat.Sheaf (ModuleCat.{u} k) X.left.toTopCat} {j : ℕ}

/-- The terms of the de Rham complex of a module. -/
def deRhamSheafXIso (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (j : ℕ) :
    ((deRhamSheaf X).obj M).obj.X j ≅ (formsSheaf X j).obj M :=
  (deRhamSheafEvalIso X j).app M

theorem deRhamSheafXIso_inv_naturality (f : M ⟶ M') (j : ℕ) :
    (deRhamSheafXIso M j).inv ≫ ((deRhamSheaf X).map f).hom.f j =
      (formsSheaf X j).map f ≫ (deRhamSheafXIso M' j).inv :=
  ((deRhamSheafEvalIso X j).inv.naturality f).symm

/-- The differential of the de Rham complex is that of the forms. -/
theorem deRhamSheaf_d (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (j : ℕ) :
    ((deRhamSheaf X).obj M).obj.d j ((j + 1 : ℕ) : ℤ) =
      (deRhamSheafXIso M j).hom ≫ (formsSheafD X j).app M ≫ (deRhamSheafXIso M (j + 1)).inv := by
  refine (HomologicalComplex.extend_d_eq ((deRhamSheafNat X).obj M) ComplexShape.embeddingUpNat
    (i := j) (j := j + 1) rfl rfl).trans ?_
  exact congrArg (fun d => (deRhamSheafXIso M j).hom ≫ d ≫ (deRhamSheafXIso M (j + 1)).inv)
    (congr_app (CochainComplex.of_d (formsSheaf X) (formsSheafD X) j) M)

section Map

theorem closedForm_d {φ : G ⟶ (formsSheaf X j).obj M} (hφ : φ ≫ (formsSheafD X j).app M = 0)
    (i : ℤ) (hi : (ComplexShape.up ℤ).Rel j i) :
    (φ ≫ (deRhamSheafXIso M j).inv) ≫ ((deRhamSheaf X).obj M).obj.d j i = 0 := by
  obtain rfl : ((j + 1 : ℕ) : ℤ) = i := hi
  rw [deRhamSheaf_d, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hφ, zero_comp]

/-- The map to the de Rham complex given by a map to the closed forms of degree `j`. -/
def closedFormMap {φ : G ⟶ (formsSheaf X j).obj M} (hφ : φ ≫ (formsSheafD X j).app M = 0) :
    (sheafInDegree k X.left.toTopCat j).obj G ⟶ (deRhamSheaf X).obj M :=
  ObjectProperty.homMk (HomologicalComplex.mkHomFromSingle _ (closedForm_d hφ))

/-- In degree `j` it is the given map. -/
theorem closedFormMap_f {φ : G ⟶ (formsSheaf X j).obj M} (hφ : φ ≫ (formsSheafD X j).app M = 0) :
    (closedFormMap hφ).hom.f j = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (j : ℤ)
      G).hom ≫ φ ≫ (deRhamSheafXIso M j).inv :=
  HomologicalComplex.mkHomFromSingle_f _ (closedForm_d hφ)

/-- It is natural. -/
theorem closedFormMap_comp {φ : G ⟶ (formsSheaf X j).obj M}
    (hφ : φ ≫ (formsSheafD X j).app M = 0) {φ' : G' ⟶ (formsSheaf X j).obj M'}
    (hφ' : φ' ≫ (formsSheafD X j).app M' = 0) (f : M ⟶ M') (ψ : G ⟶ G')
    (h : ψ ≫ φ' = φ ≫ (formsSheaf X j).map f) :
    (sheafInDegree k X.left.toTopCat j).map ψ ≫ closedFormMap hφ' =
      closedFormMap hφ ≫ (deRhamSheaf X).map f := by
  refine ObjectProperty.hom_ext _ ?_
  change (HomologicalComplex.single _ (ComplexShape.up ℤ) (j : ℤ)).map ψ ≫
      HomologicalComplex.mkHomFromSingle _ (closedForm_d hφ') =
    HomologicalComplex.mkHomFromSingle _ (closedForm_d hφ) ≫ ((deRhamSheaf X).map f).hom
  refine HomologicalComplex.from_single_hom_ext ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.mkHomFromSingle_f,
    HomologicalComplex.mkHomFromSingle_f, HomologicalComplex.single_map_f_self]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, deRhamSheafXIso_inv_naturality]
  rw [reassoc_of% h]

end Map

section Sections

variable (η : RelativeForm (𝟙 X) ((forgetAction X).obj M) j ⊤)

/-- A form on the whole scheme as a global section of the de Rham complex. -/
def formSection : sec ((deRhamSheaf X).obj M).obj j ⊤ :=
  ((deRhamSheafXIso M j).inv.hom.app (op ⊤)).hom η

/-- The global section of a form is natural in the module. -/
theorem sectionsHom_formSection (f : M ⟶ M') :
    sectionsHom ((deRhamSheaf X).map f).hom j ⊤ (formSection η) =
      formSection (RelativeForm.mapValues ((forgetAction X).map f) η) :=
  ConcreteCategory.congr_hom (congrArg (fun φ : (formsSheaf X j).obj M ⟶
    ((deRhamSheaf X).obj M').obj.X j => φ.hom.app (op ⊤)) (deRhamSheafXIso_inv_naturality f j)) η

/-- The differential of the global section of a form. -/
theorem diff_formSection :
    diff ((deRhamSheaf X).obj M).obj j ((j + 1 : ℕ) : ℤ) ⊤ (formSection η) =
      formSection (dForm M j ⊤ η) := by
  have h : (deRhamSheafXIso M j).inv ≫ ((deRhamSheaf X).obj M).obj.d j ((j + 1 : ℕ) : ℤ) =
      (formsSheafD X j).app M ≫ (deRhamSheafXIso M (j + 1)).inv := by
    rw [deRhamSheaf_d, Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom (congrArg (fun φ : (formsSheaf X j).obj M ⟶
    ((deRhamSheaf X).obj M).obj.X ((j + 1 : ℕ) : ℤ) => φ.hom.app (op ⊤)) h) η

end Sections

end ClassicalLanglands

end
