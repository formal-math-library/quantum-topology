import Canon.CategoryTheory.Bicategory.Monoidal.DualPair
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.CategoryTheory.Monoidal.Basic
import Canon.CategoryTheory.Monoidal.TensorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic


universe w v v' u u'

namespace CategoryTheory

open MonoidalCategory Limits Opposite

structure WeakRigidity (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  dual : C ⥤ (Cᵒᵖ)ᴹᵒᵖ
  [monoidal : dual.Monoidal]
  dualDual : (dual ⋙ unmopFunctor Cᵒᵖ) ⋙ (dual ⋙ unmopFunctor Cᵒᵖ).leftOp ≅ 𝟭 C
  adjLeft (T : C) : tensorLeft (dual.obj T).unmop.unop ⊣ tensorLeft T
  adjRight (U : C) : tensorRight (dual.obj U).unmop.unop ⊣ tensorRight U
  adjLeft_natural {T T' : C} (t : T ⟶ T') (S U : C) (g : (dual.obj T).unmop.unop ⊗ S ⟶ U) :
    (adjLeft T').homEquiv S U ((dual.map t).unmop.unop ▷ S ≫ g) =
      (adjLeft T).homEquiv S U g ≫ t ▷ U
  adjRight_natural {U U' : C} (u : U ⟶ U') (S T : C) (g : S ⊗ (dual.obj U).unmop.unop ⟶ T) :
    (adjRight U').homEquiv S T (S ◁ (dual.map u).unmop.unop ≫ g) =
      (adjRight U).homEquiv S T g ≫ T ◁ u

attribute [instance] WeakRigidity.monoidal

def Bicategory.MonoidalBicategory.AdmitsDualsForObjects {B : Type u} [Bicategory.{w, v} B]
    (M : Bicategory.MonoidalBicategory B)
    (_Sm : Bicategory.SymmetricMonoidalBicategory M.toTensorAssociator M.pentagonator
      M.associahedron M.tensorUnit M.twoUnitors) : Prop :=
  ∀ x : B, ∃ P : M.DualPair, P.left = x

def Functor.IsSubobjectDominant {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    (F : A ⥤ B) : Prop :=
  ∀ Y : B, ∃ (X : A) (f : Y ⟶ F.obj X), Mono f

structure MonoidalCategory.GroupGrading (G : Type w) [Group G] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C] where
  component : G → ObjectProperty C
  isClosedUnderIsomorphisms (g : G) : (component g).IsClosedUnderIsomorphisms
  containsZero (g : G) : (component g).ContainsZero
  hom_eq_zero {g h : G} (hgh : g ≠ h) {X Y : C} (hX : component g X) (hY : component h Y)
    (f : X ⟶ Y) : f = 0
  exists_iso_biproduct (X : C) :
    ∃ (s : Finset G) (Y : s → C), (∀ i : s, component i (Y i)) ∧ Nonempty (X ≅ ⨁ Y)
  tensor_mem {g h : G} {X Y : C} : component g X → component h Y → component (g * h) (X ⊗ Y)

noncomputable def Limits.semiadditiveSum {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasFiniteBiproducts C] {S : Type w} [Finite S] {X Y : C} (φ : S → (X ⟶ Y)) : X ⟶ Y :=
  biproduct.lift (fun _ : S => 𝟙 X) ≫ biproduct.map φ ≫ biproduct.desc (fun _ : S => 𝟙 Y)

end CategoryTheory

abbrev GroupGradedAlgebra {π : Type w} [Group π] [DecidableEq π] {K : Type u} {L : Type u'}
    [CommSemiring K] [Semiring L] [Algebra K L] (𝒜 : π → Submodule K L) : Type _ :=
  GradedAlgebra fun a : Additive π => 𝒜 a.toMul
