import Canon.ClassicalLanglands.ConstantScalars
import Canon.Lemmas.ClassicalLanglands.DeRham.GlobalForms
import Mathlib.Algebra.Homology.Embedding.Extend
import Mathlib.Algebra.Homology.Functor

/-!
# The de Rham complex of a D-module as a complex of sheaves

The forms with values in a left `D_X`-module and their differentials form a complex of sheaves of
vector spaces over the base field, functorially in the module.

## Main definitions

* `ClassicalLanglands.deRhamSheaf`: the functor to complexes of sheaves in integer degrees.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

attribute [local instance] sectionsAlgebra

/-- The forms of degree `j` with values in a left `D_X`-module, as a sheaf of vector spaces. -/
def formsSheaf (j : ℕ) : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    TopCat.Sheaf (ModuleCat.{u} k) X.left.toTopCat :=
  forgetAction X ⋙ relativeForms (𝟙 X) j ⋙
    Scheme.Modules.toConstantScalars (R := CommRingCat.of k) (structureMap X)

instance (j : ℕ) : (formsSheaf X j).Additive := by
  have : (Scheme.Modules.toConstantScalars (R := CommRingCat.of k) (structureMap X)).Additive :=
    ⟨rfl⟩
  unfold formsSheaf
  infer_instance

variable {X} in
/-- A constant on an open is pulled back from the base. -/
theorem isPulledBack_restrict_constant (r : CommRingCat.of k) (U : X.left.Opens) :
    IsPulledBack (Over.homMk X.hom : X ⟶ Over.mk (𝟙 (Spec (CommRingCat.of k)))).left
      (X.left.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
        (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ X.hom.appTop) r)) :=
  isPulledBack_restrict _ le_top (isPulledBack_constant r)

/-- The differential on the forms over an open. -/
def formsSheafDiff (M : SheafOfModules.{u} (differentialOperatorSheaf X)) (j : ℕ)
    (U : (X.left.Opens)ᵒᵖ) :
    ((formsSheaf X j).obj M).obj.obj U →ₗ[CommRingCat.of k]
      ((formsSheaf X (j + 1)).obj M).obj.obj U where
  toFun η := dForm M j U.unop η
  map_add' η η' := map_add (dForm M j U.unop) η η'
  map_smul' r η := (tautologicalConnection M).formDiff_smul j
    (isPulledBack_restrict_constant r U.unop) η

/-- The de Rham differential as a map of sheaves, natural in the module. -/
def formsSheafD (j : ℕ) : formsSheaf X j ⟶ formsSheaf X (j + 1) where
  app M := ⟨{
    app U := ModuleCat.ofHom (R := CommRingCat.of k) (X := ((formsSheaf X j).obj M).obj.obj U)
      (Y := ((formsSheaf X (j + 1)).obj M).obj.obj U) (formsSheafDiff X M j U)
    naturality _ _ _ := rfl }⟩
  naturality M N f := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun (η : RelativeForm (𝟙 X) ((forgetAction X).obj M) j U.unop)
      => RelativeForm.ext fun D v =>
        ((tautologicalConnection M).formDiffAt_map (tautologicalConnection N) j D D
          (PullSections.map ((forgetAction X).map f) D.le_preimage).toAddMonoidHom id
          (fun _ _ => rfl) (fun x s => tautologicalConnection_map f D.le_preimage x s) (η.eval D)
          ((RelativeForm.mapValues ((forgetAction X).map f) η).eval D) (fun _ => rfl) v).symm)))

/-- The differential squares to zero. -/
theorem formsSheafD_comp (j : ℕ) : formsSheafD X j ≫ formsSheafD X (j + 1) = 0 :=
  NatTrans.ext (funext fun M => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun (η : RelativeForm (𝟙 X) ((forgetAction X).obj M) j U.unop)
      => (tautologicalConnection M).formDiff_formDiff j η))))

/-- The de Rham complex of sheaves in degrees `0, 1, …`. -/
def deRhamSheafNat : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X.left.toTopCat) ℕ :=
  (CochainComplex.of (formsSheaf X) (formsSheafD X) (formsSheafD_comp X)).asFunctor

instance : (deRhamSheafNat X).Additive where
  map_add := HomologicalComplex.hom_ext _ _ fun j => (formsSheaf X j).map_add

/-- The de Rham complex of a left `D_X`-module, with the forms of degree `j` with values in the
module in degree `j`, as a bounded below complex of sheaves of vector spaces over the base field. -/
def deRhamSheaf : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X.left.toTopCat) :=
  ObjectProperty.lift _ (deRhamSheafNat X ⋙ ComplexShape.embeddingUpNat.extendFunctor _) fun M =>
    ⟨0, inferInstanceAs (CochainComplex.IsStrictlyGE
      (((deRhamSheafNat X).obj M).extend ComplexShape.embeddingUpNat) 0)⟩

instance : (deRhamSheaf X).Additive where
  map_add := ObjectProperty.hom_ext _
    (deRhamSheafNat X ⋙ ComplexShape.embeddingUpNat.extendFunctor _).map_add

end ClassicalLanglands

end
