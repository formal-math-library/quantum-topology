import Canon.AlgebraicTopology.SimplicialSpace.Segal
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.CategoryTheory.Limits.Presheaf


universe v₁ u₁ u

open CategoryTheory Limits Opposite Simplicial SimplexCategory

namespace CategoryTheory.CosimplicialObject

variable {D : Type u₁} [Category.{v₁} D] (c : SimplexCategory ⥤ D)

noncomputable def nerve : D ⥤ SSet.{v₁} :=
  Presheaf.restrictedULiftYoneda.{0} c

noncomputable def realization [HasColimits D] : SSet.{v₁} ⥤ D :=
  haveI : HasColimitsOfSize.{0, v₁} D := hasColimitsOfSizeShrink.{0, v₁} D
  haveI : SSet.stdSimplex.{v₁}.HasLeftKanExtension c :=
    @Functor.instHasLeftKanExtension _ _ _ _ _ _ _ _ fun Y =>
      @instHasColimitOfHasColimitsOfShape _ _ _ (@instCategoryCostructuredArrow_1 _ _ _ _ _ Y)
        (@instHasColimitsOfShapeOfHasColimitsOfSize _ _ _
          (@instCategoryCostructuredArrow_1 _ _ _ _ _ Y) this) _
  SSet.stdSimplex.{v₁}.leftKanExtension c

noncomputable def realizationNerveAdjunction [HasColimits D] :
    realization c ⊣ nerve c :=
  haveI : HasColimitsOfSize.{0, v₁} D := hasColimitsOfSizeShrink.{0, v₁} D
  haveI : SSet.stdSimplex.{v₁}.HasLeftKanExtension c :=
    @Functor.instHasLeftKanExtension _ _ _ _ _ _ _ _ fun Y =>
      @instHasColimitOfHasColimitsOfShape _ _ _ (@instCategoryCostructuredArrow_1 _ _ _ _ _ Y)
        (@instHasColimitsOfShapeOfHasColimitsOfSize _ _ _
          (@instCategoryCostructuredArrow_1 _ _ _ _ _ Y) this) _
  @Presheaf.uliftYonedaAdjunction _ _ _ _ _ _ (SSet.stdSimplex.{v₁}.leftKanExtension c)
    (SSet.stdSimplex.{v₁}.leftKanExtensionUnit c)
    (Functor.instIsLeftKanExtensionLeftKanExtensionLeftKanExtensionUnit _ _)

end CategoryTheory.CosimplicialObject

namespace CategoryTheory.SimplicialObject

variable (X : SimplicialObject DeltaGenerated.{u})

def IsSegalCategory : Prop :=
  DiscreteTopology (X _⦋0⦌) ∧ ∀ n, DeltaGenerated.weakHomotopyEquivalences (X.segalMap n)

abbrev homFiber (a b : X _⦋0⦌) : Type u :=
  {f : X _⦋1⦌ // (X.δ 1).hom.hom f = a ∧ (X.δ 0).hom.hom f = b}

abbrev homFiber₃ (a b c : X _⦋0⦌) : Type u :=
  {s : X _⦋2⦌ // (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op).hom.hom s = a ∧
    (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op).hom.hom s = b ∧
    (X.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op).hom.hom s = c}

variable {X} in
def homFiber₃.fst {a b c : X _⦋0⦌} : C(X.homFiber₃ a b c, X.homFiber a b) where
  toFun s := ⟨(X.δ 2).hom.hom s.1,
    (congrArg (fun g => g.hom.hom s.1) ((X.map_comp _ _).symm.trans (congrArg (fun g => X.map g.op)
      (by ext i; fin_cases i; rfl : SimplexCategory.δ 1 ≫ SimplexCategory.δ 2 =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)))).trans s.2.1,
    (congrArg (fun g => g.hom.hom s.1) ((X.map_comp _ _).symm.trans (congrArg (fun g => X.map g.op)
      (by ext i; fin_cases i; rfl : SimplexCategory.δ 0 ≫ SimplexCategory.δ 2 =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)))).trans s.2.2.1⟩
  continuous_toFun := ((X.δ 2).hom.hom.continuous.comp continuous_subtype_val).subtype_mk _

variable {X} in
def homFiber₃.snd {a b c : X _⦋0⦌} : C(X.homFiber₃ a b c, X.homFiber b c) where
  toFun s := ⟨(X.δ 0).hom.hom s.1,
    (congrArg (fun g => g.hom.hom s.1) ((X.map_comp _ _).symm.trans (congrArg (fun g => X.map g.op)
      (by ext i; fin_cases i; rfl : SimplexCategory.δ 1 ≫ SimplexCategory.δ 0 =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ 1)))).trans s.2.2.1,
    (congrArg (fun g => g.hom.hom s.1) ((X.map_comp _ _).symm.trans (congrArg (fun g => X.map g.op)
      (by ext i; fin_cases i; rfl : SimplexCategory.δ 0 ≫ SimplexCategory.δ 0 =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)))).trans s.2.2.2⟩
  continuous_toFun := ((X.δ 0).hom.hom.continuous.comp continuous_subtype_val).subtype_mk _

variable {X} in
def homFiber₃.comp {a b c : X _⦋0⦌} : C(X.homFiber₃ a b c, X.homFiber a c) where
  toFun s := ⟨(X.δ 1).hom.hom s.1,
    (congrArg (fun g => g.hom.hom s.1) ((X.map_comp _ _).symm.trans (congrArg (fun g => X.map g.op)
      (by ext i; fin_cases i; rfl : SimplexCategory.δ 1 ≫ SimplexCategory.δ 1 =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)))).trans s.2.1,
    (congrArg (fun g => g.hom.hom s.1) ((X.map_comp _ _).symm.trans (congrArg (fun g => X.map g.op)
      (by ext i; fin_cases i; rfl : SimplexCategory.δ 0 ≫ SimplexCategory.δ 1 =
        SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)))).trans s.2.2.2⟩
  continuous_toFun := ((X.δ 1).hom.hom.continuous.comp continuous_subtype_val).subtype_mk _

def pathComponents : SSet.{u} where
  obj n := ZerothHomotopy (X.obj n)
  map f := TypeCat.ofHom (ZerothHomotopy.lift (fun x => ZerothHomotopy.mk ((X.map f).hom.hom x))
    fun _ _ p => ZerothHomotopy.sound (p.map (X.map f).hom.hom.continuous))
  map_id n := by
    ext x
    induction x with | mk x => ?_
    simp only [TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, Functor.map_id,
      ObjectProperty.FullSubcategory.id_hom, TopCat.hom_id, ContinuousMap.id_apply,
      ZerothHomotopy.lift_mk, id_apply]
  map_comp f g := by
    ext x
    induction x with | mk x => ?_
    simp only [TypeCat.hom_ofHom, TypeCat.Fun.toFun_apply, TypeCat.Fun.coe_mk, Functor.map_comp,
      ObjectProperty.FullSubcategory.comp_hom, TopCat.hom_comp, ContinuousMap.comp_apply,
      ZerothHomotopy.lift_mk, comp_apply]

def homotopyCategory : Cat.{u, u} :=
  SSet.hoFunctor.obj X.pathComponents

end CategoryTheory.SimplicialObject
