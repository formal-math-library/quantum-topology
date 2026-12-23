/-
Reindexing graded modules along an isomorphism of monoids of degrees.
-/
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.GradedObject.Braiding
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Reindexing graded modules along an isomorphism of degrees

For an isomorphism `e : I ≃+ J` of commutative monoids the functor `X ↦ X ∘ e` from `J`-graded
to `I`-graded modules is strong monoidal and respects the braiding.

## Main definitions

* `CategoryTheory.GradedObject.reindexTensorIso`: the comparison of tensor products.
* `CategoryTheory.GradedObject.reindexBraided`: the braided monoidal structure on the reindexing
  functor.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Limits
open CategoryTheory.GradedObject.Monoidal

namespace CategoryTheory.GradedObject

variable {k : Type u} [CommRing k] {I J : Type u} [AddCommMonoid I] [AddCommMonoid J]

/-- Replacing the two degrees of an inclusion by equal ones. -/
theorem ιTensorObj_congr {X Y : GradedObject I (ModuleCat.{u} k)} {a a' b b' : I} (ha : a = a')
    (hb : b = b') (i : I) (h : a + b = i) (h' : a' + b' = i) :
    (eqToHom (congrArg X ha) ⊗ₘ eqToHom (congrArg Y hb)) ≫ ιTensorObj X Y a' b' i h' =
      ιTensorObj X Y a b i h := by
  subst ha hb
  simp

variable (e : I ≃+ J)

/-- The comparison `(X ∘ e) ⊗ (Y ∘ e) ≅ (X ⊗ Y) ∘ e`. -/
def reindexTensorIso (X Y : GradedObject J (ModuleCat.{u} k)) :
    tensorObj ((comap (ModuleCat.{u} k) e).obj X) ((comap (ModuleCat.{u} k) e).obj Y) ≅
      (comap (ModuleCat.{u} k) e).obj (tensorObj X Y) :=
  isoMk _ _ fun i =>
    { hom := tensorObjDesc fun a b h => ιTensorObj X Y (e a) (e b) (e i) (by rw [← map_add, h])
      inv := tensorObjDesc (X₁ := X) (X₂ := Y) (k := e i) fun a b h =>
        (eqToHom (congrArg X (e.apply_symm_apply a).symm) ⊗ₘ
            eqToHom (congrArg Y (e.apply_symm_apply b).symm)) ≫
          ιTensorObj ((comap (ModuleCat.{u} k) e).obj X) ((comap (ModuleCat.{u} k) e).obj Y)
            (e.symm a) (e.symm b) i (by rw [← map_add, h, e.symm_apply_apply])
      hom_inv_id := by
        refine tensorObj_ext _ _ fun a b h => ?_
        rw [ι_tensorObjDesc_assoc, Category.comp_id]
        refine (ι_tensorObjDesc ..).trans ?_
        exact ιTensorObj_congr (X := (comap (ModuleCat.{u} k) e).obj X)
          (Y := (comap (ModuleCat.{u} k) e).obj Y) (e.symm_apply_apply a).symm
          (e.symm_apply_apply b).symm i h _
      inv_hom_id := by
        refine tensorObj_ext (X₁ := X) (X₂ := Y) _ _ fun a b h => ?_
        rw [ι_tensorObjDesc_assoc, Category.assoc, ι_tensorObjDesc]
        refine Eq.trans ?_ (Category.comp_id _).symm
        exact ιTensorObj_congr (X := X) (Y := Y) (e.apply_symm_apply a).symm
          (e.apply_symm_apply b).symm (e i) h _ }

@[reassoc]
theorem ι_reindexTensorIso_hom (X Y : GradedObject J (ModuleCat.{u} k)) (a b i : I)
    (h : a + b = i) :
    ιTensorObj ((comap (ModuleCat.{u} k) e).obj X) ((comap (ModuleCat.{u} k) e).obj Y) a b i h ≫
        (reindexTensorIso e X Y).hom i =
      ιTensorObj X Y (e a) (e b) (e i) (by rw [← map_add, h]) :=
  ι_tensorObjDesc (X₁ := (comap (ModuleCat.{u} k) e).obj X)
    (X₂ := (comap (ModuleCat.{u} k) e).obj Y)
    (f := fun a b h => ιTensorObj X Y (e a) (e b) (e i) (by rw [← map_add, h])) a b h

variable [DecidableEq I] [DecidableEq J]

/-- The unit is the ground ring in a degree equal to zero. -/
def tensorUnitIsoOfEq {i : I} (h : i = 0) :
    (tensorUnit : GradedObject I (ModuleCat.{u} k)) i ≅ 𝟙_ (ModuleCat.{u} k) :=
  singleObjApplyIsoOfEq 0 (𝟙_ (ModuleCat.{u} k)) i h

/-- The comparison of the units: both are `k` in degree zero. -/
def reindexUnitIso :
    (tensorUnit : GradedObject I (ModuleCat.{u} k)) ≅
      (comap (ModuleCat.{u} k) e).obj tensorUnit :=
  isoMk _ _ fun i =>
    if h : i = 0 then
      tensorUnitIsoOfEq h ≪≫ (tensorUnitIsoOfEq (i := e i) (by rw [h, map_zero])).symm
    else
      (isInitialTensorUnitApply i h).uniqueUpToIso
        (isInitialTensorUnitApply (e i) ((AddEquivClass.map_ne_zero_iff).2 h))

/-- The comparison of units in degree zero. -/
theorem reindexUnitIso_hom_zero :
    (tensorUnit₀ (I := I) (C := ModuleCat.{u} k)).inv ≫ (reindexUnitIso (k := k) e).hom 0 =
      (tensorUnit₀ (I := J) (C := ModuleCat.{u} k)).inv ≫
        eqToHom (congrArg (tensorUnit : GradedObject J (ModuleCat.{u} k)) (map_zero e).symm) := by
  change (tensorUnitIsoOfEq (rfl : (0 : I) = 0)).inv ≫
    (if h : (0 : I) = 0 then _ else _ : _ ≅ _).hom = _
  rw [dif_pos rfl, Iso.trans_hom, Iso.inv_hom_id_assoc, Iso.symm_hom]
  have key : ∀ (j : J) (hj : j = 0), (tensorUnitIsoOfEq (k := k) hj).inv =
      (tensorUnit₀ (I := J) (C := ModuleCat.{u} k)).inv ≫
        eqToHom (congrArg (tensorUnit : GradedObject J (ModuleCat.{u} k)) hj.symm) := by
    rintro _ rfl
    rw [eqToHom_refl, Category.comp_id]
    rfl
  exact key _ _

/-- The strong monoidal structure of reindexing along an isomorphism of degrees. -/
def reindexCoreMonoidal : (comap (ModuleCat.{u} k) e).CoreMonoidal where
  εIso := reindexUnitIso e
  μIso := reindexTensorIso e
  μIso_hom_natural_left f X' := by
    funext i
    refine tensorObj_ext _ _ fun a b h => ?_
    change ιTensorObj _ _ a b i h ≫ Monoidal.tensorHom _ _ i ≫ _ =
      ιTensorObj _ _ a b i h ≫ (reindexTensorIso e _ _).hom i ≫ Monoidal.tensorHom f (𝟙 X') (e i)
    rw [ι_tensorHom_assoc, ι_reindexTensorIso_hom_assoc, ι_reindexTensorIso_hom, ι_tensorHom]
    rfl
  μIso_hom_natural_right X' f := by
    funext i
    refine tensorObj_ext _ _ fun a b h => ?_
    change ιTensorObj _ _ a b i h ≫ Monoidal.tensorHom _ _ i ≫ _ =
      ιTensorObj _ _ a b i h ≫ (reindexTensorIso e _ _).hom i ≫ Monoidal.tensorHom (𝟙 X') f (e i)
    rw [ι_tensorHom_assoc, ι_reindexTensorIso_hom_assoc, ι_reindexTensorIso_hom, ι_tensorHom]
    rfl
  associativity X Y Z := by
    funext i
    refine tensorObj₃'_ext _ _ fun a b c h => ?_
    change ιTensorObj₃' _ _ _ a b c i h ≫ Monoidal.tensorHom _ _ i ≫ (reindexTensorIso e _ Z).hom i ≫
        (Monoidal.associator X Y Z).hom (e i) =
      ιTensorObj₃' _ _ _ a b c i h ≫ (Monoidal.associator _ _ _).hom i ≫ Monoidal.tensorHom _ _ i ≫
        (reindexTensorIso e X _).hom i
    rw [ιTensorObj₃'_associator_hom_assoc, ιTensorObj₃'_eq _ _ _ a b c i h _ rfl,
      ιTensorObj₃_eq _ _ _ a b c i h _ rfl]
    simp only [Category.assoc, ι_tensorHom_assoc]
    rw [ι_reindexTensorIso_hom_assoc, ι_reindexTensorIso_hom]
    simp only [categoryOfGradedObjects_id, MonoidalCategory.tensorHom_id,
      MonoidalCategory.id_tensorHom]
    rw [← comp_whiskerRight_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ι_reindexTensorIso_hom, ι_reindexTensorIso_hom]
    have h' : e a + e b + e c = e i := by rw [← map_add, ← map_add, h]
    have e12 := ιTensorObj₃'_eq X Y Z (e a) (e b) (e c) (e i) h' (e (a + b)) (map_add e a b).symm
    have e23 := ιTensorObj₃_eq X Y Z (e a) (e b) (e c) (e i) h' (e (b + c)) (map_add e b c).symm
    change (ιTensorObj X Y (e a) (e b) (e (a + b)) _ ▷ Z (e c)) ≫
        ιTensorObj (Monoidal.tensorObj X Y) Z (e (a + b)) (e c) (e i) _ ≫ (Monoidal.associator X Y Z).hom (e i) =
      (α_ _ _ _).hom ≫ X (e a) ◁ ιTensorObj Y Z (e b) (e c) (e (b + c)) _ ≫
        ιTensorObj X (Monoidal.tensorObj Y Z) (e a) (e (b + c)) (e i) _
    rw [← Category.assoc, ← e12, ← e23, ιTensorObj₃'_associator_hom]
  left_unitality X := by
    rw [← cancel_epi (λ_ ((comap (ModuleCat.{u} k) e).obj X)).inv, Iso.inv_hom_id]
    symm
    funext i
    change (Monoidal.leftUnitor _).inv i ≫ Monoidal.tensorHom (reindexUnitIso e).hom (𝟙 _) i ≫
      (reindexTensorIso e tensorUnit X).hom i ≫ (Monoidal.leftUnitor X).hom (e i) = 𝟙 _
    rw [leftUnitor_inv_apply]
    simp only [Category.assoc, ι_tensorHom_assoc, categoryOfGradedObjects_id,
      MonoidalCategory.tensorHom_id]
    rw [← comp_whiskerRight_assoc, reindexUnitIso_hom_zero, ι_reindexTensorIso_hom_assoc]
    have key : ∀ (z : J) (hz : 0 = z) (h' : z + e i = e i),
        (λ_ (X (e i))).inv ≫ ((tensorUnit₀ (I := J) (C := ModuleCat.{u} k)).inv ≫
            eqToHom (congrArg (tensorUnit : GradedObject J (ModuleCat.{u} k)) hz)) ▷ X (e i) ≫
          ιTensorObj tensorUnit X z (e i) (e i) h' ≫ (Monoidal.leftUnitor X).hom (e i) =
        𝟙 (X (e i)) := by
      rintro _ rfl h'
      rw [eqToHom_refl, Category.comp_id, ← Category.assoc, ← Category.assoc,
        Category.assoc (λ_ (X (e i))).inv, ← leftUnitor_inv_apply]
      exact congrFun (Monoidal.leftUnitor X).inv_hom_id (e i)
    exact key _ (map_zero e).symm _
  right_unitality X := by
    rw [← cancel_epi (ρ_ ((comap (ModuleCat.{u} k) e).obj X)).inv, Iso.inv_hom_id]
    symm
    funext i
    change (Monoidal.rightUnitor _).inv i ≫ Monoidal.tensorHom (𝟙 _) (reindexUnitIso e).hom i ≫
      (reindexTensorIso e X tensorUnit).hom i ≫ (Monoidal.rightUnitor X).hom (e i) = 𝟙 _
    rw [rightUnitor_inv_apply]
    simp only [Category.assoc, ι_tensorHom_assoc, categoryOfGradedObjects_id,
      MonoidalCategory.id_tensorHom]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, reindexUnitIso_hom_zero,
      ι_reindexTensorIso_hom_assoc]
    have key : ∀ (z : J) (hz : 0 = z) (h' : e i + z = e i),
        (ρ_ (X (e i))).inv ≫ X (e i) ◁ ((tensorUnit₀ (I := J) (C := ModuleCat.{u} k)).inv ≫
            eqToHom (congrArg (tensorUnit : GradedObject J (ModuleCat.{u} k)) hz)) ≫
          ιTensorObj X tensorUnit (e i) z (e i) h' ≫ (Monoidal.rightUnitor X).hom (e i) =
        𝟙 (X (e i)) := by
      rintro _ rfl h'
      rw [eqToHom_refl, Category.comp_id, ← Category.assoc, ← Category.assoc,
        Category.assoc (ρ_ (X (e i))).inv, ← rightUnitor_inv_apply]
      exact congrFun (Monoidal.rightUnitor X).inv_hom_id (e i)
    exact key _ (map_zero e).symm _

/-- Reindexing along an isomorphism of degrees is monoidal. -/
@[implicit_reducible]
def reindexMonoidal : (comap (ModuleCat.{u} k) e).Monoidal :=
  (reindexCoreMonoidal e).toMonoidal

omit [DecidableEq I] [DecidableEq J] in
/-- Reindexing commutes with the braiding. -/
theorem reindex_braiding (X Y : GradedObject J (ModuleCat.{u} k)) :
    (reindexTensorIso e X Y).hom ≫ (comap (ModuleCat.{u} k) e).map (Monoidal.braiding X Y).hom =
      (Monoidal.braiding ((comap (ModuleCat.{u} k) e).obj X) ((comap (ModuleCat.{u} k) e).obj Y)).hom ≫
        (reindexTensorIso e Y X).hom := by
  funext i
  refine tensorObj_ext _ _ fun a b h => ?_
  change ιTensorObj _ _ a b i h ≫ (reindexTensorIso e X Y).hom i ≫ (Monoidal.braiding X Y).hom (e i) =
    ιTensorObj _ _ a b i h ≫ (Monoidal.braiding _ _).hom i ≫ (reindexTensorIso e Y X).hom i
  simp only [braiding, ι_tensorObjDesc_assoc, Category.assoc]
  rw [ι_reindexTensorIso_hom, ι_reindexTensorIso_hom_assoc, ι_tensorObjDesc]
  rfl

/-- Reindexing along an isomorphism of degrees is braided. -/
@[implicit_reducible]
def reindexBraided : (comap (ModuleCat.{u} k) e).Braided :=
  letI := reindexMonoidal (k := k) e
  { braided := fun X Y => reindex_braiding e X Y }

end CategoryTheory.GradedObject
