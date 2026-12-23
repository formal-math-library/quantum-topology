/-
Right actions through the centre on a left module category.
-/
import Canon.Other.Proofs.Lemmas.Category.Monoidal.OppositeMap
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralAlgebraOpposite
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralComparison.Left
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Reversal.Centered
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# A left module category as a bimodule category through the centre

A monoidal functor `F : A ⥤ Z(P)` lets `A` act from the right on every left `P`-module category,
`m ⊙ᵣ a = F a ⊙ₗ m`, with the inverse half-braidings crossing two acting objects, and the right
action commutes with the left one.

* `BraidedDualizability.LevelOne.centralModuleRightAction`: the right action.
* `BraidedDualizability.LevelOne.centralModuleLeftComparison`: it is compared with the left action
  by identities, so the two actions commute.
-/

universe v v₁ u u₁

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.LevelOne

open Functor.LaxMonoidal Functor.OplaxMonoidal

attribute [local instance] endofunctorMonoidalCategory

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {P : Type u} [Category.{v} P] [MonoidalCategory P]
  (F : A ⥤ Canon.DrinfeldCenter P) [F.Monoidal]
  (M : Type u) [Category.{v} M] [MonoidalLeftAction P M]

/-- The functor to endofunctors that gives the right action. -/
noncomputable abbrev centralEndofunctor : A ⥤ M ⥤ M :=
  (F ⋙ Canon.DrinfeldCenter.mopFunctor) ⋙ Canon.DrinfeldCenter.forget Pᴹᵒᵖ ⋙
    Canon.mopMap (MonoidalLeftAction.curriedActionMop P M) ⋙
      (MonoidalOpposite.mopMopEquivalence (M ⥤ M)).functor

/-- The right action `m ⊙ᵣ a = F a ⊙ₗ m`. -/
@[instance_reducible]
noncomputable def centralModuleRightAction : MonoidalRightAction A M :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (centralEndofunctor F M)

/-- The associator of the action crosses the two acting objects by the inverse half-braiding. -/
theorem centralModuleRightAction_assoc (a b : A) (m : M) :
    letI := centralModuleRightAction F M
    (αᵣ m a b).hom =
      ((δ F a b).f ≫ ((F.obj b).2.β (F.obj a).1).inv) ⊵ₗ m ≫
        (αₗ (F.obj b).1 (F.obj a).1 m).hom := by
  let := centralModuleRightAction F M
  change (δ (centralEndofunctor F M) a b).app m = _
  simp only [Functor.OplaxMonoidal.comp_δ]
  change ((δ F a b).f ≫
      (δ (Canon.DrinfeldCenter.mopFunctor (C := P)) (F.obj a) (F.obj b)).f.unmop) ⊵ₗ m ≫
    (𝟙 ((F.obj b).1 ⊗ (F.obj a).1)) ⊵ₗ m ≫
      (αₗ (F.obj b).1 (F.obj a).1 m).hom ≫ 𝟙 _ = _
  rw [Canon.DrinfeldCenter.δ_mopFunctor_f]
  exact congrArg (_ ≫ ·) ((congrArg (· ≫ _) (MonoidalLeftAction.id_actionHomLeft _ _)).trans
    ((Category.id_comp _).trans (Category.comp_id _)))

/-- The two actions are compared by identities. -/
@[reducible]
noncomputable def centralModuleLeftComparison :
    letI := centralModuleRightAction F M
    Canon.LeftCentralComparison F M :=
  letI := centralModuleRightAction F M
  { iso := fun a m => Iso.refl _
    naturality_left := fun f m => (Category.comp_id _).trans (Category.id_comp _).symm
    naturality_right := fun a _ _ g => (Category.comp_id _).trans (Category.id_comp _).symm
    iso_unit := fun m => by
      refine (Category.id_comp _).trans ?_
      change (η (centralEndofunctor F M)).app m = _
      simp only [Functor.OplaxMonoidal.comp_η]
      have h : (η (Canon.DrinfeldCenter.mopFunctor (C := P))).f.unmop = 𝟙 (𝟙_ P) :=
        (Category.comp_id _).symm.trans (congrArg (fun f => (Center.Hom.f f).unmop)
          (Functor.Monoidal.η_ε (Canon.DrinfeldCenter.mopFunctor (C := P))))
      change ((η F).f ≫ (η (Canon.DrinfeldCenter.mopFunctor (C := P))).f.unmop) ⊵ₗ m ≫
        (𝟙 (𝟙_ P)) ⊵ₗ m ≫ (λₗ m).hom ≫ 𝟙 _ = _
      rw [h]
      exact congrArg₂ (fun x y => x ⊵ₗ m ≫ y) (Category.comp_id _)
        ((congrArg (· ≫ _) (MonoidalLeftAction.id_actionHomLeft _ _)).trans
          ((Category.id_comp _).trans (Category.comp_id _)))
    iso_tensor := fun a b m => by
      refine (Category.id_comp _).trans ?_
      rw [centralModuleRightAction_assoc]
      have h : (Iso.refl ((F.obj b).1 ⊙ₗ (F.obj a).1 ⊙ₗ m)).hom ≫
          (Iso.refl ((F.obj a).1 ⊙ₗ m)).hom ⊵ᵣ b = 𝟙 _ :=
        (Category.id_comp _).trans (MonoidalRightAction.id_actionHomLeft b ((F.obj a).1 ⊙ₗ m))
      refine Eq.trans ?_ (congrArg (fun t => _ ≫ _ ≫ t) h.symm)
      refine Eq.trans ?_ (congrArg (fun t => _ ≫ t) (Category.comp_id _).symm)
      refine (congrArg (· ≫ _) (MonoidalLeftAction.comp_actionHomLeft _ _ _)).trans ?_
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg ((δ F a b).f ⊵ₗ m ≫ ·) (Iso.hom_inv_id_assoc _ _).symm }

/-- Two morphisms into the images of two objects, moved across the right action of their tensor
product. -/
theorem centralModuleRightAction_tensor (a b : A) (m : M) {t : A} (x : a ⊗ b ⟶ t) {c d t' : P}
    (z : t' ⟶ c ⊗ d) (ya : c ⟶ (F.obj a).1) (yb : d ⟶ (F.obj b).1) :
    letI := centralModuleRightAction F M
    (z ≫ (ya ⊗ₘ yb) ≫ (μ F a b).f ≫ (F.map x).f) ⊵ₗ m =
      z ⊵ₗ m ≫ (αₗ c d m).hom ≫ c ⊴ₗ (yb ⊵ₗ m) ≫
        ((centralModuleLeftComparison F M).middle c m b).inv ≫ (ya ⊵ₗ m) ⊵ᵣ b ≫
          (αᵣ m a b).inv ≫ m ⊴ᵣ x := by
  let := centralModuleRightAction F M
  let κ := centralModuleLeftComparison F M
  have hn : ya ⊵ₗ (m ⊙ᵣ b) ≫ (κ.middle (F.obj a).1 m b).inv =
      (κ.middle c m b).inv ≫ (ya ⊵ₗ m) ⊵ᵣ b := by
    rw [Iso.comp_inv_eq, Category.assoc, κ.middle_naturality_left ya m b, Iso.inv_hom_id_assoc]
  have hμ : (μ F a b).f ⊵ₗ m =
      (αₗ (F.obj a).1 (F.obj b).1 m).hom ≫ (κ.middle (F.obj a).1 m b).inv ≫ (αᵣ m a b).inv := by
    have h : 𝟙 _ = (δ F a b).f ⊵ₗ m ≫ (αₗ (F.obj a).1 (F.obj b).1 m).hom ≫
        (κ.middle (F.obj a).1 m b).inv ≫ (αᵣ m a b).inv := by
      refine (κ.iso_tensor_middle a b m).trans (congrArg (fun t => _ ≫ _ ≫ t) ?_)
      refine Eq.trans (congrArg (· ≫ _) (MonoidalLeftAction.actionHomRight_id _ _))
        ((Category.id_comp _).trans (congrArg (_ ≫ ·) ?_))
      exact (congrArg (· ≫ _) (MonoidalRightAction.id_actionHomLeft b _)).trans
        (Category.id_comp _)
    refine (Category.comp_id _).symm.trans ((congrArg ((μ F a b).f ⊵ₗ m ≫ ·) h).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.id_comp _))
    exact (MonoidalLeftAction.comp_actionHomLeft _ _ _).symm.trans
      ((congrArg (· ⊵ₗ m) (congrArg Center.Hom.f (Functor.Monoidal.μ_δ F a b))).trans
        (MonoidalLeftAction.id_actionHomLeft _ _))
  have hy : (ya ⊗ₘ yb) ⊵ₗ m ≫ (αₗ (F.obj a).1 (F.obj b).1 m).hom =
      (αₗ c d m).hom ≫ c ⊴ₗ (yb ⊵ₗ m) ≫ ya ⊵ₗ ((F.obj b).1 ⊙ₗ m) := by
    rw [MonoidalCategory.tensorHom_def', MonoidalLeftAction.comp_actionHomLeft,
      MonoidalLeftAction.whiskerRight_actionHomLeft,
      MonoidalLeftAction.whiskerLeft_actionHomLeft]
    simp
  simp only [MonoidalLeftAction.comp_actionHomLeft]
  refine (congrArg (fun t => _ ≫ _ ≫ t) ((MonoidalLeftAction.comp_actionHomLeft _ _ _).trans
    ((congrArg (· ≫ _) hμ).trans (Category.assoc _ _ _)))).trans ?_
  refine congrArg (z ⊵ₗ m ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hy).trans ?_)
  simp only [Category.assoc]
  refine congrArg (fun t => _ ≫ _ ≫ t) ?_
  refine (congrArg (ya ⊵ₗ (m ⊙ᵣ b) ≫ ·) (Category.assoc _ _ _)).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans (Category.assoc _ _ _))

end BraidedDualizability.LevelOne
