/-
Left actions through the centre on a right module category.
-/
import Canon.Other.Proofs.Lemmas.Category.Monoidal.OppositeMap
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralAlgebraOpposite
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralComparison
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Reversal.Centered
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# A right module category as a bimodule category through the centre

A monoidal functor `F : A ⥤ Z(P)` lets `A` act from the left on every right `P`-module category,
`a ⊙ₗ m = m ⊙ᵣ F a`, with the half-braidings crossing two acting objects, and the left action
commutes with the right one.

* `BraidedDualizability.LevelOne.centralModuleAction`: the left action.
* `BraidedDualizability.LevelOne.centralModuleComparison`: it is compared with the right action by
  identities, so the two actions commute.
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
  (M : Type u) [Category.{v} M] [MonoidalRightAction P M]

/-- A crossing followed by its inverse cancels under a right action. -/
theorem crossing_cancel (m : M) {x c d : P} (f : x ⟶ c ⊗ d) (i : c ⊗ d ≅ d ⊗ c) :
    (m ⊴ᵣ (f ≫ i.hom) ≫ (αᵣ m d c).hom) ≫ (αᵣ m d c).inv ≫ m ⊴ᵣ i.inv ≫ (αᵣ m c d).hom =
      m ⊴ᵣ f ≫ (αᵣ m c d).hom := by
  simp

/-- Two crossed acting objects followed by morphisms at the two of them. -/
theorem crossing_tensor (m : M) {x₀ x a b c d t : P} (f : x₀ ⟶ x) (g : x ⟶ a ⊗ b)
    (i : a ⊗ b ≅ b ⊗ a) (j : a ⊗ d ≅ d ⊗ a) {yb : b ⟶ d}
    (h : yb ▷ a ≫ j.inv = i.inv ≫ a ◁ yb) (ya : a ⟶ c) (z : c ⊗ d ⟶ t) :
    m ⊴ᵣ ((f ≫ g) ≫ (ya ⊗ₘ yb) ≫ z) =
      m ⊴ᵣ f ≫ (m ⊴ᵣ (g ≫ i.hom) ≫ (αᵣ m b a).hom) ≫ (m ⊴ᵣ yb) ⊵ᵣ a ≫
        ((αᵣ m d a).inv ≫ m ⊴ᵣ j.inv ≫ (αᵣ m a d).hom) ≫
          (m ⊴ᵣ ya) ⊵ᵣ d ≫ (αᵣ m c d).inv ≫ m ⊴ᵣ z := by
  have e₁ : (αᵣ m b a).hom ≫ (m ⊴ᵣ yb) ⊵ᵣ a ≫ (αᵣ m d a).inv = m ⊴ᵣ (yb ▷ a) := by
    rw [MonoidalRightAction.actionHomRight_whiskerRight]
  have e₂ : (αᵣ m a d).hom ≫ (m ⊴ᵣ ya) ⊵ᵣ d ≫ (αᵣ m c d).inv = m ⊴ᵣ (ya ▷ d) := by
    rw [MonoidalRightAction.actionHomRight_whiskerRight]
  simp only [Category.assoc]
  rw [reassoc_of% e₁, reassoc_of% e₂, ← MonoidalRightAction.actionHomRight_comp,
    ← MonoidalRightAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp,
    ← MonoidalRightAction.actionHomRight_comp, ← MonoidalRightAction.actionHomRight_comp]
  congr 1
  rw [reassoc_of% h]
  simp [MonoidalCategory.tensorHom_def']

/-- The left action `a ⊙ₗ m = m ⊙ᵣ F a`. -/
@[instance_reducible]
noncomputable def centralModuleAction : MonoidalLeftAction A M :=
  MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop
    ((F ⋙ Canon.DrinfeldCenter.mopFunctorInv) ⋙ Canon.DrinfeldCenter.forget Pᴹᵒᵖ ⋙
      Canon.mopMap (MonoidalRightAction.curriedAction P M))

/-- The associator of the action crosses the two acting objects by the half-braiding. -/
theorem centralModuleAction_assoc (a b : A) (m : M) :
    letI := centralModuleAction F M
    (αₗ a b m).hom =
      m ⊴ᵣ ((δ F a b).f ≫ ((F.obj a).2.β (F.obj b).1).hom) ≫
        (αᵣ m (F.obj b).1 (F.obj a).1).hom := by
  let := centralModuleAction F M
  change (δ ((F ⋙ Canon.DrinfeldCenter.mopFunctorInv) ⋙ Canon.DrinfeldCenter.forget Pᴹᵒᵖ ⋙
    Canon.mopMap (MonoidalRightAction.curriedAction P M)) a b).unmop.app m = _
  simp only [Functor.OplaxMonoidal.comp_δ]
  change (m ⊴ᵣ ((δ F a b).f ≫
      (δ (Canon.DrinfeldCenter.mopFunctorInv (C := P)) (F.obj a) (F.obj b)).f.unmop)) ≫
    (m ⊴ᵣ 𝟙 ((F.obj b).1 ⊗ (F.obj a).1)) ≫ (αᵣ m (F.obj b).1 (F.obj a).1).hom = _
  rw [Canon.DrinfeldCenter.δ_mopFunctorInv_f]
  exact congrArg (_ ≫ ·)
    ((congrArg (· ≫ _) (MonoidalRightAction.actionHomRight_id _ _)).trans (Category.id_comp _))

/-- The two actions are compared by identities. -/
@[reducible]
noncomputable def centralModuleComparison :
    letI := centralModuleAction F M
    Canon.CentralComparison F M :=
  letI := centralModuleAction F M
  { iso := fun a m => Iso.refl _
    naturality_left := fun f m => (Category.comp_id _).trans (Category.id_comp _).symm
    naturality_right := fun a _ _ g => (Category.comp_id _).trans (Category.id_comp _).symm
    iso_unit := fun m => by
      refine (Category.id_comp _).trans ?_
      change _ = (η ((F ⋙ Canon.DrinfeldCenter.mopFunctorInv) ⋙
        Canon.DrinfeldCenter.forget Pᴹᵒᵖ ⋙
          Canon.mopMap (MonoidalRightAction.curriedAction P M))).unmop.app m
      simp only [Functor.OplaxMonoidal.comp_η]
      have h : (η (Canon.DrinfeldCenter.mopFunctorInv (C := P))).f.unmop = 𝟙 (𝟙_ P) :=
        (Category.comp_id _).symm.trans (congrArg (fun f => (Center.Hom.f f).unmop)
          (Functor.Monoidal.η_ε (Canon.DrinfeldCenter.mopFunctorInv (C := P))))
      change _ = (m ⊴ᵣ ((η F).f ≫ (η (Canon.DrinfeldCenter.mopFunctorInv (C := P))).f.unmop)) ≫
        (m ⊴ᵣ 𝟙 (𝟙_ P)) ≫ (ρᵣ m).hom
      rw [h]
      exact (congrArg₂ (fun x y => m ⊴ᵣ x ≫ y) (Category.comp_id _)
        ((congrArg (· ≫ _) (MonoidalRightAction.actionHomRight_id _ _)).trans
          (Category.id_comp _))).symm
    iso_tensor := fun a b m => by
      refine (Category.id_comp _).trans ?_
      rw [centralModuleAction_assoc]
      refine Eq.symm ?_
      change _ ≫ a ⊴ₗ 𝟙 (b ⊙ₗ m) ≫ 𝟙 _ ≫ _ = _
      rw [MonoidalLeftAction.actionHomRight_id]
      refine (congrArg (fun t => _ ≫ t) ((Category.id_comp _).trans (Category.id_comp _))).trans
        ?_
      exact crossing_cancel M m (δ F a b).f ((F.obj a).2.β (F.obj b).1) }

/-- The comparison at a tensor product, followed by two morphisms at the factors. -/
theorem centralModule_tensor (a b : A) (m : M) {t' : A} (x : t' ⟶ a ⊗ b) {c d t : P}
    (ya : (F.obj a).1 ⟶ c) (yb : (F.obj b).1 ⟶ d) (z : c ⊗ d ⟶ t) :
    letI := centralModuleAction F M
    m ⊴ᵣ (((F.map x).f ≫ (δ F a b).f) ≫ (ya ⊗ₘ yb) ≫ z) =
      x ⊵ₗ m ≫ (αₗ a b m).hom ≫ a ⊴ₗ (m ⊴ᵣ yb) ≫
        ((centralModuleComparison F M).middle a m d).inv ≫
          (m ⊴ᵣ ya) ⊵ᵣ d ≫ (αᵣ m c d).inv ≫ m ⊴ᵣ z := by
  let := centralModuleAction F M
  have hm : ((centralModuleComparison F M).middle a m d).inv =
      (αᵣ m d (F.obj a).1).inv ≫ m ⊴ᵣ ((F.obj a).2.β d).inv ≫ (αᵣ m (F.obj a).1 d).hom := by
    change 𝟙 _ ≫ ((αᵣ m d (F.obj a).1).inv ≫ _ ≫ _) ≫ 𝟙 _ ⊵ᵣ d = _
    rw [MonoidalRightAction.id_actionHomLeft]
    exact (Category.id_comp _).trans (Category.comp_id _)
  rw [centralModuleAction_assoc, hm]
  change _ = m ⊴ᵣ (F.map x).f ≫ _ ≫ (m ⊴ᵣ yb) ⊵ᵣ (F.obj a).1 ≫ _
  have hβ : yb ▷ (F.obj a).1 ≫ ((F.obj a).2.β d).inv =
      ((F.obj a).2.β (F.obj b).1).inv ≫ (F.obj a).1 ◁ yb := by
    rw [Iso.comp_inv_eq, Category.assoc, (F.obj a).2.naturality, Iso.inv_hom_id_assoc]
  exact crossing_tensor M m (F.map x).f (δ F a b).f ((F.obj a).2.β _) ((F.obj a).2.β _) hβ ya z

end BraidedDualizability.LevelOne
