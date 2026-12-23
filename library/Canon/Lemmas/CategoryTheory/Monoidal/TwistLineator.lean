/-
Twisting the lineators of a module functor by a monoidal automorphism of the identity.
-/
import Canon.Lemmas.TensorCat.SingleObjAction
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Lineators of a module functor are not unique

If `θ` is a monoidal natural automorphism of the identity functor of `C`, the lineators of a
module functor can be composed with the action of `θ` to give a second module functor structure.
On the category `Discrete G × SingleObj G` of a commutative group `G`, whose objects are the
elements of `G` and whose morphisms are automorphisms in `G`, such an automorphism is `g ↦ g`.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃ u

namespace CategoryTheory

open MonoidalCategory MonoidalCategory.MonoidalLeftAction

namespace Functor.LeftLinear

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalLeftAction C D] {D' : Type u₃} [Category.{v₃} D'] [MonoidalLeftAction C D']
  {F : D ⥤ D'}

open LaxLeftLinear OplaxLeftLinear

/-- The lineators composed with the action of a monoidal automorphism of the identity. -/
@[instance_reducible]
def twistByAuto (L : F.LeftLinear C) (θ : 𝟭 C ≅ 𝟭 C)
    (hu : θ.hom.app (𝟙_ C) = 𝟙 _)
    (ht : ∀ c c' : C, θ.hom.app (c ⊗ c') = θ.hom.app c ⊗ₘ θ.hom.app c') : F.LeftLinear C :=
  letI := L
  have hu' : θ.inv.app (𝟙_ C) = 𝟙 _ := by
    rw [← cancel_epi (θ.hom.app (𝟙_ C)), Iso.hom_inv_id_app, hu]
    simp
  have ht' : ∀ c c' : C, θ.inv.app (c ⊗ c') = θ.inv.app c ⊗ₘ θ.inv.app c' := fun c c' => by
    rw [← cancel_epi (θ.hom.app (c ⊗ c')), Iso.hom_inv_id_app, ht]
    simp
  { μₗ := fun c d => θ.hom.app c ⊵ₗ F.obj d ≫ μₗ F c d
    μₗ_naturality_left := fun {c c'} f d => by
      have h : f ≫ θ.hom.app c' = θ.hom.app c ≫ f := θ.hom.naturality f
      rw [← comp_actionHomLeft_assoc]
      erw [h]
      rw [comp_actionHomLeft_assoc, Category.assoc]
      erw [μₗ_naturality_left F f d]
    μₗ_naturality_right := fun c {d d'} f => by
      rw [← Category.assoc]
      erw [action_exchange]
      simp
    μₗ_associativity := fun c c' d => by
      rw [Category.assoc, μₗ_associativity, ht, tensorHom_def]
      erw [comp_actionHomLeft, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft]
      simp only [Functor.id_obj, actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc]
      simp only [← actionHomRight_comp_assoc]
      congr 1
      exact action_exchange_assoc (θ.hom.app c) (θ.hom.app c' ⊵ₗ F.obj d ≫ μₗ F c' d) _ |>.symm
    μₗ_unitality := fun d => by
      rw [hu]
      simp
    δₗ := fun c d => δₗ F c d ≫ θ.inv.app c ⊵ₗ F.obj d
    δₗ_naturality_left := fun {c c'} f d => by
      have h : f ≫ θ.inv.app c' = θ.inv.app c ≫ f := θ.inv.naturality f
      rw [δₗ_naturality_left_assoc, Category.assoc, ← comp_actionHomLeft, ← comp_actionHomLeft]
      erw [h]
    δₗ_naturality_right := fun c {d d'} f => by
      rw [δₗ_naturality_right_assoc, Category.assoc]
      erw [action_exchange]
      rfl
    δₗ_associativity := fun c c' d => by
      rw [Category.assoc, ht', tensorHom_def]
      erw [comp_actionHomLeft, whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft]
      simp only [Functor.id_obj, actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, Category.comp_id, δₗ_associativity_assoc]
      rw [← action_exchange_assoc]
    δₗ_unitality_inv := fun d => by
      rw [hu']
      simp
    μₗ_comp_δₗ := fun c d => by
      simp only [Category.assoc]
      erw [μₗ_comp_δₗ_assoc, ← comp_actionHomLeft, Iso.hom_inv_id_app, id_actionHomLeft]
      rfl
    δₗ_comp_μₗ := fun c d => by
      simp only [Category.assoc]
      erw [← comp_actionHomLeft_assoc, Iso.inv_hom_id_app, id_actionHomLeft, Category.id_comp,
        δₗ_comp_μₗ] }

/-- The lineators of the twisted structure. -/
theorem twistByAuto_μₗ (L : F.LeftLinear C) (θ : 𝟭 C ≅ 𝟭 C) (hu : θ.hom.app (𝟙_ C) = 𝟙 _)
    (ht : ∀ c c' : C, θ.hom.app (c ⊗ c') = θ.hom.app c ⊗ₘ θ.hom.app c') (c : C) (d : D) :
    (L.twistByAuto θ hu ht).μₗ c d = θ.hom.app c ⊵ₗ F.obj d ≫ L.μₗ c d :=
  rfl

end Functor.LeftLinear

namespace GroupTwist

attribute [local instance] SingleObj.commMonoidalCategory

variable (G : Type u) [CommGroup G]

/-- The dual of the object `g` of `Discrete G × SingleObj G` is `g⁻¹`. A definition, to be made
a local instance where it is used. -/
abbrev rightRigid : RightRigidCategory (Discrete G × SingleObj G) where
  rightDual x :=
    { rightDual := (⟨x.1.as⁻¹⟩, SingleObj.star G)
      exact :=
        { coevaluation' := (Discrete.eqToHom (mul_inv_cancel x.1.as).symm, (1 : G))
          evaluation' := (Discrete.eqToHom (inv_mul_cancel x.1.as), (1 : G))
          coevaluation_evaluation' := Prod.ext (Subsingleton.elim _ _) (by
            change (1 : G) * 1 * 1 = 1 * 1
            simp)
          evaluation_coevaluation' := Prod.ext (Subsingleton.elim _ _) (by
            change (1 : G) * 1 * 1 = 1 * 1
            simp) } }

/-- The automorphism of the identity that is `g` at the object `g`. -/
def auto : 𝟭 (Discrete G × SingleObj G) ≅ 𝟭 (Discrete G × SingleObj G) :=
  NatIso.ofComponents
    (fun x =>
      { hom := (𝟙 x.1, x.1.as)
        inv := (𝟙 x.1, x.1.as⁻¹)
        hom_inv_id := Prod.ext (Subsingleton.elim _ _) (inv_mul_cancel x.1.as)
        inv_hom_id := Prod.ext (Subsingleton.elim _ _) (mul_inv_cancel x.1.as) })
    (fun {x y} f => Prod.ext (Subsingleton.elim _ _) (by
      change y.1.as * _ = _ * x.1.as
      rw [← Discrete.eq_of_hom f.1]
      exact mul_comm _ _))

/-- It is monoidal. -/
theorem auto_app_tensor (x y : Discrete G × SingleObj G) :
    (auto G).hom.app (x ⊗ y) = (auto G).hom.app x ⊗ₘ (auto G).hom.app y :=
  Prod.ext (Subsingleton.elim _ _) rfl

/-- It is the identity at the unit. -/
theorem auto_app_unit : (auto G).hom.app (𝟙_ (Discrete G × SingleObj G)) = 𝟙 _ :=
  Prod.ext (Subsingleton.elim _ _) rfl

/-- Whiskered with any object it is the identity only at the unit of `G`. -/
theorem auto_whiskerRight_ne {g : G} (hg : g ≠ 1) (y : Discrete G × SingleObj G) :
    (auto G).hom.app (⟨g⟩, SingleObj.star G) ▷ y ≠ 𝟙 _ :=
  fun h => hg (congrArg
    (fun f : ((⟨g⟩, SingleObj.star G) : Discrete G × SingleObj G) ⊗ y ⟶
      ((⟨g⟩, SingleObj.star G) : Discrete G × SingleObj G) ⊗ y => (show G from f.2)) h)

end GroupTwist

end CategoryTheory
