/-
Tests for the functor of a centralizer.
-/
import Canon.CategoryTheory.Monad.CentralHopfMonad.CenterAction.Sanity
import Canon.CategoryTheory.Monad.CentralHopfMonad.Functor
import Canon.Lemmas.CategoryTheory.CentralMonad.PeriodicMap
import Mathlib.Data.ZMod.Defs

/-!
# Tests for the functor of a centralizer

* The functor is determined by the legs: two centralizers have naturally isomorphic functors, in
  exactly one way over the legs.
* The periodic monotone maps, which are not braided, and the representations of the group of
  order two have centralizers. For the periodic maps `Z(𝟙)` is the unit
  and `Z` of the translation by one is the translation by two, which is not `Z(𝟙) ⊗ V`.
* On a morphism it is the only map compatible with the legs. It is faithful on the endomorphisms
  of the unit object, so for the representations of the group of order two it separates zero
  from the identity; there it doubles the dimension of every object.
-/

noncomputable section

namespace CategoryTheory.CentralizerFunctorSanity

open MonoidalCategory Limits Opposite PeriodicMap

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable (Z Z' : Centralizer C)

/-- A morphism out of a coend is determined by the legs. -/
theorem legs_jointly_epi {V W : C} (f g : Z.functor.obj V ⟶ W)
    (h : ∀ X, Z.ι V X ≫ f = Z.ι V X ≫ g) : f = g :=
  Z.hom_ext h

/-- The universal family is natural in `V`: this is the value of the functor on a morphism. -/
theorem ι_naturality {V W : C} (f : V ⟶ W) (X : C) :
    Z.ι V X ≫ Z.functor.map f = ((Xᘁ : C) ◁ f) ▷ X ≫ Z.ι W X :=
  Z.ι_map f X

/-- The value on a morphism is the only one for which the legs are natural. -/
theorem existsUnique_map {V W : C} (f : V ⟶ W) :
    ∃! g : Z.functor.obj V ⟶ Z.functor.obj W,
      ∀ X, Z.ι V X ≫ g = ((Xᘁ : C) ◁ f) ▷ X ≫ Z.ι W X :=
  ⟨Z.functor.map f, ι_naturality Z f, fun _ hg =>
    Z.hom_ext fun X => (hg X).trans (ι_naturality Z f X).symm⟩

/-- The functors of two centralizers are naturally isomorphic, uniquely over the legs. -/
theorem existsUnique_natIso :
    ∃! e : Z.functor ≅ Z'.functor, ∀ V X, Z.ι V X ≫ e.hom.app V = Z'.ι V X := by
  have hc : ∀ V X, Z.ι V X ≫ ((Z.isColimit V).coconePointUniqueUpToIso (Z'.isColimit V)).hom =
      Z'.ι V X := fun V X =>
    (Z.isColimit V).comp_coconePointUniqueUpToIso_hom (Z'.isColimit V)
      (WalkingMultispan.right X)
  refine ⟨NatIso.ofComponents
    (fun V => (Z.isColimit V).coconePointUniqueUpToIso (Z'.isColimit V)) fun {V W} f => ?_,
    fun V X => hc V X, fun e he => ?_⟩
  · refine Z.hom_ext fun X => ?_
    change Z.ι V X ≫ Z.map f ≫ _ = Z.ι V X ≫ _ ≫ Z'.map f
    rw [Centralizer.ι_map_assoc, hc, reassoc_of% (hc V X), Centralizer.ι_map]
  · ext V
    exact Z.hom_ext fun X => (he V X).trans (hc V X).symm

end General

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- An endomorphism of the unit object is recovered from its image. -/
theorem map_end_unit_injective (Z : Centralizer C) (f g : 𝟙_ C ⟶ 𝟙_ C)
    (h : Z.functor.map f = Z.functor.map g) : f = g := by
  have key : ∀ f : 𝟙_ C ⟶ 𝟙_ C, (ρ_ (𝟙_ C)).inv ≫
      ((λ_ (𝟙_ C)).inv ≫ (rightDualUnitIso C).inv ▷ 𝟙_ C) ▷ 𝟙_ C ≫
        (Z.ι (𝟙_ C) (𝟙_ C) ≫ Z.functor.map f) ≫ Z.centerAction (𝟙_ (Center C)) = f := fun f => by
    have h₁ : ∀ (A : C) (u : 𝟙_ C ⟶ A), (ρ_ (𝟙_ C)).inv ≫
        ((λ_ (𝟙_ C)).inv ≫ u ▷ 𝟙_ C) ▷ 𝟙_ C ≫ (A ◁ f) ▷ 𝟙_ C =
        f ≫ (ρ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ≫ u ▷ 𝟙_ C) ▷ 𝟙_ C := fun A u => by
      rw [← comp_whiskerRight, Category.assoc, ← whisker_exchange,
        ← leftUnitor_inv_naturality_assoc, comp_whiskerRight, rightUnitor_inv_naturality_assoc]
    refine (congrArg (fun t => (ρ_ (𝟙_ C)).inv ≫
      ((λ_ (𝟙_ C)).inv ≫ (rightDualUnitIso C).inv ▷ 𝟙_ C) ▷ 𝟙_ C ≫
        t ≫ Z.centerAction (𝟙_ (Center C))) (ι_naturality Z f (𝟙_ C))).trans ?_
    have h₂ := CenterActionSanity.centerAction_unit_leg Z (𝟙_ (Center C))
    refine Eq.trans ?_ ((congrArg (f ≫ ·) h₂).trans (Category.comp_id f))
    have e := congrArg (· ≫ Z.ι (𝟙_ C) (𝟙_ C) ≫ Z.centerAction (𝟙_ (Center C)))
      (h₁ _ (rightDualUnitIso C).inv)
    erw [Category.assoc]
    simp only [Category.assoc] at e
    exact e
  rw [← key f, ← key g]
  rw [h]

open GroupAlgebraExample Hopf

attribute [local instance] GroupAlgebraExample.rigid

/-- For the representations of the group of order two the zero endomorphism of the unit and the
identity have different images. -/
theorem map_zero_ne_map_id (Z : Centralizer R) :
    Z.functor.map (Quiver.Hom.mop 0 : 𝟙_ R ⟶ 𝟙_ R) ≠ Z.functor.map (𝟙 (𝟙_ R)) := fun h =>
  absurd (congrArg (fun f : 𝟙_ R ⟶ 𝟙_ R => FDRep.underlyingMap f.unmop (1 : ℚ))
    (map_end_unit_injective Z _ _ h)) (fun e : (0 : ℚ) = 1 => zero_ne_one e)

/-- For the representations of the group of order two `Z(V)` has twice the dimension of `V`: it is
the sum of `∨X ⊗ V ⊗ X` over the two simple objects `X`, which are lines. -/
theorem finrank_obj (Z : Centralizer R) (V : R) :
    Module.finrank ℚ (Z.functor.obj V).unmop.V = 2 * Module.finrank ℚ V.unmop.V :=
  finrank_coend Z V

/-- The representations have a centralizer, so its functor separates zero from the identity. -/
theorem exists_map_zero_ne_map_id :
    ∃ Z : Centralizer R,
      Z.functor.map (Quiver.Hom.mop 0 : 𝟙_ R ⟶ 𝟙_ R) ≠ Z.functor.map (𝟙 (𝟙_ R)) :=
  ⟨sample, map_zero_ne_map_id sample⟩

end Unit

section Periodic

/-- Every centralizer of the periodic maps has the least even translation above `v` as coend. -/
theorem obj_eq_bound (Z : Centralizer PeriodicMap) (v : PeriodicMap) :
    Z.functor.obj v = v.bound := by
  have e := (Z.isColimit v).coconePointUniqueUpToIso (PeriodicMap.centralizer.isColimit v)
  exact PeriodicMap.ext (le_antisymm e.hom.down.1 e.inv.down.1)
    (le_antisymm e.hom.down.2 e.inv.down.2)

/-- The coend of the unit is the unit, that of the translation by one is the translation by
two. -/
theorem obj_shift_one (Z : Centralizer PeriodicMap) :
    Z.functor.obj (shift 1) = shift 2 ∧ Z.functor.obj (𝟙_ PeriodicMap) = 𝟙_ PeriodicMap := by
  rw [obj_eq_bound, obj_eq_bound]
  exact ⟨by decide, by decide⟩

/-- The coend is not the coend of the unit tensored with the object, on either side. -/
theorem obj_ne_tensor_unit (Z : Centralizer PeriodicMap) :
    Z.functor.obj (shift 1) ≠ Z.functor.obj (𝟙_ PeriodicMap) ⊗ shift 1 ∧
      Z.functor.obj (shift 1) ≠ shift 1 ⊗ Z.functor.obj (𝟙_ PeriodicMap) := by
  obtain ⟨h₁, h₂⟩ := obj_shift_one Z
  rw [h₁, h₂]
  exact ⟨by decide, by decide⟩

/-- The periodic maps have a centralizer: its functor sends the translation by one to the
translation by two and differs from both tensor products with its value at the unit. -/
theorem exists_obj_shift_one :
    ∃ Z : Centralizer PeriodicMap, Z.functor.obj (shift 1) = shift 2 ∧
      Z.functor.obj (shift 1) ≠ Z.functor.obj (𝟙_ PeriodicMap) ⊗ shift 1 ∧
        Z.functor.obj (shift 1) ≠ shift 1 ⊗ Z.functor.obj (𝟙_ PeriodicMap) :=
  ⟨PeriodicMap.centralizer, (obj_shift_one PeriodicMap.centralizer).1,
    obj_ne_tensor_unit PeriodicMap.centralizer⟩

end Periodic

end CategoryTheory.CentralizerFunctorSanity

end
