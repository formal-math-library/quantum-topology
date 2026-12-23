/-
Modules over the monad of conjugation coends are half-braidings.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.Monad
import Canon.Lemmas.Center.InductionCoend
import Mathlib.CategoryTheory.Monad.Algebra

/-!
# Modules over the monad of conjugation coends

An action `r : T M ⟶ M` of the monad of a choice of conjugation coends gives a family
`u Z ≫ Z ◁ r : M ⊗ Z ⟶ Z ⊗ M`, and conversely a half-braiding of `M` induces an action. In a
category with left duals these constructions are inverse to each other, and a morphism commutes
with two actions if and only if it commutes with the two half-braidings.

* `CentralMonad.braidingOfAction`, `CentralMonad.halfBraidingOfAction`: from actions.
* `CentralMonad.actionOfBraiding`: from half-braidings.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : ∀ V : C, ConjCoend V)
variable {M N : C}

/-- The family `M ⊗ Z ⟶ Z ⊗ M` of a morphism `r : T M ⟶ M`. -/
def braidingOfAction (r : (K M).T ⟶ M) (Z : C) : M ⊗ Z ⟶ Z ⊗ M :=
  (K M).u Z ≫ Z ◁ r

/-- The family of an action is natural. -/
theorem braidingOfAction_naturality (r : (K M).T ⟶ M) {Z Z' : C} (f : Z ⟶ Z') :
    M ◁ f ≫ braidingOfAction K r Z' = braidingOfAction K r Z ≫ f ▷ M := by
  dsimp only [braidingOfAction]
  rw [(K M).u_natural_assoc, ← whisker_exchange, Category.assoc]

/-- The family of a unital action is trivial at the unit object. -/
theorem braidingOfAction_unit (r : (K M).T ⟶ M) (h₁ : (K M).ι ≫ r = 𝟙 M) :
    braidingOfAction K r (𝟙_ C) = (ρ_ M).hom ≫ (λ_ M).inv := by
  dsimp only [braidingOfAction]
  calc
    _ = (ρ_ M).hom ≫ ((K M).ι ≫ r) ≫ (λ_ M).inv := by
      dsimp only [ConjCoend.ι]; monoidal
    _ = _ := by rw [h₁, Category.id_comp]

/-- The family of an associative action is multiplicative. -/
theorem braidingOfAction_monoidal (r : (K M).T ⟶ M)
    (h₂ : map K r ≫ r = mu K M ≫ r) (Z U : C) :
    braidingOfAction K r (Z ⊗ U) = (α_ _ _ _).inv ≫ braidingOfAction K r Z ▷ U ≫ (α_ _ _ _).hom ≫
      Z ◁ braidingOfAction K r U ≫ (α_ _ _ _).inv := by
  dsimp only [braidingOfAction]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (K M).u Z ▷ U ⊗≫ Z ◁ (r ▷ U ≫ (K M).u U) ⊗≫ Z ◁ U ◁ r ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (K M).u Z ▷ U ⊗≫ Z ◁ ((K (K M).T).u U ≫ U ◁ map K r) ⊗≫ Z ◁ U ◁ r ⊗≫ 𝟙 _ := by
      rw [u_map]
    _ = 𝟙 _ ⊗≫ (K M).u Z ▷ U ⊗≫ Z ◁ ((K (K M).T).u U ≫ U ◁ (map K r ≫ r)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((K M).u Z ▷ U ≫ (α_ Z (K M).T U).hom ≫
          Z ◁ ((K (K M).T).u U ≫ U ◁ mu K M)) ⊗≫ Z ◁ U ◁ r ⊗≫ 𝟙 _ := by
      rw [h₂]; monoidal
    _ = _ := by
      rw [u_u_mu]; monoidal

/-- The lax half-braiding of an action. -/
@[simps]
def laxHalfBraidingOfAction (r : (K M).T ⟶ M) (h₁ : (K M).ι ≫ r = 𝟙 M)
    (h₂ : map K r ≫ r = mu K M ≫ r) : LaxHalfBraiding M where
  β := braidingOfAction K r
  monoidal := braidingOfAction_monoidal K r h₂
  naturality := braidingOfAction_naturality K r
  unit := braidingOfAction_unit K r h₁

/-- The morphism `T M ⟶ M` of a half-braiding. -/
noncomputable def actionOfBraiding (b : HalfBraiding M) : (K M).T ⟶ M :=
  (K M).desc₀ (fun Z => (b.β Z).hom) fun f => b.naturality f

/-- The family of the action of a half-braiding is the half-braiding. -/
@[reassoc]
theorem u_actionOfBraiding (b : HalfBraiding M) (Z : C) :
    (K M).u Z ≫ Z ◁ actionOfBraiding K b = (b.β Z).hom :=
  (K M).u_desc₀ _ (fun f => b.naturality f) Z

/-- The action of a half-braiding is unital. -/
theorem ι_actionOfBraiding (b : HalfBraiding M) : (K M).ι ≫ actionOfBraiding K b = 𝟙 M := by
  dsimp only [ConjCoend.ι]
  calc
    _ = (ρ_ M).inv ≫ ((K M).u (𝟙_ C) ≫ 𝟙_ C ◁ actionOfBraiding K b) ≫ (λ_ M).hom := by
      monoidal
    _ = _ := by
      rw [u_actionOfBraiding, b.β_unit_hom]; monoidal

/-- The action of a half-braiding intertwines the half-braidings of `T M` and of `M`. -/
theorem actionOfBraiding_β (b : HalfBraiding M) (U : C) :
    actionOfBraiding K b ▷ U ≫ (b.β U).hom = (K M).β U ≫ U ◁ actionOfBraiding K b := by
  apply (K M).hom_ext
  intro Z
  calc
    _ = 𝟙 _ ⊗≫ ((K M).u Z ≫ Z ◁ actionOfBraiding K b) ▷ U ⊗≫ Z ◁ (b.β U).hom := by
      monoidal
    _ = 𝟙 _ ⊗≫ (b.β (Z ⊗ U)).hom ⊗≫ 𝟙 _ := by
      rw [u_actionOfBraiding, b.monoidal]; monoidal
    _ = 𝟙 _ ⊗≫ ((α_ M Z U).hom ≫ (K M).u (Z ⊗ U) ≫ (α_ Z U (K M).T).hom) ⊗≫
          Z ◁ U ◁ actionOfBraiding K b := by
      rw [← u_actionOfBraiding K b (Z ⊗ U)]; monoidal
    _ = 𝟙 _ ⊗≫ ((K M).u Z ▷ U ≫ (α_ Z (K M).T U).hom ≫ Z ◁ (K M).β U) ⊗≫
          Z ◁ U ◁ actionOfBraiding K b := by
      rw [(K M).u_β]
    _ = _ := by
      monoidal

/-- The action of a half-braiding is associative. -/
theorem actionOfBraiding_assoc (b : HalfBraiding M) :
    mu K M ≫ actionOfBraiding K b =
      map K (actionOfBraiding K b) ≫ actionOfBraiding K b := by
  apply (K (K M).T).hom_ext₀
  intro U
  rw [MonoidalCategory.whiskerLeft_comp, u_mu_assoc, MonoidalCategory.whiskerLeft_comp,
    u_map_assoc, u_actionOfBraiding, actionOfBraiding_β]

/-- A morphism commutes with two actions if and only if it commutes with their families. -/
theorem map_comp_action_iff (r : (K M).T ⟶ M) (s : (K N).T ⟶ N) (f : M ⟶ N) :
    map K f ≫ s = r ≫ f ↔
      ∀ Z, f ▷ Z ≫ braidingOfAction K s Z = braidingOfAction K r Z ≫ Z ◁ f := by
  dsimp only [braidingOfAction]
  refine ⟨fun h Z => ?_, fun h => (K M).hom_ext₀ _ _ fun Z => ?_⟩
  · rw [← u_map_assoc, ← MonoidalCategory.whiskerLeft_comp, h, Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
  · rw [MonoidalCategory.whiskerLeft_comp, u_map_assoc, MonoidalCategory.whiskerLeft_comp, h,
      Category.assoc]

/-- A morphism commutes with two half-braidings if and only if it commutes with their actions. -/
theorem map_comp_actionOfBraiding_iff (b : HalfBraiding M) (c : HalfBraiding N) (f : M ⟶ N) :
    map K f ≫ actionOfBraiding K c = actionOfBraiding K b ≫ f ↔
      ∀ Z, f ▷ Z ≫ (c.β Z).hom = (b.β Z).hom ≫ Z ◁ f := by
  simp only [map_comp_action_iff, braidingOfAction, u_actionOfBraiding]

/-- An action is the action of its family. -/
theorem actionOfBraiding_eq {b : HalfBraiding M} {r : (K M).T ⟶ M}
    (h : ∀ Z, (K M).u Z ≫ Z ◁ r = (b.β Z).hom) : actionOfBraiding K b = r :=
  (K M).hom_ext₀ _ _ fun Z => (u_actionOfBraiding K b Z).trans (h Z).symm

/-- The underlying morphism of an equality of objects of the centre with equal underlying
objects. -/
theorem center_eqToHom_f {X Y : Center C} (h : X = Y) :
    (eqToHom h).f = eqToHom (congrArg Sigma.fst h) := by
  subst h
  rfl

section LeftRigid

variable [LeftRigidCategory C]

/-- The half-braiding of an action, in a category with left duals. -/
def halfBraidingOfAction (r : (K M).T ⟶ M) (h₁ : (K M).ι ≫ r = 𝟙 M)
    (h₂ : map K r ≫ r = mu K M ≫ r) : HalfBraiding M :=
  (laxHalfBraidingOfAction K r h₁ h₂).toHalfBraiding

end LeftRigid

end CategoryTheory.CentralMonad
