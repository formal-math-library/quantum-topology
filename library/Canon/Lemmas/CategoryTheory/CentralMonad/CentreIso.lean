/-
Tensor products, unit and braiding of the centre in terms of modules over the central monad.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.Modules

/-!
# The monoidal and braided structure of the centre on modules

The defining equations of the comonoidal structure `Z₂`, `Z₀` and of `R` of the central monad,
written for the families `u Z : V ⊗ Z ⟶ Z ⊗ T V`, are taken as hypotheses, so that the results
apply to every morphism with these properties.

* `CentralMonad.actionOfBraiding_tensor`: the action of a tensor product of half-braidings is
  `Z₂` followed by the tensor product of the actions.
* `CentralMonad.actionOfBraiding_unit`: the action of the unit of the centre is `Z₀`.
* `CentralMonad.tauHom`, `CentralMonad.tauHom_eq`: the morphism `(s ⊗ r) ∘ R` is the half-braiding.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory.CentralMonad

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (K : ∀ V : C, ConjCoend V)
variable {M N : C}

/-- The family defining `Z₂`: two universal families passed one after the other. -/
def comulFamily (V W Z : C) : (V ⊗ W) ⊗ Z ⟶ Z ⊗ ((K V).T ⊗ (K W).T) :=
  (α_ V W Z).hom ≫ V ◁ (K W).u Z ≫ (α_ V Z (K W).T).inv ≫ (K V).u Z ▷ (K W).T ≫
    (α_ Z (K V).T (K W).T).hom

/-- The family `comulFamily` followed by two morphisms, as a composite of the two families. -/
theorem comulFamily_comp (r : (K M).T ⟶ M) (s : (K N).T ⟶ N) (Z : C) :
    comulFamily K M N Z ≫ Z ◁ (r ⊗ₘ s) = (α_ M N Z).hom ≫ M ◁ braidingOfAction K s Z ≫
      (α_ M Z N).inv ≫ braidingOfAction K r Z ▷ N ≫ (α_ Z M N).hom := by
  dsimp only [comulFamily, braidingOfAction]
  rw [MonoidalCategory.tensorHom_def']
  calc
    _ = 𝟙 _ ⊗≫ M ◁ (K N).u Z ⊗≫
          ((K M).u Z ▷ (K N).T ≫ (Z ⊗ (K M).T) ◁ s) ⊗≫ Z ◁ r ▷ N ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

/-- The action of a tensor product of half-braidings is `Z₂` followed by the tensor product of
the actions. -/
theorem actionOfBraiding_tensor (X Y : Center C)
    (z : (K (X.1 ⊗ Y.1)).T ⟶ (K X.1).T ⊗ (K Y.1).T)
    (hz : ∀ Z, (K (X.1 ⊗ Y.1)).u Z ≫ Z ◁ z = comulFamily K X.1 Y.1 Z) :
    actionOfBraiding K (X ⊗ Y).2 = z ≫ (actionOfBraiding K X.2 ⊗ₘ actionOfBraiding K Y.2) := by
  refine (K (X.1 ⊗ Y.1)).hom_ext₀ (W := X.1 ⊗ Y.1) _ _ fun Z => ?_
  refine (u_actionOfBraiding K (X ⊗ Y).2 Z).trans ?_
  rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, hz, comulFamily_comp]
  simp only [braidingOfAction, u_actionOfBraiding]
  rfl

/-- The action of the unit of the centre is `Z₀`. -/
theorem actionOfBraiding_unit (z : (K (𝟙_ C)).T ⟶ 𝟙_ C)
    (hz : ∀ Z, (K (𝟙_ C)).u Z ≫ Z ◁ z = (λ_ Z).hom ≫ (ρ_ Z).inv) :
    actionOfBraiding K (𝟙_ (Center C)).2 = z :=
  actionOfBraiding_eq K fun Z => hz Z

/-- The morphism `M ⊗ N ⟶ N ⊗ M` of two actions given by `R = (ι ⊗ 𝟙) ∘ u` followed by the
actions. -/
def tauHom (r : (K M).T ⟶ M) (s : (K N).T ⟶ N) : M ⊗ N ⟶ N ⊗ M :=
  ((K M).u N ≫ (K N).ι ▷ (K M).T) ≫ (s ⊗ₘ r)

/-- For a unital action on the second factor `tauHom` is the family of the first action. -/
theorem tauHom_eq (r : (K M).T ⟶ M) (s : (K N).T ⟶ N) (hs : (K N).ι ≫ s = 𝟙 N) :
    tauHom K r s = braidingOfAction K r N := by
  rw [tauHom, braidingOfAction, MonoidalCategory.tensorHom_def, Category.assoc,
    ← comp_whiskerRight_assoc, hs, id_whiskerRight, Category.id_comp]

/-- The braiding of the centre is the morphism `(s ⊗ r) ∘ R` of the corresponding actions. -/
theorem braiding_hom_f_eq_tauHom (X Y : Center C) :
    (β_ X Y).hom.f = tauHom K (actionOfBraiding K X.2) (actionOfBraiding K Y.2) := by
  rw [tauHom_eq K _ _ (ι_actionOfBraiding K Y.2), braidingOfAction, u_actionOfBraiding]
  rfl

end CategoryTheory.CentralMonad
