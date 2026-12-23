/-
A module category without a module trace.
-/
import Canon.TensorCat.ModuleCategory
import Canon.TensorCat.ModuleTrace
import Canon.Lemmas.TensorCat.ModuleTraceModels
import Canon.Lemmas.TensorCat.VecFusion

/-!
# Vector spaces over the signs

The pointed category of the signs acts on every rational linear category by forgetting the label.
The odd object has dimension `-1` and acts as the identity, so on vector spaces a module trace
would vanish.

* `DefectTQFT.ForgetfulModuleCategory.scalarAction`: this action, bilinear.
* `DefectTQFT.ForgetfulModuleCategory.action`: this action on vector spaces.
* `DefectTQFT.ForgetfulModuleCategory.isEmpty_moduleTrace`: it has no module trace.
-/

namespace DefectTQFT.ForgetfulModuleCategory

universe v u

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat ModuleTraceModels

/-- The action on a linear category by forgetting the label. -/
@[instance_reducible]
noncomputable def scalarAction (M : Type u) [Category.{v} M] [Preadditive M] [Linear ℚ M] :
    MonoidalLeftAction Signs M where
  actionObj _ m := m
  actionHom f g := f.1 • g
  actionHomLeft f m := f.1 • 𝟙 m
  actionHomRight _ _ _ g := g
  actionAssocIso _ _ m := Iso.refl m
  actionUnitIso m := Iso.refl m
  actionHom_def f g := by simp
  actionHom_comp f₁ f₂ g₁ g₂ := by simp [smul_smul, mul_comm]
  id_actionHomLeft _ _ := by simp
  actionHomRight_id _ _ := by simp
  actionAssocIso_hom_naturality f g h := by simp [smul_smul]
  actionUnitIso_hom_naturality f := by simp
  whiskerLeft_actionHomLeft _ f m := by simp
  whiskerRight_actionHomLeft f _ m := by simp
  associator_actionHom _ _ _ m := by simp
  leftUnitor_actionHom _ m := by simp
  rightUnitor_actionHom _ m := by simp

/-- The action is bilinear. -/
theorem scalarAction_linear (M : Type u) [Category.{v} M] [Preadditive M] [Linear ℚ M] :
    letI := scalarAction M
    ActionLinear ℚ Signs M :=
  letI := scalarAction M
  { add_actionHomLeft := fun f g m => by
      change (f + g).1 • 𝟙 m = f.1 • 𝟙 m + g.1 • 𝟙 m
      simp [add_smul]
    actionHomRight_add := fun _ _ _ _ _ => rfl
    smul_actionHomLeft := fun r _ _ f m => by
      change (r • f).1 • 𝟙 m = r • f.1 • 𝟙 m
      simp [smul_smul]
    actionHomRight_smul := fun _ _ _ _ _ => rfl }

/-- The action on vector spaces by forgetting the label. -/
noncomputable abbrev action : MonoidalLeftAction Signs (FGModuleCat.{0} ℚ) :=
  scalarAction (FGModuleCat.{0} ℚ)

attribute [local instance] action

/-- Its bilinearity. -/
theorem actionLinear : ActionLinear ℚ Signs (FGModuleCat.{0} ℚ) :=
  scalarAction_linear _

/-- Vector spaces with this action have no module trace. -/
theorem isEmpty_moduleTrace :
    IsEmpty (ModuleTrace ℚ Signs (FGModuleCat.{0} ℚ)) := by
  refine ⟨fun Θ => ?_⟩
  have h : ∀ (m : FGModuleCat.{0} ℚ) (g : m ⟶ m), Θ.tr m g = 0 := fun m g => by
    have h1 : Θ.tr m g = Θ.tr m (actionPartialTrace (X := odd) g) := Θ.tr_action odd m g
    have h2 : actionPartialTrace (X := odd) g = -g := by
      change 𝟙 m ≫ ((η_ (oddᘁ : Signs) ((oddᘁ : Signs)ᘁ : Signs) ≫ (oddᘁ : Signs) ◁
          (PivotalCategoryB.pivotalIso odd).inv).1 • 𝟙 m) ≫ 𝟙 m ≫ g ≫ 𝟙 m ≫
          ((ε_ odd (oddᘁ : Signs)).1 • 𝟙 m) ≫ 𝟙 m = -g
      simp [PivotalCategoryB.pivotalIso, signChar]
    rw [h2, map_neg] at h1
    linarith
  refine one_ne_zero (α := ℚ) (congrArg (fun f => f.hom.hom (1 : ℚ))
    (Θ.nondegenerate (𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) fun g => ?_))
  rw [Category.id_comp]
  exact h _ g

end DefectTQFT.ForgetfulModuleCategory
