/-
Right module categories given by their associativity constraints alone.
-/
import Canon.Lemmas.Checks.ModuleCategory
import Canon.Lemmas.TensorCat.ActionAdjunctionRight
import Canon.TensorCat.RightModuleCategory

/-!
# Right module categories given by their associativity constraints alone

For Etingof, Gelaki, Nikshych and Ostrik a right module category over a multitensor category `C` is
a locally finite abelian category `M` with a product `M × C ⟶ M`, bilinear on morphisms and exact
in `C`, and with an associativity constraint that satisfies the pentagon law, on which the unit
object acts by an autoequivalence (Definitions 7.1.1 and 7.3.1).  A unit constraint is not needed.

* `Checks.RightModules.action`: the right action, in the sense of Mathlib, of such a product.
* `Checks.RightModules.isRightModuleCategory_action_iff`: `TensorCat.IsRightModuleCategory` is the
  notion of the source.
* `Checks.RightModules.isRightModuleCategory_iff_functor`: Proposition 7.3.3, right module
  categories over a multitensor category as exact functors to left exact endofunctors.
-/

universe w v₁ u₁ v₂ u₂

namespace Checks.RightModules

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite MonoidalRightAction
  TensorCat

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]

section Action

variable {T : C ⥤ M ⥤ M} [(T.obj (𝟙_ C)).IsEquivalence]
  (n : ∀ (N : M) (X Y : C), (T.obj (X ⊗ Y)).obj N ≅ (T.obj Y).obj ((T.obj X).obj N))
  (natural : ∀ {N N' : M} {X X' Y Y' : C} (h : N ⟶ N') (f : X ⟶ X') (g : Y ⟶ Y'),
    (T.map (f ⊗ₘ g)).app N ≫ (T.obj (X' ⊗ Y')).map h ≫ (n N' X' Y').hom =
      (n N X Y).hom ≫ (T.map g).app _ ≫ (T.obj Y').map ((T.map f).app N ≫ (T.obj X').map h))
  (pentagon : ∀ (N : M) (X Y Z : C),
    (T.map (α_ X Y Z).hom).app N ≫ (n N X (Y ⊗ Z)).hom ≫ (n _ Y Z).hom =
      (n N (X ⊗ Y) Z).hom ≫ (T.obj Z).map (n N X Y).hom)

/-- The right action of a monoidal category, in the sense of Mathlib, with a given product and
associativity constraint, for which the unit object acts by an autoequivalence. -/
@[instance_reducible]
noncomputable def action : MonoidalRightAction C M :=
  have : ((unmopFunctor C ⋙ T).obj (𝟙_ Cᴹᵒᵖ)).IsEquivalence :=
    inferInstanceAs (T.obj (𝟙_ C)).IsEquivalence
  letI : MonoidalLeftAction Cᴹᵒᵖ M :=
    ModuleCategory.action (T := unmopFunctor C ⋙ T) (fun X Y N ↦ n N (unmop Y) (unmop X))
      (fun f g h ↦ natural h g.unmop f.unmop) fun X Y Z N ↦ by
        have h := (T.map (α_ (unmop Z) (unmop Y) (unmop X)).inv).app N ≫= pentagon N _ _ _
        rw [← Category.assoc, ← NatTrans.comp_app, ← T.map_comp, Iso.inv_hom_id, T.map_id,
          NatTrans.id_app, Category.id_comp] at h
        exact h.symm
  rightActionOfMonoidalOppositeLeftAction C M

/-- **Right module categories** are the locally finite categories with a product, bilinear and exact
in the acting category, and an associativity constraint with the pentagon law, on which the unit
object acts by an autoequivalence. -/
theorem isRightModuleCategory_action_iff (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [Preadditive M] [Linear k M] :
    letI := action n natural pentagon
    IsRightModuleCategory k C M ↔ IsLocallyFinite k M ∧
      (∀ X, (T.obj X).Additive ∧ (T.obj X).Linear k) ∧
      ∀ N, (T.flip.obj N).Additive ∧ (T.flip.obj N).Linear k ∧
        PreservesFiniteLimits (T.flip.obj N) ∧ PreservesFiniteColimits (T.flip.obj N) := by
  let _ := action n natural pentagon
  constructor
  · intro h
    exact ⟨h.toIsLocallyFinite,
      fun X ↦ ⟨⟨h.add_actionHomLeft _ _ X⟩, ⟨fun f r ↦ h.smul_actionHomLeft r f X⟩⟩,
      fun N ↦ ⟨⟨h.actionHomRight_add N _ _⟩, ⟨fun f r ↦ h.actionHomRight_smul r N f⟩,
        h.preservesFiniteLimits_actionLeft N, h.preservesFiniteColimits_actionLeft N⟩⟩
  · rintro ⟨h, hX, hN⟩
    exact { h with
      add_actionHomLeft _ _ X := (hX X).1.map_add
      smul_actionHomLeft r _ _ f X := (hX X).2.map_smul f r
      actionHomRight_add N _ _ _ _ := (hN N).1.map_add
      actionHomRight_smul r N _ _ f := (hN N).2.1.map_smul f r
      preservesFiniteLimits_actionLeft N := (hN N).2.2.1
      preservesFiniteColimits_actionLeft N := (hN N).2.2.2 }

end Action

/-- **Module categories are exact functors to endofunctors.**  A locally finite category on which a
multitensor category acts is a right module category exactly when the action, as a functor to
endofunctors, is linear and exact and has linear and left exact values. -/
theorem isRightModuleCategory_iff_functor (k : Type w) [Field k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsMultitensor k C] [Preadditive M] [Linear k M]
    [MonoidalRightAction C M] [IsLocallyFinite k M] :
    IsRightModuleCategory k C M ↔
      (∀ X : C, (actionRight M X).Additive ∧ (actionRight M X).Linear k ∧
        PreservesFiniteLimits (actionRight M X)) ∧
      (curriedAction C M).Additive ∧ (curriedAction C M).Linear k ∧
      PreservesFiniteLimits (curriedAction C M) ∧ PreservesFiniteColimits (curriedAction C M) := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
  constructor
  · intro h
    obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
    refine ⟨fun X ↦ ⟨⟨h.add_actionHomLeft _ _ X⟩, ⟨fun f r ↦ h.smul_actionHomLeft r f X⟩, ?_⟩,
      ⟨fun {_ _ f g} ↦ ?_⟩, ⟨fun f r ↦ ?_⟩,
      ⟨fun J _ _ ↦ preservesLimitsOfShape_of_evaluation _ J fun N ↦
        (h.preservesFiniteLimits_actionLeft N).preservesFiniteLimits J⟩,
      ⟨fun J _ _ ↦ preservesColimitsOfShape_of_evaluation _ J fun N ↦
        (h.preservesFiniteColimits_actionLeft N).preservesFiniteColimits J⟩⟩
    · have := (actionRightAdjunction M (ᘁX) X).rightAdjoint_preservesLimits
      infer_instance
    · ext N
      exact h.actionHomRight_add N f g
    · ext N
      exact h.actionHomRight_smul r N f
  · rintro ⟨hX, h₁, h₂, h₃, h₄⟩
    exact { ‹IsLocallyFinite k M› with
      add_actionHomLeft _ _ X := (hX X).1.map_add
      smul_actionHomLeft r _ _ f X := (hX X).2.1.map_smul f r
      actionHomRight_add N _ _ f g := congr(($(h₁.map_add (f := f) (g := g))).app N)
      actionHomRight_smul r N _ _ f := congr(($(h₂.map_smul f r)).app N)
      preservesFiniteLimits_actionLeft N := ⟨fun J _ _ ↦ inferInstanceAs
        (PreservesLimitsOfShape J (curriedAction C M ⋙ (evaluation M M).obj N))⟩
      preservesFiniteColimits_actionLeft N := ⟨fun J _ _ ↦ inferInstanceAs
        (PreservesColimitsOfShape J (curriedAction C M ⋙ (evaluation M M).obj N))⟩ }

end Checks.RightModules
