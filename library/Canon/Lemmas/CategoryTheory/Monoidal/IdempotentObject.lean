import Canon.AlgebraicTopology.Quasicategory.Presentable.Localization
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Retract

/-!
# Idempotent objects of monoidal categories

An idempotent object `e : 𝟙 ⟶ E` of a monoidal category makes `X ↦ E ⊗ X` a localization. An
object `X` is local when `e ▷ X` is invertible. Local objects are the retracts of the objects
`E ⊗ Y`, and maps out of `E ⊗ X` into a local object are the maps out of `X`.

The object `E` has exactly one monoid structure with unit `e`, commutative in a braided category.
An object has an action of this monoid exactly when it is local, the action is then unique, and
every map between local objects commutes with it. This is the statement on homotopy categories
of Lurie's Propositions 4.8.2.4, 4.8.2.9 and 4.8.2.10 (*Higher algebra*).

## Main results

* `CategoryTheory.MonoidalCategory.IsIdempotentObject.isIso_whiskerRight_tensor`.
* `CategoryTheory.MonoidalCategory.isIso_whiskerRight_iff_exists_retract`.
* `CategoryTheory.MonoidalCategory.IsIdempotentObject.bijective_comp_whiskerRight`.
* `CategoryTheory.MonoidalCategory.IsIdempotentObject.existsUnique_monObj`.
* `CategoryTheory.MonoidalCategory.IsIdempotentObject.nonempty_modObj_iff`.
* `CategoryTheory.MonoidalCategory.IsIdempotentObject.isModHom`.
-/

universe v u

open CategoryTheory MonObj

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {E : C} {e : 𝟙_ C ⟶ E}

/-- Objects tensored with an idempotent object on the left are local. -/
theorem IsIdempotentObject.isIso_whiskerRight_tensor (he : IsIdempotentObject e) (Y : C) :
    IsIso (e ▷ (E ⊗ Y)) := by
  have := he.1
  rw [whiskerRight_tensor]
  infer_instance

/-- Tensoring with an idempotent object inverts the unit of the localization. -/
theorem IsIdempotentObject.isIso_whiskerLeft_whiskerRight (he : IsIdempotentObject e) (X : C) :
    IsIso (E ◁ (e ▷ X)) := by
  have := he.2
  have h : E ◁ (e ▷ X) = (α_ E (𝟙_ C) X).inv ≫ ((E ◁ e) ▷ X) ≫ (α_ E E X).hom := by simp
  rw [h]
  infer_instance

/-- A retract of a local object is local. -/
theorem isIso_whiskerRight_of_retract {X Z : C} (r : Retract X Z) (h : IsIso (e ▷ Z)) :
    IsIso (e ▷ X) := by
  refine ⟨E ◁ r.i ≫ inv (e ▷ Z) ≫ 𝟙_ C ◁ r.r, ?_, ?_⟩
  · rw [← whisker_exchange_assoc, IsIso.hom_inv_id_assoc, ← whiskerLeft_comp, r.retract,
      whiskerLeft_id]
  · rw [Category.assoc, Category.assoc, whisker_exchange, IsIso.inv_hom_id_assoc,
      ← whiskerLeft_comp, r.retract, whiskerLeft_id]

/-- For an idempotent object, the local objects are the retracts of objects tensored with it. -/
theorem isIso_whiskerRight_iff_exists_retract (he : IsIdempotentObject e) (X : C) :
    IsIso (e ▷ X) ↔ ∃ Y, Nonempty (Retract X (E ⊗ Y)) :=
  ⟨fun _ => ⟨X, ⟨Retract.ofIso ((λ_ X).symm ≪≫ asIso (e ▷ X))⟩⟩,
    fun ⟨Y, ⟨r⟩⟩ => isIso_whiskerRight_of_retract r (he.isIso_whiskerRight_tensor Y)⟩

/-- Composition with the unit of the localization is a bijection from the maps out of `E ⊗ X` to
the maps out of `X`, for maps into a local object. -/
theorem IsIdempotentObject.bijective_comp_whiskerRight (he : IsIdempotentObject e) (X Y : C)
    [IsIso (e ▷ Y)] :
    Function.Bijective fun f : E ⊗ X ⟶ Y => (λ_ X).inv ≫ e ▷ X ≫ f := by
  have := he.isIso_whiskerLeft_whiskerRight X
  have := he.isIso_whiskerRight_tensor X
  refine ⟨fun f g h => ?_, fun g => ⟨E ◁ g ≫ inv (e ▷ Y) ≫ (λ_ Y).hom, ?_⟩⟩
  · have hfg : E ◁ f = E ◁ g := by
      rw [← cancel_epi (E ◁ (e ▷ X)), ← whiskerLeft_comp, ← whiskerLeft_comp]
      exact congrArg _ ((cancel_epi (λ_ X).inv).1 h)
    have key : ∀ k : E ⊗ X ⟶ Y,
        (λ_ (E ⊗ X)).inv ≫ e ▷ (E ⊗ X) ≫ E ◁ k = k ≫ (λ_ Y).inv ≫ e ▷ Y := fun k => by
      rw [← whisker_exchange, leftUnitor_inv_naturality_assoc]
    have := key f
    rw [hfg, key g] at this
    exact ((cancel_mono ((λ_ Y).inv ≫ e ▷ Y)).1 this.symm)
  · simp [← whisker_exchange_assoc]

/-- The two units `E ⟶ E ⊗ E` of an idempotent object agree. -/
theorem IsIdempotentObject.rightUnitor_inv_whiskerLeft (he : IsIdempotentObject e) :
    (ρ_ E).inv ≫ E ◁ e = (λ_ E).inv ≫ e ▷ E := by
  have := he.isIso_whiskerRight_tensor E
  rw [← cancel_epi (ρ_ E).hom]
  refine (he.bijective_comp_whiskerRight (𝟙_ C) (E ⊗ E)).1 ?_
  simp only [Iso.hom_inv_id_assoc, rightUnitor_naturality_assoc]
  rw [← whisker_exchange, leftUnitor_inv_naturality_assoc, unitors_inv_equal]
  simp

/-- An action that restricts to the left unitor along `e` is associative. -/
theorem IsIdempotentObject.mul_smul (he : IsIdempotentObject e) {X : C} (m : E ⊗ E ⟶ E)
    (a : E ⊗ X ⟶ X) (hm : e ▷ E ≫ m = (λ_ E).hom) (ha : e ▷ X ≫ a = (λ_ X).hom) :
    m ▷ X ≫ a = (α_ E E X).hom ≫ E ◁ a ≫ a := by
  have := he.1
  rw [← cancel_epi ((e ▷ E) ▷ X), ← comp_whiskerRight_assoc, hm, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, ha, leftUnitor_naturality]
  simp

/-- An idempotent object has exactly one monoid structure with unit `e`. -/
theorem IsIdempotentObject.existsUnique_monObj (he : IsIdempotentObject e) :
    ∃! h : MonObj E, h.one = e := by
  have := he.1
  let m : E ⊗ E ⟶ E := inv (e ▷ E) ≫ (λ_ E).hom
  have hm : e ▷ E ≫ m = (λ_ E).hom := IsIso.hom_inv_id_assoc _ _
  refine ⟨{ one := e, mul := m, one_mul := hm, mul_one := ?_,
            mul_assoc := he.mul_smul m m hm hm }, rfl, fun h h' => ?_⟩
  · rw [← cancel_epi (ρ_ E).inv, reassoc_of% he.rightUnitor_inv_whiskerLeft, hm]
    simp
  · refine MonObj.ext _ _ ((cancel_epi (e ▷ E)).1 ?_)
    subst h'
    exact h.one_mul.trans hm.symm

/-- The monoid of an idempotent object of a braided category is commutative. -/
theorem IsIdempotentObject.isCommMonObj [BraidedCategory C] (he : IsIdempotentObject e) [MonObj E]
    (h : η[E] = e) : IsCommMonObj E := by
  have := he.1
  subst h
  refine ⟨(cancel_epi (η[E] ▷ E)).1 ?_⟩
  rw [BraidedCategory.braiding_naturality_left_assoc, MonObj.mul_one, MonObj.one_mul,
    braiding_rightUnitor]

open scoped ModObj

/-- An object with an action of an idempotent monoid is local, and conversely a local object has
an action. -/
theorem IsIdempotentObject.nonempty_modObj_iff [MonObj E] (he : IsIdempotentObject η[E]) (X : C) :
    Nonempty (ModObj E X) ↔ IsIso (η[E] ▷ X) := by
  refine ⟨fun ⟨h⟩ => isIso_whiskerRight_of_retract
    ⟨(λ_ X).inv ≫ η[E] ▷ X, γ[E, X], by simp⟩ (he.isIso_whiskerRight_tensor X), fun _ => ?_⟩
  have ha : η[E] ▷ X ≫ inv (η[E] ▷ X) ≫ (λ_ X).hom = (λ_ X).hom := IsIso.hom_inv_id_assoc _ _
  exact ⟨{ smul := inv (η[E] ▷ X) ≫ (λ_ X).hom
           one_smul := ha
           mul_smul := he.mul_smul μ[E] _ (MonObj.one_mul E) ha }⟩

/-- There is at most one action of an idempotent monoid on an object. -/
theorem IsIdempotentObject.subsingleton_modObj [MonObj E] (he : IsIdempotentObject η[E]) (X : C) :
    Subsingleton (ModObj E X) := by
  refine ⟨fun h₁ h₂ => ?_⟩
  have := (he.nonempty_modObj_iff X).1 ⟨h₁⟩
  exact ModObj.ext h₁ h₂ ((cancel_epi (η[E] ▷ X)).1 (h₁.one_smul.trans h₂.one_smul.symm))

/-- Every map between modules over an idempotent monoid is a map of modules. -/
theorem IsIdempotentObject.isModHom [MonObj E] (he : IsIdempotentObject η[E]) {X Y : C}
    [ModObj E X] [ModObj E Y] (f : X ⟶ Y) : IsModHom E f := by
  have := (he.nonempty_modObj_iff X).1 ⟨inferInstance⟩
  refine ⟨(cancel_epi (η[E] ▷ X)).1 ?_⟩
  change η[E] ▷ X ≫ γ[E, X] ≫ f = η[E] ▷ X ≫ E ◁ f ≫ γ[E, Y]
  rw [ModObj.one_smul_self_assoc, ← whisker_exchange_assoc, ModObj.one_smul_self,
    leftUnitor_naturality]

end CategoryTheory.MonoidalCategory
