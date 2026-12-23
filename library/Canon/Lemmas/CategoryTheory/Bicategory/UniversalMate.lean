import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Universal 2-morphisms and invertible mates

Let `l` be left adjoint to `r` in a bicategory.  A 2-morphism `e : g ⟶ l ≫ h` is universal, among
the 2-morphisms into composites of `l`, exactly when its mate `r ≫ g ⟶ h` is invertible.  Then so
are its images under pseudofunctors.  Dually for the 2-morphisms out of composites with `l`.

## Main results

* `CategoryTheory.Pseudofunctor.bijective_comp_whiskerLeft`
* `CategoryTheory.Pseudofunctor.bijective_whiskerRight_comp`
* `CategoryTheory.Bicategory.Adjunction.isIso_homEquiv₁`, `isIso_homEquiv₂`
* `CategoryTheory.Bicategory.Adjunction.isIso_homEquiv₁_whiskerRight`
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {a b c : B} {l : a ⟶ b} {r : b ⟶ a} (adj : l ⊣ r)

/-- A comparison and its inverse cancel after composition with a 1-morphism. -/
theorem Bicategory.comp_inv_whiskerRight {x y z : a ⟶ b} {k : b ⟶ c} {w : a ⟶ c} (e : x ⟶ y)
    (s : z ≅ y) (t : y ≫ k ⟶ w) : (e ≫ s.inv) ▷ k ≫ s.hom ▷ k ≫ t = e ▷ k ≫ t := by
  simp

namespace Bicategory.Adjunction

/-- Mates are natural in the target. -/
theorem homEquiv₁_symm_comp {g : a ⟶ c} {h h' : b ⟶ c} (γ : r ≫ g ⟶ h) (β : h ⟶ h') :
    adj.homEquiv₁.symm (γ ≫ β) = adj.homEquiv₁.symm γ ≫ l ◁ β := by
  simp [homEquiv₁_symm_apply]

/-- Mates are natural in the source. -/
theorem homEquiv₂_symm_comp {g g' : c ⟶ a} {h : c ⟶ b} (β : g' ⟶ g) (γ : g ⟶ h ≫ r) :
    adj.homEquiv₂.symm (β ≫ γ) = β ▷ l ≫ adj.homEquiv₂.symm γ := by
  simp [homEquiv₂_symm_apply]

/-- The mate of a universal 2-morphism is invertible. -/
theorem isIso_homEquiv₁ {g : a ⟶ c} {h : b ⟶ c} {e : g ⟶ l ≫ h}
    (he : ∀ h' : b ⟶ c, Function.Bijective fun β : h ⟶ h' => e ≫ l ◁ β) :
    IsIso (adj.homEquiv₁ e) :=
  isIso_of_coyoneda_map_bijective _ fun h' => by
    refine (Equiv.comp_bijective _ adj.homEquiv₁.symm).1 ?_
    convert he h' using 2 with β
    rw [Function.comp_apply, homEquiv₁_symm_comp, Equiv.symm_apply_apply]

/-- The mate of a universal 2-morphism is invertible. -/
theorem isIso_homEquiv₂ {g : c ⟶ a} {h : c ⟶ b} {e : g ≫ l ⟶ h}
    (he : ∀ g' : c ⟶ a, Function.Bijective fun β : g' ⟶ g => β ▷ l ≫ e) :
    IsIso (adj.homEquiv₂ e) :=
  isIso_of_yoneda_map_bijective _ fun g' => by
    refine (Equiv.comp_bijective _ adj.homEquiv₂.symm).1 ?_
    convert he g' using 2 with β
    rw [Function.comp_apply, homEquiv₂_symm_comp, Equiv.symm_apply_apply]

/-- Mates are natural in the target. -/
theorem homEquiv₁_comp {g : a ⟶ c} {h h' : b ⟶ c} (γ : g ⟶ l ≫ h) (β : h ⟶ h') :
    adj.homEquiv₁ (γ ≫ l ◁ β) = adj.homEquiv₁ γ ≫ β := by
  rw [← Equiv.eq_symm_apply, homEquiv₁_symm_comp, Equiv.symm_apply_apply]

/-- A 2-morphism with an invertible mate has one after composition with a 1-morphism. -/
theorem isIso_homEquiv₁_whiskerRight {d : B} {x : a ⟶ c} {h : b ⟶ c} (k : c ⟶ d) (e : x ⟶ l ≫ h)
    [IsIso (adj.homEquiv₁ e)] {y : a ⟶ d} (s : y ≅ x ≫ k) {h' : b ⟶ d} (t : h ≫ k ≅ h') :
    IsIso (adj.homEquiv₁ (s.hom ≫ e ▷ k ≫ (α_ l h k).hom ≫ l ◁ t.hom)) := by
  have h₁ : adj.homEquiv₁ (s.hom ≫ e ▷ k ≫ (α_ l h k).hom) =
      r ◁ s.hom ≫ (α_ r x k).inv ≫ adj.homEquiv₁ e ▷ k := by
    rw [homEquiv₁_apply, homEquiv₁_apply]
    bicategory
  have h₂ : s.hom ≫ e ▷ k ≫ (α_ l h k).hom ≫ l ◁ t.hom =
      (s.hom ≫ e ▷ k ≫ (α_ l h k).hom) ≫ l ◁ t.hom := by simp only [Category.assoc]
  rw [h₂, homEquiv₁_comp, h₁]
  infer_instance

end Bicategory.Adjunction

namespace Pseudofunctor

variable (F : Pseudofunctor B C)

/-- A pseudofunctor carries mates to mates. -/
theorem homEquiv₁_symm_map {g : a ⟶ c} {h : b ⟶ c} (γ : r ≫ g ⟶ h) :
    (F.mapAdjunction adj).homEquiv₁.symm ((F.mapComp r g).inv ≫ F.map₂ γ) =
      F.map₂ (adj.homEquiv₁.symm γ) ≫ (F.mapComp l h).hom := by
  simp [Adjunction.homEquiv₁_symm_apply, mapAdjunction_unit, F.map₂_iso_inv]

/-- A pseudofunctor carries mates to mates. -/
theorem homEquiv₂_symm_map {g : c ⟶ a} {h : c ⟶ b} (γ : g ⟶ h ≫ r) :
    (F.mapAdjunction adj).homEquiv₂.symm (F.map₂ γ ≫ (F.mapComp h r).hom) =
      (F.mapComp g l).inv ≫ F.map₂ (adj.homEquiv₂.symm γ) := by
  simp [Adjunction.homEquiv₂_symm_apply, mapAdjunction_counit]

/-- **The image of a 2-morphism with an invertible mate is universal.** -/
theorem bijective_comp_whiskerLeft {g : a ⟶ c} {h : b ⟶ c} (e : g ⟶ l ≫ h)
    [IsIso (adj.homEquiv₁ e)] (h' : F.obj b ⟶ F.obj c) :
    Function.Bijective fun β : F.map h ⟶ h' =>
      F.map₂ e ≫ (F.mapComp l h).hom ≫ F.map l ◁ β := by
  have k (β : F.map h ⟶ h') : F.map₂ e ≫ (F.mapComp l h).hom ≫ F.map l ◁ β =
      (F.mapAdjunction adj).homEquiv₁.symm
        (((F.mapComp r g).inv ≫ F.map₂ (adj.homEquiv₁ e)) ≫ β) := by
    rw [Adjunction.homEquiv₁_symm_comp, homEquiv₁_symm_map, Equiv.symm_apply_apply,
      Category.assoc]
  simp only [k]
  refine (Equiv.bijective _).comp ⟨fun β β' h => (cancel_epi _).1 h, fun γ => ?_⟩
  exact ⟨inv ((F.mapComp r g).inv ≫ F.map₂ (adj.homEquiv₁ e)) ≫ γ, IsIso.hom_inv_id_assoc _ _⟩

/-- **The image of a 2-morphism with an invertible mate is universal.** -/
theorem bijective_whiskerRight_comp {g : c ⟶ a} {h : c ⟶ b} (e : g ≫ l ⟶ h)
    [IsIso (adj.homEquiv₂ e)] (g' : F.obj c ⟶ F.obj a) :
    Function.Bijective fun β : g' ⟶ F.map g =>
      β ▷ F.map l ≫ (F.mapComp g l).inv ≫ F.map₂ e := by
  have k (β : g' ⟶ F.map g) : β ▷ F.map l ≫ (F.mapComp g l).inv ≫ F.map₂ e =
      (F.mapAdjunction adj).homEquiv₂.symm
        (β ≫ F.map₂ (adj.homEquiv₂ e) ≫ (F.mapComp h r).hom) := by
    rw [Adjunction.homEquiv₂_symm_comp, homEquiv₂_symm_map, Equiv.symm_apply_apply]
  simp only [k]
  refine (Equiv.bijective _).comp ⟨fun β β' h => (cancel_mono _).1 h, fun γ => ?_⟩
  exact ⟨γ ≫ inv (F.map₂ (adj.homEquiv₂ e) ≫ (F.mapComp h r).hom), by simp⟩

end Pseudofunctor

end CategoryTheory
