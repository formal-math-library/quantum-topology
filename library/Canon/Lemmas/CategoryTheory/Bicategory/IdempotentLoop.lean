/-
Retracts with equally many endomorphisms, and idempotent loops.
-/
import Canon.CategoryTheory.Bicategory.Linear.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Retracts and idempotent loops

* `CategoryTheory.Retract.isIso_r_of_finrank`: a retract with as many endomorphisms is everything.
* `CategoryTheory.Bicategory.nonempty_iso_id_of_idempotent`: an idempotent loop of which the
  identity is a retract is the identity.
-/

universe w₀ w v u

open CategoryTheory Bicategory

namespace CategoryTheory

/-- A retract with as many endomorphisms is isomorphic to the whole. -/
theorem Retract.isIso_r_of_finrank {k : Type w₀} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] {X Y : C} [FiniteDimensional k (Y ⟶ Y)] (h : Retract X Y)
    (hd : Module.finrank k (Y ⟶ Y) ≤ Module.finrank k (X ⟶ X)) : IsIso h.r := by
  let f : (X ⟶ X) →ₗ[k] (Y ⟶ Y) := (Linear.leftComp k Y h.r).comp (Linear.rightComp k X h.i)
  have hf : Function.Injective f := fun x y e => by
    have := congrArg (fun z => h.i ≫ z ≫ h.r) e
    simpa [f] using this
  have : FiniteDimensional k (X ⟶ X) := FiniteDimensional.of_injective f hf
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (le_antisymm (LinearMap.finrank_le_finrank_of_injective hf) hd)).1 hf (𝟙 Y)
  refine ⟨h.i, ?_, h.retract⟩
  have e : h.r ≫ x ≫ h.i = 𝟙 Y := hx
  calc h.r ≫ h.i = (h.r ≫ h.i) ≫ h.r ≫ x ≫ h.i := by rw [e, Category.comp_id]
    _ = h.r ≫ x ≫ h.i := by simp
    _ = _ := e

end CategoryTheory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {k : Type w₀} [Field k]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]

include k in
/-- An idempotent loop of which the identity is a retract is the identity. -/
theorem nonempty_iso_id_of_idempotent {a : B} {z : a ⟶ a}
    [FiniteDimensional k (z ≫ z ⟶ z ≫ z)] (e : z ≫ z ≅ z) (h : Retract (𝟙 a) z) :
    Nonempty (z ≅ 𝟙 a) := by
  let h₁ : Retract (𝟙 a ≫ z) (z ≫ z) := h.map (postcomp a z)
  have : IsIso h₁.r := h₁.isIso_r_of_finrank
    (Linear.homCongr k (e ≪≫ (λ_ z).symm) (e ≪≫ (λ_ z).symm)).finrank_eq.le
  have key : (h.r ≫ h.i) ▷ z = 𝟙 (z ≫ z) := by
    rw [comp_whiskerRight, ← cancel_mono h₁.r, Category.id_comp, Category.assoc]
    change h₁.r ≫ h₁.i ≫ h₁.r = h₁.r
    rw [h₁.retract, Category.comp_id]
  refine ⟨⟨h.r, h.i, ?_, h.retract⟩⟩
  -- whiskering with `z` is injective
  have hx : ∀ x : z ⟶ z, x = (ρ_ z).inv ≫ z ◁ h.i ≫ x ▷ z ≫ z ◁ h.r ≫ (ρ_ z).hom := fun x => by
    rw [← whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc, h.retract]
    simp
  rw [hx (h.r ≫ h.i), key, hx (𝟙 z), id_whiskerRight]

end CategoryTheory.Bicategory
