/-
A ring around the dual of an object is the transpose of a ring around the object.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.Removable
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkedRings.Substitution
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Transposed rings

A ring around one of two objects which a pairing joins is, seen through the pairing, the ring
around the other with the opposite clasp.  So when the rings clasped with the sign of their framing
are twists, and twists are compatible with duals, all framed rings are twists.

## Main results

* `FiniteTypeFoundations.LinkedRings.closeLoop_clasp_comp_pairing`.
* `FiniteTypeFoundations.LinkedRings.ring_of_ring_self`.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {s s' : C}

private theorem closeLoop_monodromy_comp_pairing (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C)
    {X X' : C} (c : X' ⊗ X ⟶ 𝟙_ C) :
    closeLoop η ev (Pivotal.monodromy X' s) ▷ X ≫ c =
      X' ◁ closeLoop η ev (clasp false X s) ≫ c := by
  have h1 : (α_ X' s X).inv ≫ Pivotal.monodromy X' s ▷ X ≫ (α_ X' s X).hom ≫
      X' ◁ (β_ s X).hom ≫ (α_ X' X s).inv ≫ c ▷ s =
        X' ◁ (β_ X s).inv ≫ (α_ X' X s).inv ≫ c ▷ s := by
    have h : Pivotal.monodromy (X' ⊗ X) s ≫ c ▷ s = c ▷ s := by
      rw [← Pivotal.monodromy_naturality_left]
      simp [Pivotal.monodromy]
    rw [← cancel_epi (X' ◁ (β_ X s).hom), whiskerLeft_hom_inv_assoc]
    conv_rhs => rw [← h]
    simp [Pivotal.monodromy, BraidedCategory.braiding_tensor_left_hom,
      BraidedCategory.braiding_tensor_right_hom]
  have h2 : (λ_ X).inv ≫ η ▷ X ≫ (α_ s s' X).hom ≫ s ◁ (β_ s' X).hom ≫ (α_ s X s').inv =
      (ρ_ X).inv ≫ X ◁ η ≫ (α_ X s s').inv ≫ (β_ s X).inv ▷ s' := by
    have h := BraidedCategory.braiding_naturality_left η X
    rw [braiding_tensorUnit_left, BraidedCategory.braiding_tensor_left_hom] at h
    have h' := (λ_ X).inv ≫= h
    simp only [Category.assoc, Iso.inv_hom_id_assoc] at h'
    rw [← cancel_mono ((β_ s X).hom ▷ s' ≫ (α_ X s s').hom)]
    simpa using h'
  have h3 : ev ▷ X ≫ (λ_ X).hom =
      (α_ s s' X).hom ≫ s ◁ (β_ s' X).hom ≫ (α_ s X s').inv ≫ (β_ s X).hom ▷ s' ≫
        (α_ X s s').hom ≫ X ◁ ev ≫ (ρ_ X).hom := by
    have h := BraidedCategory.braiding_naturality_left ev X
    rw [braiding_tensorUnit_left, BraidedCategory.braiding_tensor_left_hom] at h
    have h' := h =≫ (ρ_ X).hom
    simpa using h'
  calc closeLoop η ev (Pivotal.monodromy X' s) ▷ X ≫ c
      = X' ◁ ((λ_ X).inv ≫ η ▷ X) ⊗≫ Pivotal.monodromy X' s ▷ (s' ⊗ X) ⊗≫
          X' ◁ (ev ▷ X ≫ (λ_ X).hom) ≫ c := by simp only [closeLoop]; monoidal
    _ = X' ◁ ((λ_ X).inv ≫ η ▷ X) ⊗≫ (Pivotal.monodromy X' s ▷ (s' ⊗ X) ≫
          (X' ⊗ s) ◁ (β_ s' X).hom) ⊗≫ X' ◁ (β_ s X).hom ▷ s' ⊗≫
            ((X' ⊗ X) ◁ ev ≫ c ▷ 𝟙_ C) ⊗≫ 𝟙 (𝟙_ C) := by rw [h3]; monoidal
    _ = X' ◁ ((λ_ X).inv ≫ η ▷ X ≫ (α_ s s' X).hom ≫ s ◁ (β_ s' X).hom ≫ (α_ s X s').inv) ⊗≫
          ((α_ X' s X).inv ≫ Pivotal.monodromy X' s ▷ X ≫ (α_ X' s X).hom ≫
            X' ◁ (β_ s X).hom ≫ (α_ X' X s).inv ≫ c ▷ s) ▷ s' ⊗≫ ev := by
        rw [whisker_exchange, ← whisker_exchange (Pivotal.monodromy X' s)]
        monoidal
    _ = X' ◁ ((ρ_ X).inv ≫ X ◁ η) ⊗≫ X' ◁ ((β_ s X).inv ≫ (β_ X s).inv) ▷ s' ⊗≫
          (c ▷ (s ⊗ s') ≫ 𝟙_ C ◁ ev) ⊗≫ 𝟙 (𝟙_ C) := by rw [h1, h2]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [closeLoop, clasp]; monoidal

/-- **A ring around one object of a pairing is one around the other, clasped the other way.** -/
theorem closeLoop_clasp_comp_pairing (η : 𝟙_ C ⟶ s ⊗ s') (ev : s ⊗ s' ⟶ 𝟙_ C) (σ : Bool)
    (ψ : s ⟶ s) {X X' : C} (c : X' ⊗ X ⟶ 𝟙_ C) :
    closeLoop η ev (clasp σ X' s ≫ X' ◁ ψ) ▷ X ≫ c =
      X' ◁ closeLoop η ev (clasp (!σ) X s ≫ X ◁ ψ) ≫ c := by
  have e : ∀ (τ : Bool) (Y : C), closeLoop η ev (clasp τ Y s ≫ Y ◁ ψ) =
      closeLoop (η ≫ ψ ▷ s') ev (clasp τ Y s) := fun τ Y => by
    have h : clasp τ Y s ≫ Y ◁ ψ = Y ◁ ψ ≫ clasp τ Y s := by
      rw [← id_tensorHom Y]; exact (clasp_naturality τ (𝟙 Y) ψ).symm
    rw [h]
    simp only [closeLoop]
    monoidal
  rw [e, e]
  cases σ
  · exact @closeLoop_monodromy_comp_pairing C _ _ (reverseBraiding C) _ _ (η ≫ ψ ▷ s') ev _ _ c
  · exact closeLoop_monodromy_comp_pairing (η ≫ ψ ▷ s') ev c

variable [RightRigidCategory C] {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α}
  {η : 𝟙_ C ⟶ s ⊗ s'} {ev : s ⊗ s' ⟶ 𝟙_ C} {θ : 𝟭 C ≅ 𝟭 C}

/-- **All framed rings are twists when those clasped as they are framed are.** -/
theorem ring_of_ring_self
    (hdual : ∀ e (X : C), twistSign θ e (Xᘁ) ▷ X ≫ ε_ X (Xᘁ) =
      Xᘁ ◁ twistSign θ e X ≫ ε_ X (Xᘁ))
    (hself : ∀ e X, SlotEq Ψ (closeLoop η ev (clasp e X s ≫ X ◁ twistSign θ e s))
      (twistSign θ (!e) X))
    (e σ : Bool) (X : C) :
    SlotEq Ψ (closeLoop η ev (clasp σ X s ≫ X ◁ twistSign θ e s)) (twistSign θ (!e) X) := by
  rcases Bool.eq_or_eq_not σ e with rfl | rfl
  · exact hself σ X
  let T : (Xᘁ ⟶ Xᘁ) → (X ⟶ X) := fun f =>
    (λ_ X).inv ≫ η_ X (Xᘁ) ▷ X ≫ (α_ _ _ _).hom ≫ X ◁ (f ▷ X ≫ ε_ X (Xᘁ)) ≫ (ρ_ X).hom
  have hT : ∀ {f : Xᘁ ⟶ Xᘁ} {g : X ⟶ X}, f ▷ X ≫ ε_ X (Xᘁ) = Xᘁ ◁ g ≫ ε_ X (Xᘁ) →
      T f = g := fun {f g} h => by
    simp only [T, h]
    calc _ = (λ_ X).inv ≫ (η_ X (Xᘁ) ▷ X ≫ (X ⊗ Xᘁ) ◁ g) ⊗≫ X ◁ ε_ X (Xᘁ) ≫ (ρ_ X).hom := by
          monoidal
      _ = g ⊗≫ (η_ X (Xᘁ) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ)) ⊗≫ 𝟙 X := by
          rw [← whisker_exchange]; monoidal
      _ = g := by rw [ExactPairing.evaluation_coevaluation'']; monoidal
  rw [← hT (hdual (!e) X), ← hT (closeLoop_clasp_comp_pairing η ev e (twistSign θ e s) _)]
  exact ((((((hself e (Xᘁ)).whiskerRight X).comp_right (ε_ X (Xᘁ))).whiskerLeft X).comp_right
    _).comp_left _).comp_left _ |>.comp_left _

end FiniteTypeFoundations.LinkedRings

end
