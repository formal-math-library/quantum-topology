/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Bicategory.Monad.Bimodule
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Bimodules over two monads by one action

A bimodule over monads `p` and `q` is a 1-morphism with one unital and associative action of both
monads.

## Main result

* `CategoryTheory.Bicategory.MonadBimod.exists_equiv_action`
-/

universe w v u

namespace CategoryTheory.Bicategory.MonadBimod

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {p : a ⟶ a} [MonObj p] {q : b ⟶ b} [MonObj q]

section

variable {X : a ⟶ b} {ρ : (p ≫ X) ≫ q ⟶ X}
  (hρ : (p ◁ ρ) ▷ q ≫ ρ = 𝟙 _ ⊗≫ (monadMul p ▷ X) ▷ (q ≫ q) ≫ (p ≫ X) ◁ monadMul q ≫ ρ)
include hρ

/-- An associative action, with 2-morphisms to the monads put in. -/
theorem act_act {s s' : a ⟶ a} {t t' : b ⟶ b} (f : s ⟶ p) (f' : s' ⟶ p) (g : t ⟶ q) (g' : t' ⟶ q) :
    (s' ◁ ((f ▷ X) ▷ t ≫ (p ≫ X) ◁ g ≫ ρ)) ▷ t' ≫ (f' ▷ X) ▷ t' ≫ (p ≫ X) ◁ g' ≫ ρ =
      𝟙 _ ⊗≫ ((f' ▷ s ≫ p ◁ f ≫ monadMul p) ▷ X) ▷ (t ≫ t') ≫
        (p ≫ X) ◁ (g ▷ t' ≫ q ◁ g' ≫ monadMul q) ≫ ρ := by
  calc
    _ = 𝟙 _ ⊗≫ ((s' ◁ f) ▷ X) ▷ (t ≫ t') ≫ ((s' ≫ p) ≫ X) ◁ g ▷ t' ⊗≫
          (s' ◁ ρ ≫ f' ▷ X) ▷ t' ≫ (p ≫ X) ◁ g' ≫ ρ := by bicategory
    _ = 𝟙 _ ⊗≫ ((s' ◁ f) ▷ X) ▷ (t ≫ t') ≫ ((s' ≫ p) ≫ X) ◁ g ▷ t' ⊗≫
          (f' ▷ ((p ≫ X) ≫ q)) ▷ t' ≫ ((p ◁ ρ) ▷ t' ≫ (p ≫ X) ◁ g') ≫ ρ := by
      rw [whisker_exchange f' ρ]; bicategory
    _ = 𝟙 _ ⊗≫ ((s' ◁ f) ▷ X) ▷ (t ≫ t') ≫ (((s' ≫ p) ≫ X) ◁ g ▷ t' ≫
          ((f' ▷ p) ▷ X) ▷ (q ≫ t')) ⊗≫ (p ≫ (p ≫ X) ≫ q) ◁ g' ≫ (p ◁ ρ) ▷ q ≫ ρ := by
      rw [← whisker_exchange (p ◁ ρ) g']; bicategory
    _ = 𝟙 _ ⊗≫ ((s' ◁ f ≫ f' ▷ p) ▷ X) ▷ (t ≫ t') ≫ ((p ≫ p) ≫ X) ◁ g ▷ t' ⊗≫
          (p ≫ (p ≫ X) ≫ q) ◁ g' ⊗≫ (monadMul p ▷ X) ▷ (q ≫ q) ≫ (p ≫ X) ◁ monadMul q ≫ ρ := by
      rw [whisker_exchange ((f' ▷ p) ▷ X) (g ▷ t'), hρ]; bicategory
    _ = 𝟙 _ ⊗≫ ((f' ▷ s ≫ p ◁ f) ▷ X) ▷ (t ≫ t') ≫ (((p ≫ p) ≫ X) ◁ (g ▷ t' ≫ q ◁ g') ≫
          (monadMul p ▷ X) ▷ (q ≫ q)) ≫ (p ≫ X) ◁ monadMul q ≫ ρ := by
      rw [whisker_exchange f' f]; bicategory
    _ = _ := by rw [whisker_exchange (monadMul p ▷ X)]; bicategory

end

/-- The action of both monads on a bimodule is unital. -/
theorem unit_action (M : MonadBimod p q) :
    𝟙 M.X ⊗≫ (monadUnit p ▷ M.X) ▷ 𝟙 b ≫ (p ≫ M.X) ◁ monadUnit q ≫ M.actDom ▷ q ≫ M.actCod =
      𝟙 M.X := by
  calc
    _ = 𝟙 M.X ⊗≫ (monadUnit p ▷ M.X) ▷ 𝟙 b ≫ ((p ≫ M.X) ◁ monadUnit q ≫ M.actDom ▷ q) ≫
          M.actCod := by bicategory
    _ = ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ M.actDom) ≫
          (ρ_ M.X).inv ≫ M.X ◁ monadUnit q ≫ M.actCod := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [M.one_actDom, M.actCod_one, Category.comp_id]

/-- The action of both monads on a bimodule is associative. -/
theorem mul_action (M : MonadBimod p q) :
    (p ◁ (M.actDom ▷ q ≫ M.actCod)) ▷ q ≫ M.actDom ▷ q ≫ M.actCod =
      𝟙 _ ⊗≫ (monadMul p ▷ M.X) ▷ (q ≫ q) ≫ (p ≫ M.X) ◁ monadMul q ≫
        M.actDom ▷ q ≫ M.actCod := by
  calc
    _ = 𝟙 _ ⊗≫ ((p ◁ M.actDom) ▷ q) ▷ q ⊗≫
          ((α_ p M.X q).hom ≫ p ◁ M.actCod ≫ M.actDom) ▷ q ≫ M.actCod := by bicategory
    _ = 𝟙 _ ⊗≫ (((α_ p p M.X).hom ≫ p ◁ M.actDom ≫ M.actDom) ▷ q) ▷ q ⊗≫
          ((α_ M.X q q).inv ≫ M.actCod ▷ q ≫ M.actCod) := by
      rw [← M.middle_assoc]; bicategory
    _ = 𝟙 _ ⊗≫ (monadMul p ▷ M.X) ▷ (q ≫ q) ≫ (M.actDom ▷ (q ≫ q) ≫ M.X ◁ monadMul q) ≫
          M.actCod := by
      rw [← M.mul_actDom, ← M.actCod_assoc]; bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The action of the first monad is that of both monads at the unit of the second. -/
theorem actDom_eq (M : MonadBimod p q) :
    M.actDom = 𝟙 _ ⊗≫ (p ≫ M.X) ◁ monadUnit q ≫ M.actDom ▷ q ≫ M.actCod := by
  calc
    _ = M.actDom ≫ (ρ_ M.X).inv ≫ M.X ◁ monadUnit q ≫ M.actCod := by
      rw [M.actCod_one, Category.comp_id]
    _ = 𝟙 _ ⊗≫ (M.actDom ▷ 𝟙 b ≫ M.X ◁ monadUnit q) ≫ M.actCod := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The action of the second monad is that of both monads at the unit of the first. -/
theorem actCod_eq (M : MonadBimod p q) :
    M.actCod = 𝟙 _ ⊗≫ (monadUnit p ▷ M.X) ▷ q ≫ M.actDom ▷ q ≫ M.actCod := by
  calc
    _ = ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ M.actDom) ▷ q ≫ M.actCod := by
      rw [M.one_actDom, id_whiskerRight, Category.id_comp]
    _ = _ := by bicategory

/-- **A bimodule is a 1-morphism with one action of both monads.**  Sending a bimodule over the
monads `p` and `q` to its 1-morphism `X` with the 2-morphism `p ≫ X ≫ q ⟶ X`, first the action of
`p` and then that of `q`, is a bijection onto the 1-morphisms `X : a ⟶ b` with a 2-morphism
`ρ : p ≫ X ≫ q ⟶ X` that is unital and associative. -/
theorem exists_equiv_action (p : a ⟶ a) [MonObj p] (q : b ⟶ b) [MonObj q] :
    ∃ e : MonadBimod p q ≃ Σ X : a ⟶ b, {ρ : (p ≫ X) ≫ q ⟶ X //
        𝟙 X ⊗≫ (monadUnit p ▷ X) ▷ 𝟙 b ≫ (p ≫ X) ◁ monadUnit q ≫ ρ = 𝟙 X ∧
        (p ◁ ρ) ▷ q ≫ ρ =
          𝟙 _ ⊗≫ (monadMul p ▷ X) ▷ (q ≫ q) ≫ (p ≫ X) ◁ monadMul q ≫ ρ},
      ∀ M, e M = ⟨M.X, M.actDom ▷ q ≫ M.actCod, M.unit_action, M.mul_action⟩ := by
  have p1 : monadUnit p ▷ p ≫ monadMul p = (λ_ p).hom := MonObj.one_mul p
  have p2 : p ◁ monadUnit p ≫ monadMul p = (ρ_ p).hom := MonObj.mul_one p
  have q1 : monadUnit q ▷ q ≫ monadMul q = (λ_ q).hom := MonObj.one_mul q
  have q2 : q ◁ monadUnit q ≫ monadMul q = (ρ_ q).hom := MonObj.mul_one q
  refine ⟨Equiv.ofBijective (fun M => ⟨M.X, M.actDom ▷ q ≫ M.actCod, M.unit_action,
    M.mul_action⟩) ⟨fun M N h => ?_, ?_⟩, fun M => rfl⟩
  · have hd := M.actDom_eq
    have hc := M.actCod_eq
    have hd' := N.actDom_eq
    have hc' := N.actCod_eq
    obtain ⟨⟨X, d, _, _⟩, c, _, _, _⟩ := M
    obtain ⟨⟨Y, d', _, _⟩, c', _, _, _⟩ := N
    obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
    have h : d ▷ q ≫ c = d' ▷ q ≫ c' := congrArg Subtype.val (eq_of_heq h)
    obtain rfl : d = d' :=
      (hd.trans (congrArg (𝟙 _ ⊗≫ (p ≫ X) ◁ monadUnit q ≫ ·) h)).trans hd'.symm
    obtain rfl : c = c' :=
      (hc.trans (congrArg (𝟙 _ ⊗≫ (monadUnit p ▷ X) ▷ q ≫ ·) h)).trans hc'.symm
    rfl
  · rintro ⟨X, ρ, hu, hρ⟩
    have h1 : (𝟙 _ ⊗≫ (p ≫ X) ◁ monadUnit q ≫ ρ) ▷ q ≫ 𝟙 _ ⊗≫ (monadUnit p ▷ X) ▷ q ≫ ρ = ρ := by
      calc
        _ = 𝟙 _ ⊗≫ (𝟙 a ◁ ((𝟙 p ▷ X) ▷ 𝟙 b ≫ (p ≫ X) ◁ monadUnit q ≫ ρ)) ▷ q ≫
              (monadUnit p ▷ X) ▷ q ≫ (p ≫ X) ◁ 𝟙 q ≫ ρ := by bicategory
        _ = _ := by
          rw [act_act hρ, whiskerLeft_id, Category.id_comp, p1, whiskerLeft_id, Category.id_comp,
            q1]
          bicategory
    have h2 : (α_ p X q).hom ≫ p ◁ (𝟙 _ ⊗≫ (monadUnit p ▷ X) ▷ q ≫ ρ) ≫
        𝟙 _ ⊗≫ (p ≫ X) ◁ monadUnit q ≫ ρ = ρ := by
      calc
        _ = 𝟙 _ ⊗≫ (p ◁ ((monadUnit p ▷ X) ▷ q ≫ (p ≫ X) ◁ 𝟙 q ≫ ρ)) ▷ 𝟙 b ≫
              (𝟙 p ▷ X) ▷ 𝟙 b ≫ (p ≫ X) ◁ monadUnit q ≫ ρ := by bicategory
        _ = _ := by
          rw [act_act hρ, id_whiskerRight, Category.id_comp, p2, id_whiskerRight, Category.id_comp,
            q2]
          bicategory
    refine ⟨{ X := X
              actDom := 𝟙 _ ⊗≫ (p ≫ X) ◁ monadUnit q ≫ ρ
              actCod := 𝟙 _ ⊗≫ (monadUnit p ▷ X) ▷ q ≫ ρ
              one_actDom := ?_
              mul_actDom := ?_
              actCod_one := ?_
              actCod_assoc := ?_
              middle_assoc := h1.trans h2.symm }, congrArg (Sigma.mk X) (Subtype.ext h1)⟩
    · exact Eq.trans (by bicategory) hu
    · symm
      calc
        _ = 𝟙 _ ⊗≫ (p ◁ ((𝟙 p ▷ X) ▷ 𝟙 b ≫ (p ≫ X) ◁ monadUnit q ≫ ρ)) ▷ 𝟙 b ≫
              (𝟙 p ▷ X) ▷ 𝟙 b ≫ (p ≫ X) ◁ monadUnit q ≫ ρ := by bicategory
        _ = _ := by rw [act_act hρ, q2]; bicategory
    · refine Eq.trans ?_ hu
      rw [← whisker_exchange_assoc]
      bicategory
    · symm
      calc
        _ = 𝟙 _ ⊗≫ (𝟙 a ◁ ((monadUnit p ▷ X) ▷ q ≫ (p ≫ X) ◁ 𝟙 q ≫ ρ)) ▷ q ≫
              (monadUnit p ▷ X) ▷ q ≫ (p ≫ X) ◁ 𝟙 q ≫ ρ := by bicategory
        _ = 𝟙 _ ⊗≫ ((monadUnit p ▷ X) ▷ (q ≫ q) ≫ (p ≫ X) ◁ monadMul q) ≫ ρ := by
          rw [act_act hρ, p2]; bicategory
        _ = _ := by rw [← whisker_exchange]; bicategory

end CategoryTheory.Bicategory.MonadBimod
