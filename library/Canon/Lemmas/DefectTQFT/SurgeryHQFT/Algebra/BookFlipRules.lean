/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutMove

/-!
# Rules for factorisations of two steps

One pair of steps factors through another when it is that pair followed by a morphism of what
the two leave behind.  What the first pair leaves may be changed by any morphism, what the
second leaves by one with a left inverse, and a cut passes a pair where it does.

## Main definitions

* `DefectTQFT.BookCells.TwoFactors`: one pair of steps factors through another.

## Main results

* `DefectTQFT.BookCells.TwoFactors.left`, `right`, `preCut`, `postCut`, `move`: the rules.
* `DefectTQFT.BookCells.before_plain`, `carry_plain`: plain steps inside a longer path.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous
open Functor.LaxMonoidal Functor.OplaxMonoidal
open DefectTQFT.BookCells.Run (twoSteps frontMap)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

section Plain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  {A A' B B' Q Z Z' Z'' X X' X'' : C} {U U' U'' V V' W W' R : List C}

/-- The steps `φ`, `ψ` after `f` are the steps `φ'`, `ψ'` followed by a morphism of what is left
behind. -/
def TwoFactors (f : A' ⊗ B' ⟶ A ⊗ B) (φ : path U ⊗ A ⟶ path (Z :: V))
    (ψ : path V ⊗ B ⟶ path (X :: W)) (φ' : path U ⊗ A' ⟶ path (Z' :: V'))
    (ψ' : path V' ⊗ B' ⟶ path (X' :: W)) : Prop :=
  ∃ τ, path U ◁ f ≫ twoSteps φ ψ = twoSteps φ' ψ' ≫ frontMap τ W

/-- Morphisms of what two steps leave behind are one of both. -/
theorem twoSteps_front (φ : path U ⊗ A ⟶ path (Z :: V)) (ψ : path V ⊗ B ⟶ path (X :: W))
    (θ : Z ⟶ Z') (θ' : X ⟶ X') :
    twoSteps (φ ≫ θ ▷ path V) (ψ ≫ θ' ▷ path W) = twoSteps φ ψ ≫ frontMap (θ ⊗ₘ θ') W := by
  calc _ = 𝟙 _ ⊗≫ φ ▷ B ⊗≫ (θ ▷ (path V ⊗ B) ≫ Z' ◁ (ψ ≫ θ' ▷ path W)) ⊗≫ 𝟙 _ := by
        simp only [twoSteps, pairCell, behind_cons, behind_nil, leftCell, path, listObj]
        monoidal
    _ = _ := by
        rw [← whisker_exchange, tensorHom_def']
        simp only [twoSteps, pairCell, behind_cons, behind_nil, leftCell, frontMap, path, listObj]
        monoidal

/-- Morphisms of two things in front compose. -/
theorem frontMap_comp (τ : Z ⊗ X ⟶ Z' ⊗ X') (τ' : Z' ⊗ X' ⟶ Z'' ⊗ X'') :
    frontMap τ W ≫ frontMap τ' W = frontMap (τ ≫ τ') W := by
  simp only [frontMap, path, listObj]; monoidal

variable {f : A' ⊗ B' ⟶ A ⊗ B} {φ : path U ⊗ A ⟶ path (Z :: V)}
  {ψ : path V ⊗ B ⟶ path (X :: W)} {φ' : path U ⊗ A' ⟶ path (Z' :: V')}
  {ψ' : path V' ⊗ B' ⟶ path (X' :: W)}

/-- What the first pair leaves behind may be changed by any morphisms. -/
theorem TwoFactors.left (h : TwoFactors f φ ψ φ' ψ') (θ : Z ⟶ Z'') (θ' : X ⟶ X'') :
    TwoFactors f (φ ≫ θ ▷ path V) (ψ ≫ θ' ▷ path W) φ' ψ' := by
  obtain ⟨τ, hτ⟩ := h
  exact ⟨τ ≫ (θ ⊗ₘ θ'), by rw [twoSteps_front, reassoc_of% hτ, frontMap_comp]⟩

/-- What the second pair leaves behind may be changed by morphisms with left inverses. -/
theorem TwoFactors.right (h : TwoFactors f φ ψ φ' ψ') {θ : Z' ⟶ Z''} {η : Z'' ⟶ Z'}
    (hθ : θ ≫ η = 𝟙 _) {θ' : X' ⟶ X''} {η' : X'' ⟶ X'} (hθ' : θ' ≫ η' = 𝟙 _) :
    TwoFactors f φ ψ (φ' ≫ θ ▷ path V') (ψ' ≫ θ' ▷ path W) := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨(η ⊗ₘ η') ≫ τ, ?_⟩
  rw [hτ, twoSteps_front, Category.assoc, frontMap_comp]
  simp only [tensorHom_comp_tensorHom_assoc, hθ, hθ', id_tensorHom_id, Category.id_comp]

/-- A cut before the first steps passes to the second pair. -/
theorem TwoFactors.preCut (h : TwoFactors f φ ψ φ' ψ') (σ : path U'' ⟶ path (Q :: U)) :
    TwoFactors f (preCut σ φ) ψ (BookCells.preCut σ φ') ψ' :=
  ⟨_, preCut_twoSteps h.choose_spec σ⟩

/-- A cut after the last steps passes to the second pair. -/
theorem TwoFactors.postCut (h : TwoFactors f φ ψ φ' ψ') (σ : path W ⟶ path (Q :: W')) :
    TwoFactors f φ (postCut ψ σ) φ' (BookCells.postCut ψ' σ) :=
  ⟨_, postCut_twoSteps h.choose_spec σ⟩

/-- A cut between the steps of the first pair may be moved to the first of them. -/
theorem TwoFactors.move {σ : path V ⟶ path (Q :: U'')} {ψ : path U'' ⊗ B ⟶ path (X :: W)}
    (h : TwoFactors f φ (BookCells.preCut σ ψ) φ' ψ') :
    TwoFactors f (BookCells.postCut φ σ) ψ φ' ψ' := by
  obtain ⟨τ, hτ⟩ := h
  exact ⟨τ ≫ (α_ Z Q X).inv, by rw [postCut_move, reassoc_of% hτ, frontMap_comp]⟩

/-- A cut between the steps of the first pair may be moved to the second of them. -/
theorem TwoFactors.moveBack {σ : path V ⟶ path (Q :: U'')} {ψ : path U'' ⊗ B ⟶ path (X :: W)}
    (h : TwoFactors f (BookCells.postCut φ σ) ψ φ' ψ') :
    TwoFactors f φ (BookCells.preCut σ ψ) φ' ψ' := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨τ ≫ (α_ Z Q X).hom, ?_⟩
  rw [← frontMap_comp, ← reassoc_of% hτ, postCut_move, Category.assoc, frontMap_comp,
    Iso.inv_hom_id]
  simp [frontMap, path]

/-- A cut between the steps of the second pair may be given to the second of them. -/
theorem TwoFactors.moveRight {σ : path V' ⟶ path (Q :: U'')}
    {ψ' : path U'' ⊗ B' ⟶ path (X' :: W)}
    (h : TwoFactors f φ ψ (BookCells.postCut φ' σ) ψ') :
    TwoFactors f φ ψ φ' (BookCells.preCut σ ψ') := by
  obtain ⟨τ, hτ⟩ := h
  exact ⟨(α_ Z' Q X').inv ≫ τ, by rw [hτ, postCut_move, Category.assoc, frontMap_comp]⟩

/-- A cut between the steps of the second pair may be given to the first of them. -/
theorem TwoFactors.moveRightBack {σ : path V' ⟶ path (Q :: U'')}
    {ψ' : path U'' ⊗ B' ⟶ path (X' :: W)}
    (h : TwoFactors f φ ψ φ' (BookCells.preCut σ ψ')) :
    TwoFactors f φ ψ (BookCells.postCut φ' σ) ψ' := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨(α_ Z' Q X').hom ≫ τ, ?_⟩
  rw [hτ, postCut_move, Category.assoc, frontMap_comp, Iso.inv_hom_id_assoc]

/-- A plain step before further edges is plain. -/
theorem before_plain (φ : path U ⊗ A ⟶ path V) (hA : N.mem A) (R : List C) :
    before N (U := U) (V := 𝟙_ C :: V) (plain φ) hA R = plain (before N φ hA R) := by
  simp only [before, rightCell, plain, path, List.cons_append, appIso_cons_inv, listObj]
  monoidal

end Plain

section Holes

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
  {g : G} {A : C} {P U V : List C}

/-- A plain step behind further edges is plain up to the unit of the action. -/
theorem carry_plain (φ : path U ⊗ A ⟶ path V) (hP : S.grading.component g (path P)) :
    carry S (P := P) (plain φ) hP = plain (behind P φ) ≫ ε (S.action.F g) ▷ path (P ++ V) := by
  have hu : (S.braiding g (path P) hP (𝟙_ C)).hom =
      (ρ_ (path P)).hom ≫ (λ_ (path P)).inv ≫ ε (S.action.F g) ▷ path P := by
    rw [← reassoc_of% S.braiding_unit_right g (path P) hP, ← comp_whiskerRight,
      Functor.Monoidal.η_ε]
    simp
  rw [plain, plain, behind_eq]
  calc _ = (appIso _ P U).hom ▷ A ≫ (α_ (path P) (path U) A).hom ≫ path P ◁ φ ≫
        path P ◁ (λ_ (path V)).inv ≫ (α_ (path P) (𝟙_ C) (path V)).inv ≫
        (S.braiding g (path P) hP (𝟙_ C)).hom ▷ path V ≫ (α_ _ (path P) (path V)).hom ≫
        (S.action.F g).obj (𝟙_ C) ◁ (appIso _ P V).inv := by
        simp [carry, carryCell, path]
    _ = (appIso _ P U).hom ▷ A ⊗≫ path P ◁ φ ⊗≫
        (ε (S.action.F g) ▷ (path P ⊗ path V) ≫
          (S.action.F g).obj (𝟙_ C) ◁ (appIso (fun x : C => x) P V).inv) ⊗≫ 𝟙 _ := by
        rw [hu]; simp only [path]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [leftCell, path, listObj]
        monoidal

end Holes

end DefectTQFT.BookCells

end
