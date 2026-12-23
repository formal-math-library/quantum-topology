/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutRules
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.UnitBraiding

/-!
# Cuts on the edges of two neighbouring cells

A cut of the path before or after a cell joins what the cell leaves behind.  A factorisation of
two steps passes a cut before the first and one after the second, a cut between two steps may be
given to either, and a cut passes the edges in front of a cell and those behind it.

## Main definitions

* `DefectTQFT.BookCells.preCut`, `postCut`: a cell with a cut before it, after it.
* `DefectTQFT.BookCells.cutBefore`, `cutCarry`: a cut before further edges, behind others.

## Main results

* `DefectTQFT.BookCells.preCut_twoSteps`, `postCut_twoSteps`, `postCut_move`: the moves.
* `DefectTQFT.BookCells.cut_twoSteps`: a flip that creates a cut edge.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous
open Functor.LaxMonoidal Functor.OplaxMonoidal
open DefectTQFT.BookCells.Run (twoSteps frontMap)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

section Plain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  {A A' B B' Q Z Z' X X' : C} {U U' U'' V V' W W' : List C}

/-- A cell after a cut of its path. -/
def preCut (σ : path U ⟶ path (Q :: U')) (φ : path U' ⊗ A ⟶ path (Z :: V)) :
    path U ⊗ A ⟶ path ((Q ⊗ Z) :: V) :=
  σ ▷ A ≫ (α_ Q (path U') A).hom ≫ Q ◁ φ ≫ (α_ Q Z (path V)).inv

/-- A cell before a cut of its path. -/
def postCut (φ : path U ⊗ A ⟶ path (Z :: V)) (σ : path V ⟶ path (Q :: V')) :
    path U ⊗ A ⟶ path ((Z ⊗ Q) :: V') :=
  φ ≫ Z ◁ σ ≫ (α_ Z Q (path V')).inv

/-- A cut before further edges. -/
def cutBefore (σ : path U ⟶ path (Q :: U')) (R : List C) :
    path (U ++ R) ⟶ path (Q :: (U' ++ R)) :=
  (appIso _ U R).hom ≫ σ ▷ path R ≫ (α_ Q (path U') (path R)).hom ≫ Q ◁ (appIso _ U' R).inv

/-- Two steps pass a cut before the first. -/
theorem preCut_twoSteps {φ : path U ⊗ A ⟶ path (Z :: V)} {ψ : path V ⊗ B ⟶ path (X :: W)}
    {φ' : path U ⊗ A' ⟶ path (Z' :: V')} {ψ' : path V' ⊗ B' ⟶ path (X' :: W)}
    {f : A' ⊗ B' ⟶ A ⊗ B} {τ : Z' ⊗ X' ⟶ Z ⊗ X}
    (h : path U ◁ f ≫ twoSteps φ ψ = twoSteps φ' ψ' ≫ frontMap τ W)
    (σ : path U'' ⟶ path (Q :: U)) :
    path U'' ◁ f ≫ twoSteps (preCut σ φ) ψ =
      twoSteps (preCut σ φ') ψ' ≫
        frontMap ((α_ Q Z' X').hom ≫ Q ◁ τ ≫ (α_ Q Z X).inv) W := by
  calc _ = 𝟙 _ ⊗≫ (path U'' ◁ f ≫ σ ▷ (A ⊗ B)) ⊗≫ Q ◁ twoSteps φ ψ ⊗≫ 𝟙 _ := by
        simp only [preCut, twoSteps, pairCell, behind_cons, behind_nil, leftCell, path, listObj]
        monoidal
    _ = 𝟙 _ ⊗≫ σ ▷ (A' ⊗ B') ⊗≫ Q ◁ (path U ◁ f ≫ twoSteps φ ψ) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; simp only [path, listObj]; monoidal
    _ = _ := by
        rw [h]
        simp only [preCut, twoSteps, pairCell, behind_cons, behind_nil, leftCell, frontMap, path,
          listObj]
        monoidal

/-- Two steps pass a cut after the second. -/
theorem postCut_twoSteps {φ : path U ⊗ A ⟶ path (Z :: V)} {ψ : path V ⊗ B ⟶ path (X :: W)}
    {φ' : path U ⊗ A' ⟶ path (Z' :: V')} {ψ' : path V' ⊗ B' ⟶ path (X' :: W)}
    {f : A' ⊗ B' ⟶ A ⊗ B} {τ : Z' ⊗ X' ⟶ Z ⊗ X}
    (h : path U ◁ f ≫ twoSteps φ ψ = twoSteps φ' ψ' ≫ frontMap τ W)
    (σ : path W ⟶ path (Q :: W')) :
    path U ◁ f ≫ twoSteps φ (postCut ψ σ) =
      twoSteps φ' (postCut ψ' σ) ≫
        frontMap ((α_ Z' X' Q).inv ≫ τ ▷ Q ≫ (α_ Z X Q).hom) W' := by
  calc _ = 𝟙 _ ⊗≫ (path U ◁ f ≫ twoSteps φ ψ) ⊗≫ (Z ⊗ X) ◁ σ ⊗≫ 𝟙 _ := by
        simp only [postCut, twoSteps, pairCell, behind_cons, behind_nil, leftCell, path, listObj]
        monoidal
    _ = 𝟙 _ ⊗≫ twoSteps φ' ψ' ⊗≫ (τ ▷ path W ≫ (Z ⊗ X) ◁ σ) ⊗≫ 𝟙 _ := by
        rw [h]; simp only [frontMap, path, listObj]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [postCut, twoSteps, pairCell, behind_cons, behind_nil, leftCell, frontMap, path,
          listObj]
        monoidal

/-- A cut between two steps may be given to either. -/
theorem postCut_move (φ : path U ⊗ A ⟶ path (Z :: V)) (σ : path V ⟶ path (Q :: V'))
    (ψ : path V' ⊗ B ⟶ path (X :: W)) :
    twoSteps (postCut φ σ) ψ = twoSteps φ (preCut σ ψ) ≫ frontMap (α_ Z Q X).inv W := by
  simp only [postCut, preCut, twoSteps, pairCell, behind_cons, behind_nil, leftCell, frontMap,
    path, listObj]
  monoidal

/-- **A flip that creates a cut edge between its two cells**, as a factorisation of two steps. -/
theorem cut_twoSteps {φ : path U ⊗ A ⟶ path V} {σ : path V ⟶ path (Q :: V')}
    {ψ : path V' ⊗ B ⟶ path W} {φ' : path U ⊗ A' ⟶ path U'} {ψ' : path U' ⊗ B' ⟶ path W}
    {f : A' ⊗ B' ⟶ A ⊗ B} {ω : 𝟙_ C ⟶ Q}
    (h : path U ◁ f ≫ pairCell (φ ≫ σ) (leftCell ψ Q) =
      pairCell φ' ψ' ≫ (λ_ (path W)).inv ≫ ω ▷ path W) :
    ∃ τ, path U ◁ f ≫
        twoSteps (postCut (φ ≫ (λ_ (path V)).inv) σ) (ψ ≫ (λ_ (path W)).inv) =
      twoSteps (φ' ≫ (λ_ (path U')).inv) (ψ' ≫ (λ_ (path W)).inv) ≫ frontMap τ W := by
  refine ⟨((λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ ω) ▷ 𝟙_ C, ?_⟩
  calc _ = 𝟙 _ ⊗≫ (path U ◁ f ≫ pairCell (φ ≫ σ) (leftCell ψ Q)) ⊗≫
        𝟙 ((𝟙_ C ⊗ Q) ⊗ (𝟙_ C ⊗ path W)) := by
        simp only [postCut, twoSteps, pairCell, behind_cons, behind_nil, leftCell, path, listObj]
        monoidal
    _ = _ := by
        rw [h]
        simp only [twoSteps, pairCell, behind_cons, behind_nil, leftCell, frontMap, path, listObj]
        monoidal

/-- A cell after a cut, both before further edges. -/
theorem before_preCut (σ : path U ⟶ path (Q :: U')) (φ : path U' ⊗ A ⟶ path (Z :: V))
    (hA : N.mem A) (R : List C) :
    before N (preCut σ φ) hA R = preCut (cutBefore σ R) (before N φ hA R) := by
  calc _ = 𝟙 _ ⊗≫ (appIso (fun x : C => x) U R).hom ▷ A ⊗≫
        (path U ◁ (N.β A hA (path R)).inv ≫ σ ▷ (A ⊗ path R)) ⊗≫ Q ◁ φ ▷ path R ⊗≫
        (Q ⊗ Z) ◁ (appIso (fun x : C => x) V R).inv ⊗≫
        𝟙 ((Q ⊗ Z) ⊗ path (V ++ R)) := by
        simp only [before, rightCell, preCut, path, List.cons_append, appIso_cons_inv, listObj]
        monoidal
    _ = 𝟙 _ ⊗≫ (appIso (fun x : C => x) U R).hom ▷ A ⊗≫ σ ▷ (path R ⊗ A) ⊗≫
        Q ◁ (((appIso (fun x : C => x) U' R).inv ≫ (appIso _ U' R).hom) ▷ A ≫
          (α_ _ _ _).hom ≫ path U' ◁ (N.β A hA (path R)).inv) ⊗≫ Q ◁ φ ▷ path R ⊗≫
        (Q ⊗ Z) ◁ (appIso (fun x : C => x) V R).inv ⊗≫
        𝟙 ((Q ⊗ Z) ⊗ path (V ++ R)) := by
        rw [whisker_exchange, Iso.inv_hom_id]
        simp only [path, listObj]; monoidal
    _ = _ := by
        simp only [before, rightCell, preCut, cutBefore, path, List.cons_append, appIso_cons_inv,
          listObj]
        monoidal

/-- A cell before a cut, both before further edges. -/
theorem before_postCut (φ : path U ⊗ A ⟶ path (Z :: V)) (σ : path V ⟶ path (Q :: V'))
    (hA : N.mem A) (R : List C) :
    before N (postCut φ σ) hA R = postCut (before N φ hA R) (cutBefore σ R) := by
  calc _ = (appIso (fun x : C => x) U R).hom ▷ A ⊗≫ rightCell N φ hA (path R) ⊗≫
        Z ◁ σ ▷ path R ⊗≫ (Z ⊗ Q) ◁ (appIso (fun x : C => x) V' R).inv ⊗≫
        𝟙 ((Z ⊗ Q) ⊗ path (V' ++ R)) := by
        simp only [before, rightCell, postCut, path, List.cons_append, appIso_cons_inv, listObj]
        monoidal
    _ = (appIso (fun x : C => x) U R).hom ▷ A ⊗≫ rightCell N φ hA (path R) ⊗≫
        Z ◁ (((appIso (fun x : C => x) V R).inv ≫ (appIso _ V R).hom) ≫ σ ▷ path R) ⊗≫
        (Z ⊗ Q) ◁ (appIso (fun x : C => x) V' R).inv ⊗≫
        𝟙 ((Z ⊗ Q) ⊗ path (V' ++ R)) := by
        rw [Iso.inv_hom_id]; monoidal
    _ = _ := by
        simp only [before, rightCell, postCut, cutBefore, path, List.cons_append, appIso_cons_inv,
          listObj]
        monoidal

end Plain

section Holes

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
  {g : G} {A A' B B' Q Q' Z X : C} {P U U' V V' W : List C}

/-- A cut behind further edges, what is cut off carried past them. -/
def cutCarry (σ : path U ⟶ path (Q :: U')) (hP : S.grading.component g (path P)) :
    path (P ++ U) ⟶ path ((S.action.F g).obj Q :: (P ++ U')) :=
  (appIso _ P U).hom ≫ path P ◁ σ ≫ (α_ (path P) Q (path U')).inv ≫
    (S.braiding g (path P) hP Q).hom ▷ path U' ≫ (α_ _ (path P) (path U')).hom ≫
    (S.action.F g).obj Q ◁ (appIso _ P U').inv

/-- The crossed braiding past two objects is one after the other. -/
theorem braiding_pair (hP : S.grading.component g (path P)) (X Y : C) :
    (S.braiding g (path P) hP (X ⊗ Y)).hom =
      (α_ (path P) X Y).inv ≫ (S.braiding g (path P) hP X).hom ▷ Y ≫ (α_ _ _ _).hom ≫
        (S.action.F g).obj X ◁ (S.braiding g (path P) hP Y).hom ≫ (α_ _ _ _).inv ≫
          μ (S.action.F g) X Y ▷ path P := by
  have := S.hexagon_forward g (path P) hP X Y
  rw [Iso.eq_inv_comp]
  rw [← cancel_mono (δ (S.action.F g) X Y ▷ path P)]
  rw [← cancel_mono (α_ ((S.action.F g).obj X) ((S.action.F g).obj Y) (path P)).hom]
  simpa [← comp_whiskerRight] using this

/-- A cell after a cut, both behind further edges. -/
theorem carry_preCut (σ : path U ⟶ path (Q :: U')) (φ : path U' ⊗ A ⟶ path (Z :: V))
    (hP : S.grading.component g (path P)) :
    carry S (preCut σ φ) hP =
      preCut (cutCarry S σ hP) (carry S φ hP) ≫ μ (S.action.F g) Q Z ▷ path (P ++ V) := by
  let FQ := (S.action.F g).obj Q
  let b : ∀ Y : C, path P ⊗ Y ⟶ (S.action.F g).obj Y ⊗ path P :=
    fun Y => (S.braiding g (path P) hP Y).hom
  let a : path (P ++ U') ⟶ path P ⊗ path U' := (appIso (fun x : C => x) P U').hom
  let a' : path P ⊗ path U' ⟶ path (P ++ U') := (appIso (fun x : C => x) P U').inv
  calc _ = (appIso (fun x : C => x) P U).hom ▷ A ⊗≫ path P ◁ σ ▷ A ⊗≫
        (path P ⊗ Q) ◁ φ ⊗≫ (α_ (path P) Q Z).inv ▷ path V ⊗≫
        ((b Q ▷ Z) ⊗≫ FQ ◁ b Z ⊗≫ μ (S.action.F g) Q Z ▷ path P) ▷ path V ⊗≫
        (S.action.F g).obj (Q ⊗ Z) ◁ (appIso (fun x : C => x) P V).inv ⊗≫
        𝟙 ((S.action.F g).obj (Q ⊗ Z) ⊗ path (P ++ V)) := by
        simp only [carry, carryCell, preCut, braiding_pair S hP, b, FQ, path, listObj]
        monoidal
    _ = (appIso (fun x : C => x) P U).hom ▷ A ⊗≫ path P ◁ σ ▷ A ⊗≫
        ((path P ⊗ Q) ◁ φ ≫ b Q ▷ (Z ⊗ path V)) ⊗≫ FQ ◁ b Z ▷ path V ⊗≫
        (μ (S.action.F g) Q Z ▷ (path P ⊗ path V) ≫
          (S.action.F g).obj (Q ⊗ Z) ◁ (appIso (fun x : C => x) P V).inv) ⊗≫
        𝟙 ((S.action.F g).obj (Q ⊗ Z) ⊗ path (P ++ V)) := by monoidal
    _ = (appIso (fun x : C => x) P U).hom ▷ A ⊗≫ path P ◁ σ ▷ A ⊗≫
        b Q ▷ (path U' ⊗ A) ⊗≫ (FQ ◁ (a' ≫ a)) ▷ A ⊗≫ (FQ ⊗ path P) ◁ φ ⊗≫
        FQ ◁ b Z ▷ path V ⊗≫
        (FQ ⊗ (S.action.F g).obj Z) ◁ (appIso (fun x : C => x) P V).inv ⊗≫
        μ (S.action.F g) Q Z ▷ path (P ++ V) := by
        rw [← whisker_exchange, show a' ≫ a = 𝟙 _ from Iso.inv_hom_id _,
          whisker_exchange (b Q)]
        monoidal
    _ = _ := by
        simp only [carry, carryCell, preCut, cutCarry, b, FQ, a, a', path, listObj]
        monoidal

/-- A cell before a cut, both behind further edges. -/
theorem carry_postCut (φ : path U ⊗ A ⟶ path (Z :: V)) (σ : path V ⟶ path (Q :: V'))
    (hP : S.grading.component g (path P)) :
    carry S (postCut φ σ) hP =
      postCut (carry S φ hP) (cutCarry S σ hP) ≫ μ (S.action.F g) Z Q ▷ path (P ++ V') := by
  let FZ := (S.action.F g).obj Z
  let b : ∀ Y : C, path P ⊗ Y ⟶ (S.action.F g).obj Y ⊗ path P :=
    fun Y => (S.braiding g (path P) hP Y).hom
  let a : path (P ++ V) ⟶ path P ⊗ path V := (appIso (fun x : C => x) P V).hom
  let a' : path P ⊗ path V ⟶ path (P ++ V) := (appIso (fun x : C => x) P V).inv
  calc _ = (appIso (fun x : C => x) P U).hom ▷ A ⊗≫ path P ◁ φ ⊗≫
        ((path P ⊗ Z) ◁ σ ≫ b Z ▷ (Q ⊗ path V')) ⊗≫ FZ ◁ b Q ▷ path V' ⊗≫
        (μ (S.action.F g) Z Q ▷ (path P ⊗ path V') ≫
          (S.action.F g).obj (Z ⊗ Q) ◁ (appIso (fun x : C => x) P V').inv) ⊗≫
        𝟙 ((S.action.F g).obj (Z ⊗ Q) ⊗ path (P ++ V')) := by
        simp only [carry, carryCell, postCut, braiding_pair S hP, b, FZ, path, listObj]
        monoidal
    _ = (appIso (fun x : C => x) P U).hom ▷ A ⊗≫ path P ◁ φ ⊗≫ b Z ▷ path V ⊗≫
        FZ ◁ (a' ≫ a) ⊗≫ (FZ ⊗ path P) ◁ σ ⊗≫ FZ ◁ b Q ▷ path V' ⊗≫
        (FZ ⊗ (S.action.F g).obj Q) ◁ (appIso (fun x : C => x) P V').inv ⊗≫
        μ (S.action.F g) Z Q ▷ path (P ++ V') := by
        rw [← whisker_exchange, show a' ≫ a = 𝟙 _ from Iso.inv_hom_id _,
          whisker_exchange (b Z)]
        monoidal
    _ = _ := by
        simp only [carry, carryCell, postCut, cutCarry, b, FZ, a, a', path, listObj]
        monoidal

/-- **A cut behind an edge is carried past it**: a pair of cells with the cut left behind the edge
gives the pair with it in front. -/
theorem carry_behind_cut {p : C} (hp : S.grading.component g (path [p]))
    {φ : path U ⊗ A ⟶ path (p :: V)} {σ : path V ⟶ path (Q :: V')}
    {ψ : path V' ⊗ B ⟶ path W} {rhs : path U ⊗ (A' ⊗ B') ⟶ path (p :: W)}
    {f : A' ⊗ B' ⟶ A ⊗ B} {ω : 𝟙_ C ⟶ Q}
    (h : path U ◁ f ≫ pairCell (φ ≫ p ◁ σ) (leftCell (leftCell ψ Q) p) =
      rhs ≫ p ◁ ((λ_ (path W)).inv ≫ ω ▷ path W)) :
    path U ◁ f ≫ pairCell (φ ≫ cutCarry S σ hp) (leftCell (leftCell ψ p) ((S.action.F g).obj Q)) =
      rhs ≫ (λ_ (path (p :: W))).inv ≫
        (ε (S.action.F g) ≫ (S.action.F g).map ω) ▷ path (p :: W) := by
  let FQ := (S.action.F g).obj Q
  let b : ∀ Y : C, path [p] ⊗ Y ⟶ (S.action.F g).obj Y ⊗ path [p] :=
    fun Y => (S.braiding g (path [p]) hp Y).hom
  have hω : path [p] ◁ ω ≫ b Q = (ρ_ (path [p])).hom ≫ (λ_ (path [p])).inv ≫
      (ε (S.action.F g) ≫ (S.action.F g).map ω) ▷ path [p] := by
    rw [S.braiding_naturality_right g (path [p]) hp ω,
      ← reassoc_of% S.braiding_unit_right g (path [p]) hp]
    rw [← comp_whiskerRight, Functor.Monoidal.η_ε_assoc]
  calc _ = 𝟙 _ ⊗≫ path U ◁ f ⊗≫ φ ▷ B ⊗≫ p ◁ σ ▷ B ⊗≫
        (b Q ▷ (path V' ⊗ B) ≫ (FQ ⊗ path [p]) ◁ ψ) ⊗≫ 𝟙 (FQ ⊗ (p ⊗ path W)) := by
        simp only [cutCarry, pairCell, leftCell, b, FQ, path, List.cons_append,
          List.nil_append, appIso_cons_hom, appIso_cons_inv, appIso_nil_hom, appIso_nil_inv,
          listObj]
        monoidal
    _ = 𝟙 _ ⊗≫ (path U ◁ f ≫ pairCell (φ ≫ p ◁ σ) (leftCell (leftCell ψ Q) p)) ⊗≫
        b Q ▷ path W ⊗≫ 𝟙 (FQ ⊗ (p ⊗ path W)) := by
        rw [← whisker_exchange]
        simp only [pairCell, leftCell, b, FQ, path, listObj]
        monoidal
    _ = rhs ⊗≫ (path [p] ◁ ω ≫ b Q) ▷ path W ⊗≫ 𝟙 (FQ ⊗ (p ⊗ path W)) := by
        rw [h]; simp only [b, FQ, path, listObj]; monoidal
    _ = _ := by
        rw [hω]; simp only [FQ, path, listObj]; monoidal

end Holes

end DefectTQFT.BookCells

end
