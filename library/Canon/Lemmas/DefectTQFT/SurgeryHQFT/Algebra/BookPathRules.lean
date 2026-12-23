/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPaths
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.Transpose

/-!
# Exchanges and flips inside a longer path

An exchange or a flip of two cells holds also behind and before further edges.  A cell before an
edge and then before further ones is the cell before all of them, and being behind an edge
commutes with being before others.

## Main results

* `DefectTQFT.BookCells.behind_exchange`, `before_exchange`, `behind_flip`, `before_flip`.
* `DefectTQFT.BookCells.crossFront_sweep`: the crossing passes a cell behind both things.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

section Plain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  {A A' B B' : C} {U V V' W : List C}

/-- Objects acted on before a cell behind further edges may be acted on behind them. -/
theorem whiskerLeft_behind (P : List C) (f : B ⟶ A) (φ : path U ⊗ A ⟶ path V) :
    path (P ++ U) ◁ f ≫ behind P φ = behind P (path U ◁ f ≫ φ) := by
  induction P with
  | nil => rfl
  | cons p P ih =>
    rw [behind_cons, behind_cons, ← ih]
    change (p ⊗ path (P ++ U)) ◁ f ≫ _ = _
    simp only [leftCell]
    monoidal

/-- An exchange holds behind further edges. -/
theorem behind_exchange (P : List C) {φ : path U ⊗ A ⟶ path V} {ψ : path V ⊗ B ⟶ path W}
    {ψ' : path U ⊗ B ⟶ path V'} {φ' : path V' ⊗ A ⟶ path W} {b : A ⊗ B ⟶ B ⊗ A}
    (h : pairCell φ ψ = path U ◁ b ≫ pairCell ψ' φ') :
    pairCell (behind P φ) (behind P ψ) =
      path (P ++ U) ◁ b ≫ pairCell (behind P ψ') (behind P φ') := by
  rw [← behind_pairCell, ← behind_pairCell, whiskerLeft_behind, h]

/-- Objects acted on before a cell before further edges may be acted on before them. -/
theorem whiskerLeft_before (f : B ⟶ A) (φ : path U ⊗ A ⟶ path V) (hA : N.mem A)
    (hB : N.mem B) (R : List C) :
    path (U ++ R) ◁ f ≫ before N φ hA R = before N (path U ◁ f ≫ φ) hB R := by
  have hn : path R ◁ f ≫ (N.β A hA (path R)).inv = (N.β B hB (path R)).inv ≫ f ▷ path R := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (N.natural_left hB hA f (path R)).symm
  calc _ = (appIso _ U R).hom ▷ B ≫ ((path U ⊗ path R) ◁ f ≫ rightCell N φ hA (path R)) ≫
        (appIso _ V R).inv := by
        simp only [before, Category.assoc]
        rw [whisker_exchange_assoc]
    _ = (appIso _ U R).hom ▷ B ≫ (𝟙 _ ⊗≫ path U ◁ (path R ◁ f ≫ (N.β A hA (path R)).inv) ⊗≫
        φ ▷ path R ⊗≫ 𝟙 _) ≫ (appIso _ V R).inv := by
        simp only [rightCell]; monoidal
    _ = _ := by rw [hn]; simp only [before, rightCell]; monoidal

/-- An exchange holds before further edges. -/
theorem before_exchange {φ : path U ⊗ A ⟶ path V} {ψ : path V ⊗ B ⟶ path W}
    {ψ' : path U ⊗ B ⟶ path V'} {φ' : path V' ⊗ A ⟶ path W} {b : A ⊗ B ⟶ B ⊗ A}
    (h : pairCell φ ψ = path U ◁ b ≫ pairCell ψ' φ') (hA : N.mem A) (hB : N.mem B) (R : List C) :
    pairCell (before N φ hA R) (before N ψ hB R) =
      path (U ++ R) ◁ b ≫ pairCell (before N ψ' hB R) (before N φ' hA R) := by
  rw [← before_pairCell, ← before_pairCell, whiskerLeft_before N b _ _ (N.tensor_mem hA hB)]
  congr 1

/-- An object passes the unit trivially. -/
theorem β_inv_unit (hA : N.mem A) : (N.β A hA (𝟙_ C)).inv = (λ_ A).hom ≫ (ρ_ A).inv := by
  rw [← cancel_epi (N.β A hA (𝟙_ C)).hom, Iso.hom_inv_id, N.β_unit_right A hA]
  simp

/-- A cell before an edge and then before others, one edge pushed to two. -/
theorem before_before_one {u v v' q : C} (φ : path [u] ⊗ A ⟶ path [v, v']) (hA : N.mem A)
    (R : List C) :
    before N (U := [u, q]) (V := [v, v', q]) (before N φ hA [q]) hA R =
      before N φ hA (q :: R) := by
  simp only [before, rightCell, path, List.cons_append, List.nil_append, appIso_cons_hom,
    appIso_cons_inv, appIso_nil_hom, appIso_nil_inv, β_inv_tensor_right, β_inv_unit]
  monoidal

/-- A cell before an edge and then before others, two edges pushed to one. -/
theorem before_before_two {u u' v q : C} (φ : path [u, u'] ⊗ A ⟶ path [v]) (hA : N.mem A)
    (R : List C) :
    before N (U := [u, u', q]) (V := [v, q]) (before N φ hA [q]) hA R =
      before N φ hA (q :: R) := by
  simp only [before, rightCell, path, List.cons_append, List.nil_append, appIso_cons_hom,
    appIso_cons_inv, appIso_nil_hom, appIso_nil_inv, β_inv_tensor_right, β_inv_unit]
  monoidal

/-- Behind an edge and before others, in either order. -/
theorem before_behind (p : C) (φ : path U ⊗ A ⟶ path V) (hA : N.mem A) (R : List C) :
    before N (U := p :: U) (V := p :: V) (leftCell φ p) hA R =
      leftCell (before N φ hA R) p := by
  simp only [before, leftCell, rightCell, path, List.cons_append, appIso_cons_hom,
    appIso_cons_inv]
  monoidal

variable {k : Type w} [Semiring k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {d : k}

/-- A multiple behind further edges. -/
theorem behind_smul (P : List C) (φ : path U ⊗ A ⟶ path V) :
    behind P (d • φ) = d • behind P φ := by
  induction P with
  | nil => rfl
  | cons p P ih => simp [behind_cons, ih, leftCell]

/-- A flip holds behind further edges. -/
theorem behind_flip (P : List C) {φ : path U ⊗ A ⟶ path V} {ψ : path V ⊗ B ⟶ path W}
    {φ' : path U ⊗ A' ⟶ path V'} {ψ' : path V' ⊗ B' ⟶ path W} {f : A' ⊗ B' ⟶ A ⊗ B}
    (h : path U ◁ f ≫ pairCell φ ψ = d • pairCell φ' ψ') :
    path (P ++ U) ◁ f ≫ pairCell (behind P φ) (behind P ψ) =
      d • pairCell (behind P φ') (behind P ψ') := by
  rw [← behind_pairCell, ← behind_pairCell, whiskerLeft_behind, h, behind_smul]

/-- A flip holds before further edges. -/
theorem before_flip {φ : path U ⊗ A ⟶ path V} {ψ : path V ⊗ B ⟶ path W}
    {φ' : path U ⊗ A' ⟶ path V'} {ψ' : path V' ⊗ B' ⟶ path W} {f : A' ⊗ B' ⟶ A ⊗ B}
    (h : path U ◁ f ≫ pairCell φ ψ = d • pairCell φ' ψ') (hA : N.mem A) (hB : N.mem B)
    (hA' : N.mem A') (hB' : N.mem B') (R : List C) :
    path (U ++ R) ◁ f ≫ pairCell (before N φ hA R) (before N ψ hB R) =
      d • pairCell (before N φ' hA' R) (before N ψ' hB' R) := by
  rw [← before_pairCell, ← before_pairCell,
    whiskerLeft_before N f _ _ (N.tensor_mem hA' hB')]
  simp [before, rightCell, h, MonoidalLinear.smul_whiskerRight, Linear.comp_smul,
    Linear.smul_comp]

end Plain

section Holes

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
  {g h : G} {A Z X : C} {U V : List C}

/-- A cell with a hole behind an edge and before others, in either order. -/
theorem before_carry {p : C} (ψ : path U ⊗ A ⟶ path (X :: V)) (hA : S.grading.component 1 A)
    (hP : S.grading.component g (path [p])) (R : List C) :
    before (.ofCrossed S) (carry S (P := [p]) ψ hP) hA R =
      carry S (P := [p]) (before (.ofCrossed S) ψ hA R) hP := by
  let J : path ([p] ++ (U ++ R)) ⊗ A ⟶ path [p] ⊗ (X ⊗ (path V ⊗ path R)) :=
    (appIso _ [p] (U ++ R)).hom ▷ A ⊗≫
      path [p] ◁ ((appIso _ U R).hom ▷ A ≫ rightCell (.ofCrossed S) ψ hA (path R) ≫
        (α_ X (path V) (path R)).hom)
  calc _ = J ⊗≫ ((S.braiding g (path [p]) hP X).hom ▷ (path V ⊗ path R) ≫
        ((S.action.F g).obj X ⊗ path [p]) ◁ (appIso (fun x : C => x) V R).inv) ⊗≫
          𝟙 ((S.action.F g).obj X ⊗ (p ⊗ path (V ++ R))) := by
        simp only [J, before, carry, carryCell, rightCell, path, List.cons_append, List.nil_append,
          appIso_cons_hom, appIso_cons_inv, appIso_nil_hom, appIso_nil_inv]
        monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [J, before, carry, carryCell, rightCell, path, List.cons_append, List.nil_append,
          appIso_cons_hom, appIso_cons_inv, appIso_nil_hom, appIso_nil_inv]
        monoidal

/-- The crossing passes a cell behind the two things that cross. -/
@[reassoc]
theorem crossFront_sweep (hZ : S.grading.component g Z) (φ : path U ⊗ A ⟶ path V) (R : C) :
    sweep (leftCell (leftCell φ ((S.action.F h).obj X)) Z) R ≫ crossFront S hZ X h V ▷ R =
      crossFront S hZ X h U ▷ (A ⊗ R) ≫
        sweep (leftCell (leftCell φ Z) ((S.action.F (g * h)).obj X)) R := by
  calc _ = 𝟙 _ ⊗≫ ((Z ⊗ (S.action.F h).obj X) ◁ φ ≫ holeCrossing S hZ X h ▷ path V) ▷ R ⊗≫
        𝟙 _ := by simp only [sweep, leftCell, crossFront]; monoidal
    _ = _ := by
        rw [whisker_exchange]
        simp only [sweep, leftCell, crossFront]; monoidal

end Holes

end DefectTQFT.BookCells
