/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Autonomous.ListTensor
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCells

/-!
# Cells at a place of a path

A path is a list of edges, its object the product of their colours nested to the right.  A cell
on some edges acts on a longer path behind a list of edges and before another; a cell with a hole
lets what it leaves behind pass the edges in front of it.  What is left behind by holes is at the
front of the list.

## Main definitions

* `DefectTQFT.BookCells.path`: the object of a path.
* `DefectTQFT.BookCells.before`: a cell before further edges.
* `DefectTQFT.BookCells.behind`: a cell behind further edges.
* `DefectTQFT.BookCells.carry`: a cell with a hole behind further edges.
* `DefectTQFT.BookCells.sweep`: a cell applied to the first of several objects.
* `DefectTQFT.BookCells.crossFront`: two things left behind cross.

## Main results

* `DefectTQFT.BookCells.path_interchange`, `carry_interchange`, `hole_interchange`: cells at
  separate places commute.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

/-! ### Cells without holes -/

section Plain

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The object of a path. -/
abbrev path (l : List C) : C := listObj (fun x => x) l

variable (N : NeutralBraiding C) {A B : C} {U V W R R' : List C}

/-- A cell before further edges. -/
def before (φ : path U ⊗ A ⟶ path V) (hA : N.mem A) (R : List C) :
    path (U ++ R) ⊗ A ⟶ path (V ++ R) :=
  (appIso _ U R).hom ▷ A ≫ rightCell N φ hA (path R) ≫ (appIso _ V R).inv

/-- A cell behind further edges. -/
def behind : (P : List C) → (path R ⊗ A ⟶ path R') → (path (P ++ R) ⊗ A ⟶ path (P ++ R'))
  | [], φ => φ
  | p :: P, φ => leftCell (behind P φ) p

/-- Behind no further edges. -/
@[simp] theorem behind_nil (φ : path R ⊗ A ⟶ path R') : behind [] φ = φ := rfl

/-- Behind one more edge. -/
theorem behind_cons (p : C) (P : List C) (φ : path R ⊗ A ⟶ path R') :
    behind (p :: P) φ = leftCell (behind P φ) p := rfl

/-- A cell behind further edges is the cell beside their product. -/
theorem behind_eq (P : List C) (φ : path R ⊗ A ⟶ path R') :
    behind P φ = (appIso _ P R).hom ▷ A ≫ leftCell φ (path P) ≫ (appIso _ P R').inv := by
  induction P with
  | nil => simp [leftCell]
  | cons p P ih =>
    rw [behind_cons, ih, appIso_cons_hom, appIso_cons_inv]
    simp only [leftCell]
    monoidal

/-- One cell after another behind further edges. -/
theorem behind_pairCell (P : List C) {R'' : List C} (φ : path R ⊗ A ⟶ path R')
    (ψ : path R' ⊗ B ⟶ path R'') :
    behind P (pairCell φ ψ) = pairCell (behind P φ) (behind P ψ) := by
  induction P with
  | nil => rfl
  | cons p P ih => rw [behind_cons, ih, leftCell_pairCell]; rfl

/-- One cell after another before further edges. -/
theorem before_pairCell (φ : path U ⊗ A ⟶ path V) (ψ : path V ⊗ B ⟶ path W) (hA : N.mem A)
    (hB : N.mem B) (R : List C) :
    before N (pairCell φ ψ) (N.tensor_mem hA hB) R =
      pairCell (before N φ hA R) (before N ψ hB R) := by
  rw [before, rightCell_pairCell N φ ψ hA hB]
  simp [before, pairCell]

/-- Objects acted on before a cell commute with it. -/
theorem whiskerLeft_pairCell {B' : C} (φ : path U ⊗ A ⟶ path V) (ψ : path V ⊗ B ⟶ path W)
    (g : B' ⟶ B) :
    path U ◁ (A ◁ g) ≫ pairCell φ ψ = pairCell φ (path V ◁ g ≫ ψ) := by
  simp only [pairCell]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]

/-- **Cells at separate places of a path commute**, up to the braiding of their objects. -/
theorem path_interchange (φ : path U ⊗ A ⟶ path V) (ψ : path R ⊗ B ⟶ path R') (hA : N.mem A) :
    pairCell (before N φ hA R) (behind V ψ) =
      path (U ++ R) ◁ (N.β A hA B).hom ≫ pairCell (behind U ψ) (before N φ hA R') := by
  have h := interchange N φ ψ hA
  rw [behind_eq, behind_eq]
  calc _ = (appIso _ U R).hom ▷ (A ⊗ B) ≫ pairCell (rightCell N φ hA (path R))
        (leftCell ψ (path V)) ≫ (appIso _ V R').inv := by
        simp [pairCell, before]
    _ = _ := by
        rw [h]
        simp only [pairCell, before, comp_whiskerRight, Category.assoc,
          ← associator_inv_naturality_left_assoc]
        rw [whisker_exchange_assoc]
        simp

end Plain

/-! ### Applying a cell to the first of several objects -/

section Sweep

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (N : NeutralBraiding C)
  {A B U V W : C}

/-- A cell applied to the first of several objects. -/
def sweep (φ : U ⊗ A ⟶ V) (R : C) : U ⊗ (A ⊗ R) ⟶ V ⊗ R :=
  (α_ U A R).inv ≫ φ ▷ R

/-- Two objects exchanged in front of further ones. -/
def swapFront (hA : N.mem A) (B R : C) : A ⊗ (B ⊗ R) ⟶ B ⊗ (A ⊗ R) :=
  (α_ A B R).inv ≫ (N.β A hA B).hom ▷ R ≫ (α_ B A R).hom

/-- Two objects exchanged back. -/
def swapFrontInv (hA : N.mem A) (B R : C) : B ⊗ (A ⊗ R) ⟶ A ⊗ (B ⊗ R) :=
  (α_ B A R).inv ≫ (N.β A hA B).inv ▷ R ≫ (α_ A B R).hom

/-- A coupon on the first two objects in front of further ones. -/
def couponFront {A' B' : C} (f : A' ⊗ B' ⟶ A ⊗ B) (R : C) : A' ⊗ (B' ⊗ R) ⟶ A ⊗ (B ⊗ R) :=
  (α_ A' B' R).inv ≫ f ▷ R ≫ (α_ A B R).hom

/-- What happens to the further objects may happen after the cell. -/
@[reassoc]
theorem whiskerLeft_sweep {R R' : C} (φ : U ⊗ A ⟶ V) (g : R ⟶ R') :
    U ◁ (A ◁ g) ≫ sweep φ R' = sweep φ R ≫ V ◁ g := by
  rw [sweep, sweep, associator_inv_naturality_right_assoc, whisker_exchange, Category.assoc]

/-- Two cells applied in turn are their composite applied to the two objects. -/
theorem sweep_sweep (φ : U ⊗ A ⟶ V) (ψ : V ⊗ B ⟶ W) (R : C) :
    sweep φ (B ⊗ R) ≫ sweep ψ R = U ◁ (α_ A B R).inv ≫ sweep (pairCell φ ψ) R := by
  simp only [sweep, pairCell]; monoidal

/-- **An exchange of two cells**, the objects exchanged back. -/
theorem swapFrontInv_sweep {V' : C} {φ : U ⊗ A ⟶ V} {ψ : V ⊗ B ⟶ W} {ψ' : U ⊗ B ⟶ V'}
    {φ' : V' ⊗ A ⟶ W} {hA : N.mem A}
    (h : pairCell φ ψ = U ◁ (N.β A hA B).hom ≫ pairCell ψ' φ') (R : C) :
    U ◁ swapFrontInv N hA B R ≫ sweep φ (B ⊗ R) ≫ sweep ψ R =
      sweep ψ' (A ⊗ R) ≫ sweep φ' R := by
  rw [sweep_sweep, sweep_sweep, h]
  simp only [sweep, swapFrontInv]
  calc _ = U ◁ (α_ B A R).inv ≫
        U ◁ ((N.β A hA B).inv ≫ (N.β A hA B).hom) ▷ R ⊗≫ pairCell ψ' φ' ▷ R := by monoidal
    _ = _ := by rw [Iso.inv_hom_id]; monoidal

/-- **An exchange of two cells**, the objects exchanged. -/
theorem swapFront_sweep {V' : C} {φ : U ⊗ A ⟶ V} {ψ : V ⊗ B ⟶ W} {ψ' : U ⊗ B ⟶ V'}
    {φ' : V' ⊗ A ⟶ W} {hA : N.mem A}
    (h : pairCell φ ψ = U ◁ (N.β A hA B).hom ≫ pairCell ψ' φ') (R : C) :
    U ◁ swapFront N hA B R ≫ sweep ψ' (A ⊗ R) ≫ sweep φ' R =
      sweep φ (B ⊗ R) ≫ sweep ψ R := by
  rw [sweep_sweep, sweep_sweep, h]
  simp only [sweep, swapFront]
  monoidal

/-- **A flip of two cells.** -/
theorem couponFront_sweep {k : Type w} [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] {A' B' V' : C} {φ : U ⊗ A ⟶ V}
    {ψ : V ⊗ B ⟶ W} {φ' : U ⊗ A' ⟶ V'} {ψ' : V' ⊗ B' ⟶ W} {f : A' ⊗ B' ⟶ A ⊗ B} {d : k}
    (h : U ◁ f ≫ pairCell φ ψ = d • pairCell φ' ψ') (R : C) :
    U ◁ couponFront f R ≫ sweep φ (B ⊗ R) ≫ sweep ψ R =
      d • (sweep φ' (B' ⊗ R) ≫ sweep ψ' R) := by
  rw [sweep_sweep, sweep_sweep]
  calc _ = U ◁ (α_ A' B' R).inv ≫ sweep (U ◁ f ≫ pairCell φ ψ) R := by
        simp only [sweep, couponFront]; monoidal
    _ = _ := by
        rw [h]
        simp [sweep, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]

end Sweep

/-! ### Cells with holes -/

section Holes

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)
  {g h : G} {A B Z X : C} {U V R R' P : List C}

/-- A cell with a hole behind further edges, which what it leaves behind passes. -/
def carry (ψ : path R ⊗ B ⟶ path (X :: R')) (hP : S.grading.component g (path P)) :
    path (P ++ R) ⊗ B ⟶ path ((S.action.F g).obj X :: (P ++ R')) :=
  (appIso _ P R).hom ▷ B ≫ carryCell S (U := path R) (V := path R') (Z := X) ψ hP ≫
    (S.action.F g).obj X ◁ (appIso _ P R').inv

/-- Two things left behind at the front of a path cross. -/
def crossFront (hZ : S.grading.component g Z) (X : C) (h : G) (R : List C) :
    path (Z :: (S.action.F h).obj X :: R) ⟶ path ((S.action.F (g * h)).obj X :: Z :: R) :=
  (α_ Z _ (path R)).inv ≫ holeCrossing S hZ X h ▷ path R ≫ (α_ _ Z (path R)).hom

variable (φ : path U ⊗ A ⟶ path V) (hA : S.grading.component 1 A)

/-- A cell commutes with a cell with a hole before which it acts. -/
theorem carry_interchange (ψ : path R ⊗ B ⟶ path (X :: R'))
    (hU : S.grading.component g (path U)) (hV : S.grading.component g (path V)) :
    pairCell (before (.ofCrossed S) φ hA R) (carry S ψ hV) =
      path (U ++ R) ◁ (S.trivialBraiding A hA B).hom ≫ pairCell (carry S ψ hU)
        (behind [(S.action.F g).obj X] (before (.ofCrossed S) φ hA R')) := by
  have h := interchange_carryCell S φ hA (U' := path R) (V' := path R') (Z := X) ψ hU hV
  calc _ = (appIso _ U R).hom ▷ (A ⊗ B) ≫
        pairCell (rightCell (.ofCrossed S) φ hA (path R))
          (carryCell S (U := path R) (V := path R') (Z := X) ψ hV) ≫
        (S.action.F g).obj X ◁ (appIso _ V R').inv := by
        simp [pairCell, before, carry]
    _ = _ := by
        rw [h]
        simp only [pairCell, before, carry, behind, comp_whiskerRight, Category.assoc, leftCell,
          ← associator_inv_naturality_left_assoc]
        rw [whisker_exchange_assoc]
        simp

/-- **Two holes commute**, up to the crossing of what they leave behind. -/
theorem hole_interchange {V₀ : List C} (φ : path U ⊗ A ⟶ path (Z :: V₀))
    (ψ : path R ⊗ B ⟶ path (X :: R')) (hU : S.grading.component (g * h) (path U))
    (hZ : S.grading.component g Z) (hV : S.grading.component h (path V₀)) :
    pairCell (before (.ofCrossed S) φ hA R) (behind [Z] (carry S ψ hV)) ≫
        crossFront S hZ X h (V₀ ++ R') =
      path (U ++ R) ◁ (S.trivialBraiding A hA B).hom ≫ pairCell (carry S ψ hU)
        (behind [(S.action.F (g * h)).obj X] (before (.ofCrossed S) φ hA R')) := by
  have hh := interchange_holes S hA (U := path U) (V := path V₀) (U' := path R)
    (V' := path R') (Z := Z) (W := X) φ ψ hU hZ hV
  have e : (appIso (fun x : C => x) (Z :: V₀) R').inv =
      (α_ Z (path V₀) (path R')).hom ≫ Z ◁ (appIso (fun x : C => x) V₀ R').inv := rfl
  have e' : (appIso (fun x : C => x) (Z :: V₀) R).inv =
      (α_ Z (path V₀) (path R)).hom ≫ Z ◁ (appIso (fun x : C => x) V₀ R).inv := rfl
  calc _ = (appIso _ U R).hom ▷ (A ⊗ B) ≫
        (pairCell (holeRight (.ofCrossed S) (U := path U) (V := path V₀) (Z := Z) φ hA (path R))
          (leftCell (carryCell S (U := path R) (V := path R') (Z := X) ψ hV) Z) ≫
            (α_ Z _ _).inv ≫ holeCrossing S hZ X h ▷ (path V₀ ⊗ path R')) ≫
        (α_ _ Z _).hom ≫
          (S.action.F (g * h)).obj X ◁ Z ◁ (appIso _ V₀ R').inv := by
        simp only [pairCell, before, carry, behind, leftCell, crossFront, holeRight, e', path]
        simp
        rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
        simp
    _ = _ := by
        rw [hh]
        simp only [pairCell, before, carry, behind, leftCell, holeRight, e, path]
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc,
          ← associator_inv_naturality_left_assoc]
        rw [whisker_exchange_assoc]
        simp

end Holes

end DefectTQFT.BookCells
