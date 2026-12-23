/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPathRules

/-!
# Sweeps up to what they leave behind

A sweep of a path takes one object after another off the front of a row; each step may leave an
object behind.  One sweep factors through another after a morphism of their rows when it is that
sweep followed by a morphism of what is left behind only.  This is stable under further steps in
front and behind, so it is enough to check it for two steps next to each other.

## Main definitions

* `DefectTQFT.BookCells.Run`: a sweep, step by step, with `Run.obj`, `Run.front`, `Run.eval`.
* `DefectTQFT.BookCells.Run.Factors`: one sweep factors through another.

## Main results

* `DefectTQFT.BookCells.Run.Factors.trans`, `Factors.cons`, `Factors.pair`: the rules.
-/

open CategoryTheory MonoidalCategory Autonomous

noncomputable section

universe v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A sweep from one path to another, step by step. -/
inductive Run : List C → List C → Type (max u v)
  /-- The empty sweep. -/
  | nil (W : List C) : Run W W
  /-- A step before a sweep. -/
  | cons {U V W : List C} {A Z : C} (c : path U ⊗ A ⟶ path (Z :: V)) (r : Run V W) : Run U W

namespace Run

variable {U U' V V' W : List C} {A B Z X Y : C}

/-- The objects a sweep takes, in front of further ones. -/
def obj {U W : List C} (r : Run U W) (R : C) : C :=
  Run.rec (motive := fun _ _ _ => C) (fun _ => R) (fun {_ _ _ A _} _ _ ih => A ⊗ ih) r

/-- What a sweep leaves behind. -/
def front {U W : List C} (r : Run U W) : C :=
  Run.rec (motive := fun _ _ _ => C) (fun _ => 𝟙_ C) (fun {_ _ _ _ Z} _ _ ih => Z ⊗ ih) r

/-- The empty sweep takes nothing. -/
@[simp]
theorem obj_nil (W : List C) (R : C) : obj (nil W) R = R := rfl

/-- A step adds what it takes in front of what is taken. -/
@[simp]
theorem obj_cons (c : path U ⊗ A ⟶ path (Z :: V)) (r : Run V W) (R : C) :
    obj (cons c r) R = (A ⊗ obj r R) := rfl

/-- A step adds what it leaves in front of what is left behind. -/
@[simp]
theorem front_cons (c : path U ⊗ A ⟶ path (Z :: V)) (r : Run V W) :
    front (cons c r) = (Z ⊗ front r) := rfl

/-- The morphism of a sweep. -/
def eval : {U W : List C} → (r : Run U W) → (R : C) →
    (path U ⊗ obj r R ⟶ (front r ⊗ path W) ⊗ R)
  | _, _, .nil W, R => (λ_ (path W)).inv ▷ R
  | U, W, .cons (V := V) (A := A) (Z := Z) c r, R =>
    (α_ (path U) A (obj r R)).inv ≫ c ▷ obj r R ≫ (α_ Z (path V) (obj r R)).hom ≫
      Z ◁ eval r R ≫ (α_ Z (front r ⊗ path W) R).inv ≫ (α_ Z (front r) (path W)).inv ▷ R

/-- After `g` on the objects the sweep `r` is the sweep `r'` followed by a morphism of what is
left behind. -/
def Factors {R : C} (r : Run U W) (r' : Run U W) (g : obj r' R ⟶ obj r R) : Prop :=
  ∃ τ : front r' ⟶ front r, path U ◁ g ≫ eval r R = eval r' R ≫ τ ▷ path W ▷ R

variable {R : C}

/-- A sweep factors through itself. -/
theorem Factors.refl (r : Run U W) : Factors (R := R) r r (𝟙 _) :=
  ⟨𝟙 _, by simp⟩

/-- Factorisations compose. -/
theorem Factors.trans {r r' r'' : Run U W} {g : obj r' R ⟶ obj r R} {g' : obj r'' R ⟶ obj r' R}
    (h : Factors r r' g) (h' : Factors r' r'' g') : Factors r r'' (g' ≫ g) := by
  obtain ⟨τ, hτ⟩ := h
  obtain ⟨τ', hτ'⟩ := h'
  refine ⟨τ' ≫ τ, ?_⟩
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hτ, reassoc_of% hτ', comp_whiskerRight,
    comp_whiskerRight]

/-- A factorisation stays after a step in front. -/
theorem Factors.cons (c : path U ⊗ A ⟶ path (Z :: V)) {r r' : Run V W}
    {g : obj r' R ⟶ obj r R} (h : Factors r r' g) :
    Factors (Run.cons c r) (Run.cons c r') (A ◁ g) := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨Z ◁ τ, ?_⟩
  dsimp only [eval, obj_cons, front_cons]
  calc _ = 𝟙 _ ⊗≫ ((path U ⊗ A) ◁ g ≫ c ▷ obj r R) ⊗≫ Z ◁ eval r R ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (c ▷ obj r' R ≫ path (Z :: V) ◁ g) ⊗≫ Z ◁ eval r R ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ c ▷ obj r' R ⊗≫ Z ◁ (path V ◁ g ≫ eval r R) ⊗≫ 𝟙 _ := by
        simp only [path, listObj]; monoidal
    _ = _ := by rw [hτ]; simp only [path, listObj]; monoidal

/-- Two steps in turn, the first one's leavings in front. -/
def twoSteps (φ : path U ⊗ A ⟶ path (Z :: V)) (ψ : path V ⊗ B ⟶ path (X :: W)) :
    path U ⊗ (A ⊗ B) ⟶ path (Z :: X :: W) :=
  pairCell φ (behind [Z] ψ)

/-- A morphism of the two things in front of a path. -/
def frontMap {Z' X' : C} (τ : Z' ⊗ X' ⟶ Z ⊗ X) (W : List C) :
    path (Z' :: X' :: W) ⟶ path (Z :: X :: W) :=
  (α_ Z' X' (path W)).inv ≫ τ ▷ path W ≫ (α_ Z X (path W)).hom

/-- A factorisation of two neighbouring steps is one of the sweeps. -/
theorem Factors.pair {A' B' Z' X' : C} {φ : path U ⊗ A ⟶ path (Z :: V)}
    {ψ : path V ⊗ B ⟶ path (X :: W)} {φ' : path U ⊗ A' ⟶ path (Z' :: V')}
    {ψ' : path V' ⊗ B' ⟶ path (X' :: W)} {f : A' ⊗ B' ⟶ A ⊗ B} {τ : Z' ⊗ X' ⟶ Z ⊗ X}
    (h : path U ◁ f ≫ twoSteps φ ψ = twoSteps φ' ψ' ≫ frontMap τ W) {W' : List C}
    (r : Run W W') :
    Factors (R := R) (Run.cons φ (Run.cons ψ r)) (Run.cons φ' (Run.cons ψ' r))
      (couponFront f (obj r R)) := by
  refine ⟨(α_ Z' X' (front r)).inv ≫ τ ▷ front r ≫ (α_ Z X (front r)).hom, ?_⟩
  dsimp only [eval, obj_cons, front_cons]
  calc _ = 𝟙 _ ⊗≫ (path U ◁ f ≫ twoSteps φ ψ) ▷ obj r R ⊗≫ (Z ⊗ X) ◁ eval r R ⊗≫ 𝟙 _ := by
        simp only [couponFront, twoSteps, pairCell, behind_cons, behind_nil, leftCell,
          path, listObj]
        monoidal
    _ = 𝟙 _ ⊗≫ twoSteps φ' ψ' ▷ obj r R ⊗≫
          (τ ▷ (path W ⊗ obj r R) ≫ (Z ⊗ X) ◁ eval r R) ⊗≫ 𝟙 _ := by
        rw [h]; simp only [frontMap, path, listObj]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [twoSteps, pairCell, behind_cons, behind_nil, leftCell, path,
          listObj]
        monoidal

/-- A step may be replaced by one that differs in what it leaves behind. -/
theorem Factors.step {Z' : C} {c : path U ⊗ A ⟶ path (Z :: V)}
    {c' : path U ⊗ A ⟶ path (Z' :: V)} {θ : Z' ⟶ Z} (h : c = c' ≫ θ ▷ path V) (r : Run V W) :
    Factors (R := R) (Run.cons c r) (Run.cons c' r) (𝟙 _) := by
  refine ⟨θ ▷ front r, ?_⟩
  subst h
  dsimp only [eval, obj_cons, front_cons]
  calc _ = 𝟙 _ ⊗≫ c' ▷ obj r R ⊗≫ (θ ▷ (path V ⊗ obj r R) ≫ Z ◁ eval r R) ⊗≫ 𝟙 _ := by
        simp only [path, listObj]; monoidal
    _ = _ := by rw [← whisker_exchange]; simp only [path, listObj]; monoidal

end Run

end DefectTQFT.BookCells

end
