/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutRun

/-!
# One sweep after another

A sweep may be followed by a further one from where it ends.  It takes the objects of both and
leaves behind what both leave.  A factorisation of the first stays one when the second follows.

## Main definitions

* `DefectTQFT.BookCells.Run.append`: one sweep after another.

## Main results

* `DefectTQFT.BookCells.Run.obj_append`, `eval_append`: what it takes and does.
* `DefectTQFT.BookCells.Run.Factors.append`: factorisations stay.
-/

open CategoryTheory MonoidalCategory Autonomous

noncomputable section

universe v u

namespace DefectTQFT.BookCells.Run

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- One sweep after another. -/
def append {U V W : List C} (a : Run U V) (r : Run V W) : Run U W :=
  Run.rec (motive := fun U V _ => Run V W → Run U W) (fun _ r => r)
    (fun c _ ih r => cons c (ih r)) a r

/-- A sweep after the empty one. -/
@[simp]
theorem nil_append {V W : List C} (r : Run V W) : append (nil V) r = r := rfl

/-- A sweep after one with a first step. -/
@[simp]
theorem cons_append {U U' V W : List C} {A Z : C} (c : path U ⊗ A ⟶ path (Z :: U'))
    (a : Run U' V) (r : Run V W) : append (cons c a) r = cons c (append a r) := rfl

/-- Both sweeps take their objects in turn. -/
theorem obj_append {U V W : List C} (a : Run U V) (r : Run V W) (R : C) :
    obj (append a r) R = obj a (obj r R) := by
  induction a with
  | nil => rfl
  | cons c a ih => simp only [cons_append, obj_cons, ih r]

/-- What both sweeps leave behind, together. -/
def frontAppend : ∀ {U V W : List C} (a : Run U V) (r : Run V W),
    front a ⊗ front r ≅ front (append a r)
  | _, _, _, .nil _, r => λ_ (front r)
  | _, _, _, .cons (Z := Z) _ a, r => α_ Z (front a) (front r) ≪≫
      whiskerLeftIso Z (frontAppend a r)

/-- **The morphism of one sweep after another.** -/
theorem eval_append : ∀ {U V W : List C} (a : Run U V) (r : Run V W) (R : C),
    eval (append a r) R = path U ◁ eqToHom (obj_append a r R) ≫ eval a (obj r R) ≫
      (α_ (front a) (path V) (obj r R)).hom ≫ front a ◁ eval r R ≫
        (α_ (front a) (front r ⊗ path W) R).inv ≫ (α_ (front a) (front r) (path W)).inv ▷ R ≫
          (frontAppend a r).hom ▷ path W ▷ R
  | V, _, W, .nil _, r, R => by
    show eval r R = path V ◁ 𝟙 _ ≫ (λ_ (path V)).inv ▷ _ ≫ (α_ (𝟙_ C) (path V) _).hom ≫
      𝟙_ C ◁ eval r R ≫ (α_ (𝟙_ C) (front r ⊗ path W) R).inv ≫
        (α_ (𝟙_ C) (front r) (path W)).inv ▷ R ≫ (λ_ (front r)).hom ▷ path W ▷ R
    monoidal
  | U, V, W, .cons (V := U') (A := A) (Z := Z) c a, r, R => by
    have e : ∀ {X Y : C} (p : X = Y), A ◁ eqToHom p = eqToHom (congrArg (A ⊗ ·) p) := fun p => by
      subst p; simp
    show (α_ (path U) A (obj (append a r) R)).inv ≫ c ▷ obj (append a r) R ≫
        (α_ Z (path U') (obj (append a r) R)).hom ≫ Z ◁ eval (append a r) R ≫
          (α_ Z (front (append a r) ⊗ path W) R).inv ≫
            (α_ Z (front (append a r)) (path W)).inv ▷ R = _
    rw [eval_append a r R, show eqToHom (obj_append (cons c a) r R) =
      A ◁ eqToHom (obj_append a r R) from (e _).symm]
    calc _ = 𝟙 _ ⊗≫ (c ▷ obj (append a r) R ≫
          path (Z :: U') ◁ eqToHom (obj_append a r R)) ⊗≫ Z ◁ eval a (obj r R) ⊗≫
          Z ◁ front a ◁ eval r R ⊗≫ Z ◁ (frontAppend a r).hom ▷ path W ▷ R ⊗≫ 𝟙 _ := by
          simp only [path, listObj]; monoidal
      _ = _ := by
          rw [← whisker_exchange]
          show _ = path U ◁ (A ◁ eqToHom (obj_append a r R)) ≫
            ((α_ (path U) A (obj a (obj r R))).inv ≫ c ▷ obj a (obj r R) ≫
              (α_ Z (path U') (obj a (obj r R))).hom ≫ Z ◁ eval a (obj r R) ≫
              (α_ Z (front a ⊗ path V) (obj r R)).inv ≫
                (α_ Z (front a) (path V)).inv ▷ obj r R) ≫
            (α_ (Z ⊗ front a) (path V) (obj r R)).hom ≫ (Z ⊗ front a) ◁ eval r R ≫
              (α_ (Z ⊗ front a) (front r ⊗ path W) R).inv ≫
                (α_ (Z ⊗ front a) (front r) (path W)).inv ▷ R ≫
                  ((α_ Z (front a) (front r)).hom ≫ Z ◁ (frontAppend a r).hom) ▷ path W ▷ R
          simp only [path, listObj]
          monoidal

/-- **A factorisation stays when a further sweep follows.** -/
theorem Factors.append {U V W : List C} {a a' : Run U V} {R : C} (r : Run V W)
    {g : obj a' (obj r R) ⟶ obj a (obj r R)} (h : Factors a a' g) :
    Factors (Run.append a r) (Run.append a' r)
      (eqToHom (obj_append a' r R) ≫ g ≫ eqToHom (obj_append a r R).symm) := by
  obtain ⟨τ, hτ⟩ := h
  refine ⟨(frontAppend a' r).inv ≫ τ ▷ front r ≫ (frontAppend a r).hom, ?_⟩
  rw [eval_append a r R, eval_append a' r R]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc (path U) (eqToHom (obj_append a r R).symm),
    eqToHom_trans, eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp,
    reassoc_of% hτ]
  refine congrArg (_ ≫ eval a' _ ≫ ·) ?_
  calc _ = 𝟙 _ ⊗≫ (τ ▷ (path V ⊗ obj r R) ≫ front a ◁ eval r R) ⊗≫
        (frontAppend a r).hom ▷ path W ▷ R := by monoidal
    _ = 𝟙 _ ⊗≫ front a' ◁ eval r R ⊗≫
        (((frontAppend a' r).hom ≫ (frontAppend a' r).inv) ≫ τ ▷ front r ≫
          (frontAppend a r).hom) ▷ path W ▷ R := by
        rw [← whisker_exchange, Iso.hom_inv_id]; monoidal
    _ = _ := by monoidal

end DefectTQFT.BookCells.Run

end
