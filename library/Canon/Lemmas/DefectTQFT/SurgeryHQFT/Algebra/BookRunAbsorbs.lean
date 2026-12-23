/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookRunAppend

/-!
# Sweeps over given objects

Two sweeps that differ in their cuts take the same objects, but often only up to an equation.  So
a factorisation is stated here for a morphism between any two objects that are equal to those the
sweeps take.

## Main definitions

* `DefectTQFT.BookCells.Run.Absorbs`: one sweep factors through another over given objects.

## Main results

* `DefectTQFT.BookCells.Run.Absorbs.trans`, `cons`, `append`: the rules.
-/

open CategoryTheory MonoidalCategory Autonomous

noncomputable section

universe v u

namespace DefectTQFT.BookCells.Run

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U V W : List C} {A Z R X Y X' : C}

/-- The sweep `r` over the object `X` factors through the sweep `r'` over the object `Y` after the
morphism `g` of these objects. -/
def Absorbs (R : C) (r r' : Run U W) (g : Y ⟶ X) : Prop :=
  ∃ (e : obj r' R = Y) (e' : X = obj r R), Factors r r' (eqToHom e ≫ g ≫ eqToHom e')

/-- A factorisation is one over the objects that the sweeps take. -/
theorem Factors.absorbs {r r' : Run U W} {g : obj r' R ⟶ obj r R} (h : Factors r r' g) :
    Absorbs R r r' g :=
  ⟨rfl, rfl, by simpa using h⟩

variable {r r' r'' : Run U W} {g : Y ⟶ X} {g' : X' ⟶ Y}

/-- What the morphism is up to equations of the objects does not matter. -/
theorem Absorbs.congr {Y₀ X₀ : C} (h : Absorbs R r r' g) (e : Y₀ = Y) (e' : X = X₀)
    {g₀ : Y₀ ⟶ X₀} (hg : g₀ = eqToHom e ≫ g ≫ eqToHom e') : Absorbs R r r' g₀ := by
  subst e e'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg
  exact hg ▸ h

/-- A sweep over given objects factors through itself. -/
theorem Absorbs.refl (r : Run U W) (e : X = obj r R) : Absorbs R r r (𝟙 X) := by
  subst e; exact (Factors.refl r).absorbs

/-- Factorisations over given objects compose. -/
theorem Absorbs.trans (h : Absorbs R r r' g) (h' : Absorbs R r' r'' g') :
    Absorbs R r r'' (g' ≫ g) := by
  obtain ⟨e, e', hf⟩ := h
  obtain ⟨e₁, e₁', hf'⟩ := h'
  subst e e'
  refine ⟨e₁, rfl, ?_⟩
  simpa using hf.trans hf'

/-- A factorisation after one without a morphism. -/
theorem Absorbs.id_trans {g : Y ⟶ X} (h : Absorbs R r r' (𝟙 X)) (h' : Absorbs R r' r'' g) :
    Absorbs R r r'' g :=
  (h.trans h').congr rfl rfl (by simp)

/-- A factorisation before one without a morphism. -/
theorem Absorbs.trans_id {g : Y ⟶ X} (h : Absorbs R r r' g) (h' : Absorbs R r' r'' (𝟙 Y)) :
    Absorbs R r r'' g :=
  (h.trans h').congr rfl rfl (by simp)

/-- A factorisation over given objects stays after a step in front. -/
theorem Absorbs.cons (c : path U ⊗ A ⟶ path (Z :: V)) {r r' : Run V W} {g : Y ⟶ X}
    (h : Absorbs R r r' g) : Absorbs R (Run.cons c r) (Run.cons c r') (A ◁ g) := by
  obtain ⟨e, e', hf⟩ := h
  subst e e'
  exact (Factors.cons c (by simpa using hf)).absorbs

/-- A factorisation over given objects stays when a further sweep follows. -/
theorem Absorbs.append {a a' : Run U V} (r : Run V W) {g : Y ⟶ X}
    (h : Absorbs (obj r R) a a' g) : Absorbs R (Run.append a r) (Run.append a' r) g := by
  obtain ⟨e, e', hf⟩ := h
  subst e e'
  refine ⟨obj_append a' r R, (obj_append a r R).symm, ?_⟩
  simpa using hf.append r

end DefectTQFT.BookCells.Run

end
