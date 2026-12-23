/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCells
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPicture
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveThreeFour
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.Transpose

/-!
# The sweeps of a triangle

An increasing triangle that is swept upwards replaces its long edge by the two short ones, one
that is swept downwards the two short ones by the long one.  The pairings are arbitrary.

## Main definitions

* `DefectTQFT.BookCells.fallCell`, `riseCell`: the two sweeps of a triangle.

## Main results

* `DefectTQFT.BookCells.pass_pair`: an object passes both members of an evaluated pair.
-/

open CategoryTheory MonoidalCategory DefectTQFT.NeutralBraiding

noncomputable section

universe v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The long edge is replaced by the two short ones. -/
def fallCell {e e' : C} (ev : e ⊗ e' ⟶ 𝟙_ C) (Y : C) : e ⊗ (e' ⊗ Y) ⟶ Y :=
  (α_ e e' Y).inv ≫ ev ▷ Y ≫ (λ_ Y).hom

/-- The two short edges are replaced by the long one, which `p` names. -/
def riseCell {a a' b b' q e : C} (eva : a ⊗ a' ⟶ 𝟙_ C) (evb : b ⊗ b' ⟶ 𝟙_ C) (p : q ⟶ e) :
    (a ⊗ b) ⊗ ((b' ⊗ a') ⊗ q) ⟶ e :=
  𝟙 _ ⊗≫ a ◁ evb ▷ (a' ⊗ q) ⊗≫ eva ▷ q ⊗≫ p

variable (N : NeutralBraiding C)

/-- A pair evaluated after an object has passed both of its members. -/
theorem pass_pair {x x' : C} (ev : x ⊗ x' ⟶ 𝟙_ C) (P : C) (hP : N.mem P) :
    x ◁ (N.β P hP x').inv ≫ (α_ x P x').inv ≫ (N.β P hP x).inv ▷ x' ≫ (α_ P x x').hom ≫
        P ◁ ev ≫ (ρ_ P).hom = (α_ x x' P).inv ≫ ev ▷ P ≫ (λ_ P).hom := by
  rw [← N.β_ev ev P hP, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

end DefectTQFT.BookCells
