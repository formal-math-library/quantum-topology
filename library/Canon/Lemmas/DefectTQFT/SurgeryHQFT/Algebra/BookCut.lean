/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColours

/-!
# Cut edges of a path

An edge of a path is cut when an arbitrary morphism splits off an object to its left.  A flip
that creates the edge between two cells turns the cut into an object from nothing: the loop of
the edge with the splitting on it.

## Main definitions

* `DefectTQFT.BookCells.cutEdge`: an edge cut.
* `DefectTQFT.BookCells.insertFront`: an object from nothing in front of a path.
* `DefectTQFT.BookCells.cutLoop`: the loop of an edge with a cut on it.
-/

open CategoryTheory MonoidalCategory DefectTQFT.NeutralBraiding

noncomputable section

universe v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {x Q : C}

/-- The first edge of a path cut. -/
def cutEdge (κ : x ⟶ Q ⊗ x) (R : List C) : path (x :: R) ⟶ path (Q :: x :: R) :=
  κ ▷ path R ≫ (α_ Q x (path R)).hom

/-- An object from nothing in front of a path. -/
def insertFront (ω : 𝟙_ C ⟶ Q) (R : List C) : path R ⟶ path (Q :: R) :=
  (λ_ (path R)).inv ≫ ω ▷ path R

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The loop of an edge with a cut on it. -/
def cutLoop (κ : x ⟶ Q ⊗ x) : 𝟙_ C ⟶ Q :=
  η_ x (xᘁ : C) ≫ κ ▷ (xᘁ : C) ≫ (α_ Q x (xᘁ : C)).hom ≫ Q ◁ leftEv x ≫ (ρ_ Q).hom

end DefectTQFT.BookCells

end
