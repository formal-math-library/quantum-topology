/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookPathRules
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookTriangles
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.MoveTurnCaps
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralMoves

/-!
# Triangles with colours as cells of a path

With the pairings of a pivotal category an increasing triangle `e < a b` with the colour
`eᘁ ⊗ (a ⊗ b)` replaces the edge `e` by `a`, `b` when it is swept upwards; with the dual colour
it replaces `a`, `b` by `e`.  At the saddle of a flip one edge of a path is bent back.

## Main definitions

* `DefectTQFT.BookCells.fallEdge`, `riseEdge`: the two cells of a triangle.
* `DefectTQFT.BookCells.bendEdge`, `openEdge`, `closeEdge`, `shutEdge`: the cells of a saddle.
-/

open CategoryTheory MonoidalCategory DefectTQFT.NeutralBraiding
open CategoryTheory.PivotalCategoryB (leftDualPairing pivotalIso)

noncomputable section

universe v u

namespace DefectTQFT.BookCells

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The long edge of a triangle is replaced by the two short ones. -/
def fallEdge (e a b : C) : path [e] ⊗ triangle (eᘁ : C) a b ⟶ path [a, b] :=
  (ρ_ e).hom ▷ _ ≫ fallCell (leftEv e) (a ⊗ b) ≫ a ◁ (ρ_ b).inv

/-- The two short edges of a triangle are replaced by the long one. -/
def riseEdge (e a b : C) : path [a, b] ⊗ ((triangle (eᘁ : C) a b)ᘁ : C) ⟶ path [e] :=
  (a ◁ (ρ_ b).hom ⊗ₘ (triangleDualIso (eᘁ : C) a b).hom) ≫
    riseCell (leftEv a) (leftEv b) (pivotalIso e).inv ≫ (ρ_ e).inv

/-- The edge `b` is replaced by the edge `a` backwards and the long edge `e`. -/
def bendEdge (e a b : C) : path [b] ⊗ ((triangle (eᘁ : C) a b)ᘁ : C) ⟶ path [(aᘁ : C), e] :=
  𝟙 _ ⊗≫ @ExactPairing.coevaluation C _ _ (aᘁ : C) a (leftDualPairing a) ▷
      (path [b] ⊗ ((triangle (eᘁ : C) a b)ᘁ : C)) ⊗≫
    (aᘁ : C) ◁ riseEdge e a b ⊗≫ 𝟙 _

/-- The edge `a` is replaced by the long edge `e` and the edge `b` backwards. -/
def openEdge (N : NeutralBraiding C) (e a b : C) (h : N.mem ((triangle (eᘁ : C) a b)ᘁ : C)) :
    path [a] ⊗ ((triangle (eᘁ : C) a b)ᘁ : C) ⟶ path [e, (bᘁ : C)] :=
  (a ◁ ((λ_ (𝟙_ C)).inv ≫ η_ b (bᘁ : C) ▷ 𝟙_ C ≫ (α_ b (bᘁ : C) (𝟙_ C)).hom)) ▷ _ ≫
    before N (riseEdge e a b) h [(bᘁ : C)]

/-- The edge `a` backwards and the long edge `e` are replaced by the edge `b`. -/
def closeEdge (e a b : C) : path [(aᘁ : C), e] ⊗ triangle (eᘁ : C) a b ⟶ path [b] :=
  behind [(aᘁ : C)] (fallEdge e a b) ≫ (α_ (aᘁ : C) a (path [b])).inv ≫
    ε_ a (aᘁ : C) ▷ path [b] ≫ (λ_ _).hom

/-- The long edge `e` and the edge `b` backwards are replaced by the edge `a`. -/
def shutEdge (N : NeutralBraiding C) (e a b : C) (h : N.mem (triangle (eᘁ : C) a b)) :
    path [e, (bᘁ : C)] ⊗ triangle (eᘁ : C) a b ⟶ path [a] :=
  before N (fallEdge e a b) h [(bᘁ : C)] ≫
    a ◁ ((α_ b (bᘁ : C) (𝟙_ C)).inv ≫ leftEv b ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom)

end DefectTQFT.BookCells
