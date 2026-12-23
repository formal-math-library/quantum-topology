/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.Row
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.Colours
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColours
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutRules
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.NeutralBraiding

/-!
# The sweep of a page

With a colour for each degree the triangles and slots of a row give one sweep from the left side
of the rim to the right side; a slot leaves its object behind with the two colours of its slit,
moved by the edge from the bottom.

## Main definitions

* `DefectTQFT.BookPage.slotCell`: the cell of a slot.
* `DefectTQFT.BookPage.pageRun`: the sweep.
-/

open CategoryTheory MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (leftDualPairing)
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {G : Type w'} [Group G] {ι : Type} (d : ι → G) (r : Rim G) {last : G}

section Cells

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)

/-- The colour of an edge. -/
abbrev col (g : G) : C := (c g).obj

/-- The object at a slot with the two colours of its slit. -/
def slotObj (a b i : C) : C := i ⊗ (a ⊗ (bᘁ : C))

/-- **The cell of a slot**: the upper half of the slit is replaced by the lower one and what is
left behind is the object of the slot with the two colours. -/
def slotCell (a b i : C) (hi : S.grading.component 1 i) :
    path [a] ⊗ i ⟶ path [slotObj a b i, b] :=
  𝟙 _ ⊗≫ ((NeutralBraiding.ofCrossed S).β i hi a).inv ⊗≫
    (i ⊗ a) ◁ @ExactPairing.coevaluation C _ _ (bᘁ : C) b (leftDualPairing b) ⊗≫
    𝟙 ((i ⊗ (a ⊗ (bᘁ : C))) ⊗ (b ⊗ 𝟙_ C))

omit [RightRigidCategory C] [PivotalCategoryB C] in
theorem path_mem (g : G) : S.grading.component g (path [col S c g]) :=
  by simpa [path, Autonomous.listObj] using S.grading.tensor_mem (c g).property S.grading.unit_mem

variable [MonoidalPreadditive C]

omit [PivotalCategoryB C] in
theorem face_mem {a b e : G} (h : e = a * b) :
    S.grading.component 1 (triangle ((col S c e)ᘁ) (col S c a) (col S c b)) :=
  (SurgeryHQFT.triangleColour c a b e h).property

omit [PivotalCategoryB C] in
theorem faceDual_mem {a b e : G} (h : e = a * b) :
    S.grading.component 1 ((triangle ((col S c e)ᘁ) (col S c a) (col S c b))ᘁ : C) :=
  S.grading.rightDual_mem (face_mem S c h)

/-- The two triangles of a gap, from the path through the corner with the degrees `u`, `ut` to
that with `m`, `mt`, before a sweep. -/
def gapRun (u g m ut mt : G) (h : u = m * g) {W : List C}
    (rest : Run [col S c m, col S c mt] W) : Run [col S c u, col S c ut] W :=
  .cons (before (.ofCrossed S) (plain (fallEdge (col S c u) (col S c m) (col S c g)))
      (face_mem S c h) [col S c ut]) <|
  .cons (carry S (P := [col S c m]) (plain (riseEdge (col S c mt) (col S c g) (col S c ut)))
      (path_mem S c m))
    rest

/-- The two triangles and the object of a slot, before a sweep. -/
def slotRun (i : C) (hi : S.grading.component 1 i) (m dd mt bt : G) {W : List C}
    (rest : Run [col S c m, col S c bt] W) : Run [col S c m, col S c mt] W :=
  .cons (carry S (P := [col S c m])
      (plain (fallEdge (col S c mt) (col S c dd) (col S c bt))) (path_mem S c m)) <|
  .cons (carry S (P := [col S c m])
      (before (.ofCrossed S) (slotCell S (col S c dd) (col S c 1) i hi) hi [col S c bt])
      (path_mem S c m)) <|
  .cons (before (.ofCrossed S) (plain (riseEdge (col S c m) (col S c m) (col S c 1)))
      (faceDual_mem S c (mul_one m).symm) [col S c bt])
    rest

/-- The sweep of the remaining slots from the path through the next corner, given the degrees
`u`, `ut` at the corner before. -/
def tailRun (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a)) :
    ∀ (u ut : G) (l : List (Block G ι)), IsRowFrom d r last u ut l →
      Run [col S c (nextLeg r l), col S c (nextTop r l)]
        [col S c r.bg, col S c r.gf, col S c r.ft]
  | _, _, [], _ => .cons (carry S (P := [col S c r.bg])
        (plain (fallEdge (col S c r.gt) (col S c r.gf) (col S c r.ft)))
        (path_mem S c r.bg))
      (.nil _)
  | _, _, s :: l, h => slotRun S c (obj s.lab) (hobj s.lab) s.leg (d s.lab) s.top s.behindTop
      (gapRun S c s.leg (nextGap last l) (nextLeg r l) s.behindTop (nextTop r l) h.2.2.2.gap_eq
        (tailRun obj hobj s.leg s.behindTop l h.2.2.2))

/-- **The sweep of the page.** -/
def pageRun (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a)) (R : Row G ι)
    (h : IsRow d r R) :
    Run [col S c r.bv, col S c r.vw, col S c r.wt]
      [col S c r.bg, col S c r.gf, col S c r.ft] :=
  .cons (before (.ofCrossed S) (plain (riseEdge (col S c r.bw) (col S c r.bv) (col S c r.vw)))
      (faceDual_mem S c h.1) [col S c r.wt])
    (gapRun S c r.bw (nextGap R.last R.blocks) (nextLeg r R.blocks) r.wt (nextTop r R.blocks)
      h.2.gap_eq (tailRun d r S c obj hobj r.bw r.wt R.blocks h.2))

end Cells

end DefectTQFT.BookPage

end
