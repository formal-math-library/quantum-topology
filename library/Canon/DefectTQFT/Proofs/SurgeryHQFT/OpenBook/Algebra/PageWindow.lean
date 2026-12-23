/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.PageMap
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookWindowRun

/-!
# Two neighbouring slots of a page

Three gaps and the two slots between them are swept like the window of a crossing, so the
contraction of a row that begins with two slots is that of the window and then of what follows.

## Main definitions

* `DefectTQFT.BookPage.windowMap`: the window on the colours of a row.

## Main results

* `DefectTQFT.BookPage.windowMap_eq`: it is the composite of the gaps and slots.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (d : ι → G) (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a))

/-- **The window on the colours of a row**: from the path through the corner with the degrees
`u`, `ut` past the slots `a` and `b` to the path through the corner with the degrees `q`, `qt`. -/
def windowMap (u ut : G) (a b : Block G ι) (g q qt : G) (ha : u = a.leg * a.gap)
    (hb : a.leg = b.leg * b.gap) (hq : b.leg = q * g) (R : C) :=
  windowRun S (Zi := leftObj S c d obj a.lab) (Zj := leftObj S c d obj b.lab)
    (path_mem S c a.leg) (path_mem S c b.leg)
    (fallEdge (col S c u) (col S c a.leg) (col S c a.gap)) (face_mem S c ha)
    (riseEdge (col S c a.top) (col S c a.gap) (col S c ut))
    (fallEdge (col S c a.top) (col S c (d a.lab)) (col S c a.behindTop))
    (slotCell S (col S c (d a.lab)) (col S c 1) (obj a.lab) (hobj a.lab)) (hobj a.lab)
    (riseEdge (col S c a.leg) (col S c a.leg) (col S c 1))
    (faceDual_mem S c (mul_one a.leg).symm)
    (fallEdge (col S c a.leg) (col S c b.leg) (col S c b.gap)) (face_mem S c hb)
    (riseEdge (col S c b.top) (col S c b.gap) (col S c a.behindTop))
    (fallEdge (col S c b.top) (col S c (d b.lab)) (col S c b.behindTop))
    (slotCell S (col S c (d b.lab)) (col S c 1) (obj b.lab) (hobj b.lab)) (hobj b.lab)
    (riseEdge (col S c b.leg) (col S c b.leg) (col S c 1))
    (faceDual_mem S c (mul_one b.leg).symm)
    (fallEdge (col S c b.leg) (col S c q) (col S c g)) (face_mem S c hq)
    (riseEdge (col S c qt) (col S c g) (col S c b.behindTop)) R

/-- **The window is three gaps and two slots.** -/
theorem windowMap_eq (u ut : G) (a b : Block G ι) (g q qt : G) (ha : u = a.leg * a.gap)
    (hb : a.leg = b.leg * b.gap) (hq : b.leg = q * g) (R : C) :
    gapMap S c u a.gap a.leg ut a.top ha _ ≫
        slotMap S c d obj hobj a.lab a.leg a.top a.behindTop _ ≫
        (S.action.F a.leg).obj (leftObj S c d obj a.lab) ◁
          (gapMap S c a.leg b.gap b.leg a.behindTop b.top hb _ ≫
            slotMap S c d obj hobj b.lab b.leg b.top b.behindTop _ ≫
              (S.action.F b.leg).obj (leftObj S c d obj b.lab) ◁
                gapMap S c b.leg g q b.behindTop qt hq R) =
      windowMap S c d obj hobj u ut a b g q qt ha hb hq R ≫ (α_ _ _ _).hom ≫
        (S.action.F a.leg).obj (leftObj S c d obj a.lab) ◁ (α_ _ _ _).hom := by
  simp only [windowMap, windowRun, gapMap, slotMap, sweep, behind_cons, behind_nil, leftCell,
    path, Autonomous.listObj, List.cons_append, List.nil_append, Category.assoc,
    MonoidalCategory.whiskerLeft_comp]
  monoidal

end DefectTQFT.BookPage

end
