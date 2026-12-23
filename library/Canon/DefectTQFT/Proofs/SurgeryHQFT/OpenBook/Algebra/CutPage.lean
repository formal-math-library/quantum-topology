/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CrossingLabels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.BookMap
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookRunAppend

/-!
# The sweep of a page with cut edges

Each inner edge of a row is cut at one of its two triangles: the edge across a gap where the gap
falls and the edge to the top behind it where it rises, the edge to the top behind a slot where
the slot falls, the edge from the bottom to a slot at both sides of its rising triangle, and the
diagonal of the left corner.  Flags tell which cuts are the given ones and which are trivial.

## Main definitions

* `DefectTQFT.BookPage.SlotCuts`, `DefectTQFT.BookPage.Cuts`: the flags.
* `DefectTQFT.BookPage.cutPage`: the sweep.
* `DefectTQFT.BookPage.windowCells`: the steps of a window in it.

## Main results

* `DefectTQFT.BookPage.cutRest_window`: a row that begins with two slots begins with a window.
-/

open CategoryTheory MonoidalCategory TensorCat
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

/-- Which edges are cut at a slot and at the gap behind it: the one to the top behind the slot,
the one from the bottom before and after the slot, the one across the gap, and the one to the top
behind the gap. -/
structure SlotCuts where
  /-- Whether the edge is cut. -/
  (behindTop low high gap top : Bool)

/-- Which edges of a row are cut: the corner diagonal, the edges of the first gap, and those at
the slots. -/
structure Cuts where
  /-- Whether the edge is cut. -/
  (corner gap top : Bool)
  /-- The edges at each slot. -/
  blocks : ℕ → SlotCuts

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type} {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (κ : ∀ g, EdgeCut S (col S c g)) (d : ι → G) (r : Rim G) {last : G}
  (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a))

omit [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- An edge cut or cut trivially. -/
def cutAt (b : Bool) (g : G) : EdgeCut S (col S c g) :=
  bif b then κ g else ⟨𝟙_ C, S.grading.unit_mem, (λ_ _).inv⟩

/-- The two triangles of a gap with cuts. -/
def cutGap (bg bt : Bool) (u g m ut mt : G) (h : u = m * g) {W : List C}
    (rest : Run [col S c m, col S c mt] W) : Run [col S c u, col S c ut] W :=
  .cons (before (.ofCrossed S)
      ((fallStep S (col S c) u m g).fallHigh (c m).property (cutAt S c κ bg g)).map
      (face_mem S c h) [col S c ut]) <|
  .cons (carry S (P := [col S c m])
      ((riseStep S (col S c) mt g ut).riseHigh (cutAt S c κ bt mt)).map (path_mem S c m))
    rest

/-- The two triangles and the object of a slot with cuts. -/
def cutSlot (F : SlotCuts) (i : C) (hi : S.grading.component 1 i) (m dd mt bt : G) {W : List C}
    (rest : Run [col S c m, col S c bt] W) : Run [col S c m, col S c mt] W :=
  .cons (carry S (P := [col S c m])
      ((fallStep S (col S c) mt dd bt).fallHigh (c dd).property (cutAt S c κ F.behindTop bt)).map
      (path_mem S c m)) <|
  .cons (carry S (P := [col S c m])
      (before (.ofCrossed S) (slotCell S (col S c dd) (col S c 1) i hi) hi [col S c bt])
      (path_mem S c m)) <|
  .cons (before (.ofCrossed S)
      (((riseStep S (col S c) m m 1).riseHigh (cutAt S c κ F.high m)).riseLow
        (cutAt S c κ F.low m)).map
      (faceDual_mem S c (mul_one m).symm) [col S c bt])
    rest

/-- The sweep of the remaining slots with cuts. -/
def cutTail : ∀ (_F : ℕ → SlotCuts) (u ut : G) (l : List (Block G ι)),
    IsRowFrom d r last u ut l →
      Run [col S c (nextLeg r l), col S c (nextTop r l)]
        [col S c r.bg, col S c r.gf, col S c r.ft]
  | _, _, _, [], _ => .cons (carry S (P := [col S c r.bg])
        (plain (fallEdge (col S c r.gt) (col S c r.gf) (col S c r.ft)))
        (path_mem S c r.bg))
      (.nil _)
  | F, _, _, s :: l, h =>
    cutSlot S c κ (F 0) (obj s.lab) (hobj s.lab) s.leg (d s.lab) s.top s.behindTop
      (cutGap S c κ (F 0).gap (F 0).top s.leg (nextGap last l) (nextLeg r l) s.behindTop
        (nextTop r l) h.2.2.2.gap_eq
        (cutTail (fun j => F (j + 1)) s.leg s.behindTop l h.2.2.2))

/-- The sweep of the remaining row with cuts, from the path through a corner. -/
abbrev cutRest (bg bt : Bool) (F : ℕ → SlotCuts) (u ut : G) (l : List (Block G ι))
    (h : IsRowFrom d r last u ut l) :
    Run [col S c u, col S c ut] [col S c r.bg, col S c r.gf, col S c r.ft] :=
  cutGap S c κ bg bt u (nextGap last l) (nextLeg r l) ut (nextTop r l) h.gap_eq
    (cutTail S c κ d r obj hobj F u ut l h)

/-- **The sweep of the page with cuts.** -/
def cutPage (F : Cuts) (R : Row G ι) (h : IsRow d r R) :
    Run [col S c r.bv, col S c r.vw, col S c r.wt]
      [col S c r.bg, col S c r.gf, col S c r.ft] :=
  .cons (before (.ofCrossed S)
      ((riseStep S (col S c) r.bw r.bv r.vw).riseHigh (cutAt S c κ F.corner r.bw)).map
      (faceDual_mem S c h.1) [col S c r.wt])
    (cutRest S c κ d r obj hobj F.gap F.top F.blocks r.bw r.wt R.blocks h.2)

/-! ### Windows -/

variable {d r}

/-- The step of a slot. -/
def slotStep (a : ι) : Step S (d a * (1 : G)⁻¹) [col S c (d a)] (obj a) [col S c 1] :=
  ⟨slotObj (col S c (d a)) (col S c 1) (obj a),
    by simpa [slotObj] using S.grading.tensor_mem (hobj a) (S.grading.tensor_mem
      (c (d a)).property (S.grading.of_exactPairing_right _ ((col S c 1)ᘁ : C) (c 1).property)),
    slotCell S (col S c (d a)) (col S c 1) (obj a) (hobj a)⟩

variable {u ut g q qt : G} {a b : Block G ι}

/-- The steps of a window in a row with cuts. -/
def windowCells (bg bt : Bool) (A B : SlotCuts) (h : IsWindow d u ut a b g q qt) :
    WindowCells S (col S c) h.labels.toWindowEdges (obj a.lab) (obj b.lab) where
  t₀ := (fallStep S _ u a.leg a.gap).fallHigh (c _).property (cutAt S c κ bg _)
  t₁ := (riseStep S _ a.top a.gap ut).riseHigh (cutAt S c κ bt _)
  t₂ := ((riseStep S _ a.leg a.leg 1).riseHigh (cutAt S c κ A.high _)).riseLow
    (cutAt S c κ A.low _)
  t₃ := (fallStep S _ a.top (d a.lab) a.behindTop).fallHigh (c _).property
    (cutAt S c κ A.behindTop _)
  t₄ := (fallStep S _ a.leg b.leg b.gap).fallHigh (c _).property (cutAt S c κ A.gap _)
  t₅ := (riseStep S _ b.top b.gap a.behindTop).riseHigh (cutAt S c κ A.top _)
  t₆ := ((riseStep S _ b.leg b.leg 1).riseHigh (cutAt S c κ B.high _)).riseLow
    (cutAt S c κ B.low _)
  t₇ := (fallStep S _ b.top (d b.lab) b.behindTop).fallHigh (c _).property
    (cutAt S c κ B.behindTop _)
  t₈ := (fallStep S _ b.leg q g).fallHigh (c _).property (cutAt S c κ B.gap _)
  t₉ := (riseStep S _ qt g b.behindTop).riseHigh (cutAt S c κ B.top _)
  slot := slotStep S c obj hobj a.lab
  slot' := slotStep S c obj hobj b.lab

variable {last : G} {l : List (Block G ι)}

/-- **A row that begins with two slots begins with a window.** -/
theorem cutRest_window (bg bt : Bool) (F : ℕ → SlotCuts)
    (h : IsRowFrom d r last u ut (a :: b :: l)) :
    cutRest S c κ d r obj hobj bg bt F u ut (a :: b :: l) h =
      (h.isWindow.labels.toWindowEdges.run S (fun x => (c x).property)
        (windowCells S c κ obj hobj bg bt (F 0) (F 1) h.isWindow) (hobj a.lab)
        (hobj b.lab)).append
        (cutTail S c κ d r obj hobj (fun j => F (j + 2)) b.leg b.behindTop l h.2.2.2.2.2.2) :=
  rfl

end DefectTQFT.BookPage

end
