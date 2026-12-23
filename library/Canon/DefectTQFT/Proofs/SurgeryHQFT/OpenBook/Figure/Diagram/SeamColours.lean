/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookTrace
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestStrands
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.SeamEnds

/-!
# The colours at the seam of an open book

Objects at the faces of the tetrahedra of an open book colour the row at the seam: a triangle has
the colour of its strand at the first stage, a slot that of its component.  The faces without a
partner end in these colours, glued faces and the bases of the coupons have their objects.  For a
labelled book the row reads the objects of the page of the first row; a slot runs down at the
seam, so that its object there is the dual of its colour.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.seamColour`: the colours of the row.

## Main results

* `Stages.seamRow_eq_pictureStrands`: the row is the page in the order of the picture.
* `Presentation.seamColour_lowerFace`, `seamColour_upperFace`, `seamColour_slot`,
  `Stages.exists_pair_bookFlips`: the conditions of `Cell.exists_free_end`,
  `Cell.exists_slot_end` and `Cell.exists_covered`.
* `Presentation.obj_partner`, `coupon_left`, `coupon_right`: those of `Cell.IsShownBy`.
* `Presentation.map_signedObj_seamEnd`: the word of the row.
-/

open Set CategoryTheory MonoidalCategory TensorCat
open TangleB.RibbonCat (signedObj)
open scoped Manifold ContDiff

universe w'' w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

variable {n : ℕ}

/-- **The row at the seam is the page at rest in the order of the picture.** -/
theorem seamRow_eq_pictureStrands : seamRow n = BookPage.pictureStrands n := by
  simp [seamRow, rowFan, BookPage.pictureStrands, fanList, List.finRange_succ_last,
    List.flatMap_map, List.map_flatMap, Function.comp_def]

/-- Some flip of the book is at a triangle. -/
theorem exists_pair_bookFlips (w : List (Fin (n - 1) × Bool)) (i : Fin (4 * (n + 1))) :
    ∃ (m : Fin (bookFlips w).length) (b : Bool), (bookFlips w)[m.1].pair b = i := by
  obtain ⟨f, hf, b, hb⟩ := exists_pair w i
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hf
  exact ⟨⟨m, hm⟩, b, hb⟩

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open Stages BookPage TetraSystem
open Coordinates (seamEnd)
open Cell (facePorts partner)
open ReshetikhinTuraev (Component)

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)
  {Cs : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs h)
  {B B' : Set M} (hB : B = ∅) {e : M ≃ₜ M} (he : e '' B = B')

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (D : ((P.system hh hB).map e he).DualData C) (Y : Component w → C)

/-- **The colours of the row at the seam**: of a triangle that of its strand at the first stage,
of a slot that of its component. -/
def seamColour : PageStrand n → C :=
  Sum.elim (((bookLayering w).withHeights hh).colour (fun a => D.obj a) 0)
    fun k => Y (Component.mk w k)

/-- **The lower face of a first flip** has the colour of its triangle in the row. -/
theorem seamColour_lowerFace (m : Fin (bookFlips w).length) (b : Bool)
    (hfirst : ∀ p (hp : p < (bookFlips w).length) b', p < m.1 →
      (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) :
    D.obj (m, lowerFace (bookFlips w)[m.1].order b) =
      P.seamColour hh hB he D Y (.inl ((bookFlips w)[m.1].pair b)) :=
  ((bookLayering w).withHeights hh).colour_lowerFace (fun a => D.obj a) 0 m b (Nat.zero_le _)
    fun p hp b' _ hlt => hfirst p hp b' hlt

/-- **The upper face of a last flip** has the colour of the image of its triangle in the row. -/
theorem seamColour_upperFace (m : Fin (bookFlips w).length) (b : Bool)
    (hlast : ∀ p (hp : p < (bookFlips w).length) b', m.1 < p →
      (bookFlips w)[p].pair b' ≠ (bookFlips w)[m.1].pair b) :
    D.obj (m, upperFace (bookFlips w)[m.1].order b) =
      P.seamColour hh hB he D Y
        (.inl (wordIndex (bookWord w) ((bookFlips w)[m.1].pair b))) :=
  (((bookLayering w).withHeights hh).colour_upperFace (fun a => D.obj a)
    (fun a => (D.obj_mate a _ rfl).symm) (bookFlips w).length m b m.isLt
      fun p hp b' hlt _ => hlast p hp b' hlt).trans
    (((bookLayering w).withHeights hh).colour_flips (fun a => D.obj a) _)

/-- A slot has the colour of the slot to which the word takes it. -/
theorem seamColour_slot (k : Fin n) :
    P.seamColour hh hB he D Y (.inr (Braid.strandPerm (bookWord w) k)) =
      P.seamColour hh hB he D Y (.inr k) := by
  show Y _ = Y _
  rw [strandPerm_bookWord, Component.mk_strandPerm]

omit Y in
/-- **Faces that follow each other at a triangle** have one object. -/
theorem obj_partner {a a' : Fin (bookFlips w).length × Fin 4}
    (ha : partner (bookFlips w) a = some a') : D.obj (a'.1, a'.2) = D.obj (a.1, a.2) := by
  obtain ⟨m, m', b, b', hn, hcase⟩ :=
    (Cell.partner_eq_some fun m => (bookSchedule w).valid m.2).1 ha
  have key : D.obj (m', lowerFace (bookFlips w)[m'.1].order b') =
      D.obj (m, upperFace (bookFlips w)[m.1].order b) :=
    ((((bookLayering w).withHeights hh).colour_lowerFace (fun a => D.obj a) m' m' b' le_rfl
      fun p hp b'' h₁ h₂ => absurd h₂ (not_lt.2 h₁)).trans
        (congrArg _ hn.2.1)).trans
      (((bookLayering w).withHeights hh).colour_upperFace (fun a => D.obj a)
        (fun a => (D.obj_mate a _ rfl).symm) m' m b hn.1 hn.2.2).symm
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [key, key.symm]

omit Y in
/-- **The bottom of a coupon** has the objects of the faces there, from left to right. -/
theorem coupon_left (m : Fin (bookFlips w).length) :
    (Arrow.mk (D.coupon m)).left = RibbonGraphB.tensorList
      ((facePorts (bookFlips w)[m.1].positive false).map fun j => D.obj (m, j)) := by
  show D.obj _ ⊗ D.obj _ = _
  have hp : ((P.system hh hB).map e he).positive m = (bookFlips w)[m.1].positive := rfl
  simp only [TetraSystem.port, hp, facePorts]
  cases (bookFlips w)[m.1].positive <;> rfl

omit Y in
/-- **The top of a coupon** has the objects of the faces there, from left to right. -/
theorem coupon_right (m : Fin (bookFlips w).length) :
    (Arrow.mk (D.coupon m)).right = RibbonGraphB.tensorList
      ((facePorts (bookFlips w)[m.1].positive true).map fun j => D.obj (m, j)) := by
  show D.obj _ ⊗ D.obj _ = _
  have hp : ((P.system hh hB).map e he).positive m = (bookFlips w)[m.1].positive := rfl
  simp only [TetraSystem.port, hp, facePorts]
  cases (bookFlips w)[m.1].positive <;> rfl

end Data

/-! ### The word -/

section Word

attribute [local instance] TensorCat.Grading.componentRigid

variable {k : Type w''} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  {ρ : PathDegree M G} (S : BraidedGCrossed k G C)
  (c : ∀ g, (S.grading.component g).FullSubcategory)
  (hfix : ∀ l y, (∃ i, (y : stdSimplex ℝ (Fin 4)) i = 0) →
    e (((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y) =
      ((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y)
  (hρ : P.IsRowLabelled ρ t d) (Y : Component w → (S.grading.component 1).FullSubcategory)

include hfix in
/-- **The word of the row at the seam** has the objects of the page of a stage with the first row,
in the order of the picture, with the duals of the colours at the slots. -/
theorem map_signedObj_seamEnd {j : ℕ} (hj : P.stageRow hh ρ j = P.stageRow hh ρ 0) :
    ((seamRow n).map fun y => (seamEnd (P.seamColour hh hB he
        ((ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S) fun h => h)
        Y) y).2.2).map signedObj =
      (blockList S (pageLabels S c d (fun a => ((Y a).objᘁ : C))
        (fun a => S.grading.rightDual_mem (Y a).property) (rimOf (P.rowEdge hh ρ))
        (P.stageRow hh ρ j) (P.isRow_stageRow hh hρ j))).map (BookPage.labelObj S) := by
  set sl : Fin n → (S.grading.component 1).FullSubcategory × Bool :=
    fun i => (Y (Component.mk w i), false)
  have key := P.map_restFactor_row hh hB he S c sl hρ
    (obj := fun a => ((Y a).objᘁ : C)) (hobj := fun a => S.grading.rightDual_mem (Y a).property)
    (i := 0) fun y => (P.signedObj_restFactor_ends hh hB he S c sl hfix hρ (fun _ => rfl) y).1
  rw [← seamRow_eq_pictureStrands] at key
  refine Eq.trans ?_ (key.trans ?_)
  · simp only [List.map_map]
    exact List.map_congr_left fun y _ => by rcases y with y | y <;> rfl
  · congr 2
    simp only [hj, (P.stageRow_ends hh).1]

end Word

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end
