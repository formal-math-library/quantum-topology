/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.BookDrawingLevels
import Canon.DefectTQFT.HQFT.Surgery.Proofs.BookPicture
import Canon.DefectTQFT.HQFT.Surgery.Proofs.LetterValues
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookValue

/-!
# The diagrams of a labelled book, ready to be cut

A drawing of a labelled book with windows that cut its germs and rows at all its levels, and the
heights at which it is cut between its letters.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.BookSetting`: such a drawing, with the data it depends on.
* `FieldTheoryResults.SurgeryHQFT.cutHeight`: the heights between the letters.

## Main results

* `FieldTheoryResults.SurgeryHQFT.cutHeight_succ_lt`: they decrease along the word.
* `FieldTheoryResults.SurgeryHQFT.BookSetting.exists_cutRow`: the rows at them.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB RibbonGraphB.Diagram DGGPR
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open DefectTQFT DefectTQFT.GModular DefectTQFT.SurgeryHQFT
open DefectTQFT.SurgeryHQFT.OpenBook DefectTQFT.BookPage
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookLayering bookFlips bookWord letterStart)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene WindowPlan
  IsWindowCut)
open ReshetikhinTuraev (Component)
open scoped Manifold ContDiff

universe w' v' v

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

/-! ### The heights between the letters -/

section Heights

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} (l : BookLevels (bookFlips w).length)

/-- **The height at which a book is cut above a letter**: the highest level of the first flip of
the letter, and the bottom of the screen after the last letter. -/
def cutHeight (j : ℕ) : ℝ :=
  if h : j < (bookWord w).length then l.level ⟨letterStart n j, letterStart_lt h⟩ 11 else 0

theorem cutHeight_length : cutHeight l (bookWord w).length = 0 :=
  dif_neg (lt_irrefl _)

theorem cutHeight_mem {j : ℕ} (hj : j < (bookWord w).length) : cutHeight l j ∈ l.levels := by
  rw [cutHeight, dif_pos hj]
  exact l.level_mem_levels _ _

/-- The cuts get lower along the word. -/
theorem cutHeight_succ_lt {j : ℕ} (hj : j < (bookWord w).length) :
    cutHeight l (j + 1) < cutHeight l j := by
  rw [cutHeight, cutHeight, dif_pos hj]
  split_ifs with h
  · refine l.level_lt_level (Fin.lt_def.2 ?_) 11 11
    simp only [letterStart]
    omega
  · exact (l.level_mem _ _).1

end Heights

/-! ### The settings -/

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, X)}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}

attribute [local instance] GModular.neutralBraided TensorCat.Grading.componentRigid

section

variable (S : BraidedGCrossed k G C)

local instance settingPivotal : PivotalCategoryB (S.grading.component 1).FullSubcategory :=
  (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h

/-- **A drawing of a labelled book, ready to be cut**: heights, a homeomorphism that fixes the
walls, colours of the components, the drawing along the plan, windows that cut its germs and rows
at all its levels. -/
structure BookSetting (c : ∀ g, (S.grading.component g).FullSubcategory)
    (P : OpenBook.Presentation φ w t d V.orientation g)
    (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) (ρ : PathDegree V.carrier G)
    (s : BookShears w) (plan : Fin (bookFlips w).length → WindowPlan) where
  /-- The slack of the moves. -/
  slack : ℝ
  /-- The choices of the moves. -/
  choices : BookChoices s slack
  /-- The screen. -/
  scene : BookScene choices
  /-- The cut sets. -/
  cutSet : Fin (bookLayering w).flips → Set (page n)
  /-- The heights. -/
  height : ℕ → page n → ℝ
  isHeights : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) cutSet height
  /-- The homeomorphism of the manifold. -/
  move : V.carrier ≃ₜ V.carrier
  move_boundary :
    move '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier
  move_fix : ∀ l y, (∃ i, (y : stdSimplex ℝ (Fin 4)) i = 0) →
    move (((bookLayering w).withHeights isHeights).cellMap P.isBookMap_bookMap l y) =
      ((bookLayering w).withHeights isHeights).cellMap P.isBookMap_bookMap l y
  /-- The colours of the components. -/
  col : Component w → TensorCat.SimpleClass (S.grading.component 1).FullSubcategory
  /-- The drawing. -/
  drawing : BookDrawing scene
    (fun m j => ((ρ.labelling ((P.system isHeights hB).map move move_boundary)).data c
      (NeutralBraiding.ofCrossed S) fun h => h).obj (m, j))
    (fun m => Arrow.mk (((ρ.labelling ((P.system isHeights hB).map move move_boundary)).data c
      (NeutralBraiding.ofCrossed S) fun h => h).coupon m))
    (fun i => (col (Component.mk w i)).out)
    (Coordinates.seamBoundary (P.seamColour isHeights hB move_boundary
      ((ρ.labelling ((P.system isHeights hB).map move move_boundary)).data c
        (NeutralBraiding.ofCrossed S) fun h => h) fun a => (col a).out))
  plan_eq : drawing.plan = plan
  /-- The windows. -/
  windows : Finset (ℝ × ℝ)
  isWindowCut : ∀ m, IsWindowCut (drawing.germ m) (drawing.plan m) windows drawing.levels.levels
  exists_row : ∀ m i, ∃ R : drawing.diagram.Row, R.height = drawing.levels.level m i

namespace BookSetting

variable {S} {c : ∀ g, (S.grading.component g).FullSubcategory}
  {P : OpenBook.Presentation φ w t d V.orientation g}
  {hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅} {ρ : PathDegree V.carrier G}
  {s : BookShears w} {plan : Fin (bookFlips w).length → WindowPlan}
  (K : BookSetting S c P hB ρ s plan)

/-- **The rows at the cuts between the letters.** -/
theorem exists_cutRow (j : ℕ) :
    ∃ R : K.drawing.diagram.Row, R.height = cutHeight K.drawing.levels j := by
  rw [cutHeight]
  split_ifs with h
  · exact K.exists_row _ _
  · exact exists_row_level K.drawing.front.annular false K.drawing.centred

/-- The rows at the cuts go down the word from a level to the bottom. -/
theorem cutRow_spec (R : ℕ → K.drawing.diagram.Row)
    (hR : ∀ j, (R j).height = cutHeight K.drawing.levels j) :
    (R (bookWord w).length).height = 0 ∧
      (∀ j < (bookWord w).length, (R j).height ∈ K.drawing.levels.levels) ∧
      ∀ j < (bookWord w).length, (R (j + 1)).height < (R j).height :=
  ⟨(hR _).trans (cutHeight_length _), fun j hj => (hR j).symm ▸ cutHeight_mem _ hj,
    fun j hj => by rw [hR, hR]; exact cutHeight_succ_lt _ hj⟩

/-- The object of a component: the dual of its colour. -/
def obj (a : Component w) : C :=
  ((K.col a).out.objᘁ : C)

theorem obj_mem (a : Component w) : S.grading.component 1 (K.obj a) :=
  S.grading.rightDual_mem (K.col a).out.property

/-- The upper end of the part at rest. -/
theorem exists_topRow : ∃ T : K.drawing.diagram.Row, T.height = 1 :=
  exists_row_level K.drawing.front.annular true K.drawing.centred

end BookSetting

end

end FieldTheoryResults.SurgeryHQFT
