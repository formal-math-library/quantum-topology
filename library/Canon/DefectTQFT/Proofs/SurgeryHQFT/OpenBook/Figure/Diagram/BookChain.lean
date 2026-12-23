/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.WordPicture
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.SignedRows

/-!
# The chain of the stages of a book

The stages of an open book stand in the front picture as rows of letters with the objects of the
page, block after block.  The window of the crossing at `i` of a stage has the two slots and
the triangles around them, and the other objects of the page on its two sides.  A block value of
the picture of a letter in this window is the picture of the crossing between the two stages, and
values of the letters of a word and of what is above them compose to the picture of the word under
that of what is above it.

## Main definitions

* `DefectTQFT.BookPage.PageWindow`, `windowAt`: the window of a crossing in a page.
* `DefectTQFT.BookPage.PageWindow.labels`: the objects of an entry of it.

## Main results

* `DefectTQFT.BookPage.hasSignedValue_crossPicture`, `hasSignedValue_crossPictureBack`: the
  crossings of a stage.
* `DefectTQFT.BookPage.hasSignedValue_wordPicture_comp`: the chain.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding DefectTQFT.BookPicture

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type}
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)
  (d : ι → G) (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a)) (r : Rim G)

/-- A window of a page, with the objects before it and after it in the order of the sweep. -/
structure PageWindow where
  /-- The degree of the corner below the window. -/
  u : G
  /-- The degree of the corner above the window. -/
  ut : G
  /-- The slot on the left. -/
  left : Block G ι
  /-- The slot on the right. -/
  right : Block G ι
  /-- The gap behind the two slots. -/
  gap : G
  /-- The degree of the edge below behind the gap. -/
  leg : G
  /-- The degree of the edge above behind the gap. -/
  top : G
  /-- The degrees multiply. -/
  isWindow : IsWindow d u ut left right gap leg top
  /-- The objects before the window. -/
  pre : List (PageLabel S)
  /-- The objects after it. -/
  post : List (PageLabel S)

variable {S d}

/-- The label of an entry of a window. -/
abbrev PageWindow.label (ω : PageWindow (ι := ι) S d) : Strand → PageLabel S :=
  windowLabel S c d obj hobj ω.isWindow

/-- The objects of an entry of a window. -/
abbrev PageWindow.labels (ω : PageWindow (ι := ι) S d) : Strand → List (PageLabel S) :=
  rowLabels (labelDepth S) ω.pre ω.post (ω.label c obj hobj)

variable {r}

/-- The window of the crossing at `i`, `i + 1` in the rest of a row behind `pre`. -/
def windowAtRest : ∀ (i : ℕ) (_ : List (PageLabel S)) (u ut last : G) (l : List (Block G ι)),
    IsRowFrom d r last u ut l → i + 1 < l.length → PageWindow (ι := ι) S d
  | 0, pre, _, _, _, [_, b], h, _ =>
    ⟨_, _, _, _, _, _, _, h.isWindow, pre,
      tailLabels S c obj hobj b.leg b.behindTop [] h.2.2.2.2.2.2⟩
  | 0, pre, _, _, _, _ :: b :: s :: l, h, _ =>
    ⟨_, _, _, _, _, _, _, h.isWindow, pre,
      tailLabels S c obj hobj b.leg b.behindTop (s :: l) h.2.2.2.2.2.2⟩
  | i + 1, pre, _, _, _, s :: l, h, hi =>
    windowAtRest i (pre ++ frontLabels S c obj hobj h) s.leg s.behindTop _ l h.2.2.2
      (Nat.lt_of_succ_lt_succ hi)
  | 0, _, _, _, _, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | 0, _, _, _, _, [_], _, hi => absurd hi (Nat.lt_irrefl _)
  | _ + 1, _, _, _, _, [], _, hi => absurd hi (Nat.not_lt_zero _)

/-- **The window of the crossing at `i`, `i + 1` of a page.** -/
def windowAt (i : ℕ) (R : Row G ι) (h : IsRow d r R) (hi : i + 1 < R.blocks.length) :
    PageWindow (ι := ι) S d :=
  windowAtRest c obj hobj i [(0, riseColour S c h.1)] r.bw r.wt R.last R.blocks h.2 hi

variable [RightRigidCategory (S.grading.component 1).FullSubcategory]
  {θ : 𝟭 (S.grading.component 1).FullSubcategory ≅ 𝟭 (S.grading.component 1).FullSubcategory}
  {hθ : letI := GModular.neutralBraided S; TensorCat.IsRibbon θ}
  {A B : Boundary (S.grading.component 1).FullSubcategory} {D : Diagram A B}
  {W : Finset (ℝ × ℝ)} {L : Set ℝ} {P Q : D.Row}

/-- The crossing in the rest of a row is the picture of its window between the equal rows. -/
theorem hasSignedValue_crossPictureRest : ∀ (i : ℕ) (pre : List (PageLabel S)) (u ut last : G)
    (l : List (Block G ι)) (h : IsRowFrom d r last u ut l) (hi : i + 1 < l.length),
    let ω := windowAtRest c obj hobj i pre u ut last l h hi
    letI := GModular.neutralBraided S
    HasSignedValue hθ D W L (labelObj S) P Q
        (windowPicture S c obj hobj ω.pre ω.post ω.isWindow) →
      HasSignedValue hθ D W L (labelObj S) P Q (crossPictureRest S c obj hobj i pre u ut last l h)
  | 0, _, _, _, _, [_, _], _, _ => fun hv => hv
  | 0, _, _, _, _, _ :: _ :: _ :: _, _, _ => fun hv => hv
  | i + 1, pre, _, _, _, s :: l, h, hi => fun hv => by
    let _ := GModular.neutralBraided S
    exact (hasSignedValue_crossPictureRest i _ _ _ _ _ _ _ hv).cast
      (congrArg (blockList S) (List.append_assoc pre (frontLabels S c obj hobj h) _).symm)
      (congrArg (blockList S) (List.append_assoc pre (frontLabels S c obj hobj h) _))
  | 0, _, _, _, _, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | 0, _, _, _, _, [_], _, hi => absurd hi (Nat.lt_irrefl _)
  | _ + 1, _, _, _, _, [], _, hi => absurd hi (Nat.not_lt_zero _)

/-- The same for the crossing run backwards. -/
theorem hasSignedValue_crossPictureBackRest : ∀ (i : ℕ) (pre : List (PageLabel S)) (u ut last : G)
    (l : List (Block G ι)) (h : IsRowFrom d r last u ut l) (hi : i + 1 < l.length),
    let ω := windowAtRest c obj hobj i pre u ut last l h hi
    letI := GModular.neutralBraided S
    HasSignedValue hθ D W L (labelObj S) P Q
        (windowPictureBack S c obj hobj ω.pre ω.post ω.isWindow) →
      HasSignedValue hθ D W L (labelObj S) P Q
        (crossPictureBackRest S c obj hobj i pre u ut last l h)
  | 0, _, _, _, _, [_, _], _, _ => fun hv => hv
  | 0, _, _, _, _, _ :: _ :: _ :: _, _, _ => fun hv => hv
  | i + 1, pre, _, _, _, s :: l, h, hi => fun hv => by
    let _ := GModular.neutralBraided S
    exact (hasSignedValue_crossPictureBackRest i _ _ _ _ _ _ _ hv).cast
      (congrArg (blockList S) (List.append_assoc pre (frontLabels S c obj hobj h) _).symm)
      (congrArg (blockList S) (List.append_assoc pre (frontLabels S c obj hobj h) _))
  | 0, _, _, _, _, [], _, hi => absurd hi (Nat.not_lt_zero _)
  | 0, _, _, _, _, [_], _, hi => absurd hi (Nat.lt_irrefl _)
  | _ + 1, _, _, _, _, [], _, hi => absurd hi (Nat.not_lt_zero _)

variable (i : ℕ) (R : Row G ι) (h : IsRow d r R) (hi : i + 1 < R.blocks.length)

/-- **A crossing between two stages**: from the block value of the letter in its window, with the
coupons of its nine tetrahedra, the value from the stage after it to the stage before it. -/
theorem hasSignedValue_crossPicture :
    let ω := windowAt c obj hobj i R h hi
    let t := crossTetra d ω.u ω.ut ω.left ω.right ω.gap ω.leg ω.top
    let f := crossTetra_face ω.isWindow
    letI := GModular.neutralBraided S
    ∀ {E : Strand → List ((S.grading.component 1).FullSubcategory × Bool)}
      (hE : ∀ s, (E s).map TangleB.RibbonCat.signedObj =
        (ω.labels c obj hobj s).map (labelObj S)),
      let pair := @windowPair _ _ _ _ _ (labelObj S) (labelDepth S) ω.pre ω.post
        (ω.label c obj hobj) E hE
      HasBlockValue hθ D W L E P Q (letterPicture (blockObj E)
        (pair (ObjectProperty.homMk (positiveSaddleTurned S c (t 0) (f 0))))
        (pair (ObjectProperty.homMk (positiveSaddle S c (t 1) (f 1))))
        (pair (ObjectProperty.homMk (negativeLeft S c (t 2) (f 2))))
        (pair (ObjectProperty.homMk (negativeLeft S c (t 3) (f 3))))
        (pair (ObjectProperty.homMk (negativeRight S c (t 4) (f 4))))
        (pair (ObjectProperty.homMk (negativeHalf S c (t 5) (f 5))))
        (pair (ObjectProperty.homMk (positiveRight S c (t 6) (f 6))))
        (pair (ObjectProperty.homMk (negative S c (t 7) (f 7))))
        (pair (ObjectProperty.homMk (positiveRight S c (t 8) (f 8))))) →
      HasSignedValue hθ D W L (labelObj S) P Q (crossPicture S c d obj hobj r i R h) := by
  intro ω t f E hE pair hv
  let _ := GModular.neutralBraided S
  refine hasSignedValue_crossPictureRest c obj hobj i _ _ _ _ _ h.2 hi ?_
  have e := (hasSignedValue_letterPicture hv).cast
    (flatMap_letterRow S c obj hobj ω.pre ω.post ω.isWindow).symm
    (flatMap_startRow S c obj hobj ω.pre ω.post ω.isWindow)
  simp only [windowPicture, startIso, endIso, Iso.trans_hom, Iso.trans_inv, castIso_inv,
    Category.assoc] at e ⊢
  exact e

/-- **A crossing run backwards between two stages.** -/
theorem hasSignedValue_crossPictureBack :
    let ω := windowAt c obj hobj i R h hi
    let t := crossTetra d ω.u ω.ut ω.left ω.right ω.gap ω.leg ω.top
    let f := crossTetra_face ω.isWindow
    letI := GModular.neutralBraided S
    ∀ {E : Strand → List ((S.grading.component 1).FullSubcategory × Bool)}
      (hE : ∀ s, (E s).map TangleB.RibbonCat.signedObj =
        (ω.labels c obj hobj s).map (labelObj S)),
      let pair := @windowPair _ _ _ _ _ (labelObj S) (labelDepth S) ω.pre ω.post
        (ω.label c obj hobj) E hE
      HasBlockValue hθ D W L E P Q (letterPictureBack (blockObj E)
        (pair (ObjectProperty.homMk (negativeSaddleTurned S c (t 0) (f 0))))
        (pair (ObjectProperty.homMk (negativeSaddle S c (t 1) (f 1))))
        (pair (ObjectProperty.homMk (positiveRight S c (t 2) (f 2))))
        (pair (ObjectProperty.homMk (positiveRight S c (t 3) (f 3))))
        (pair (ObjectProperty.homMk (positiveLeft S c (t 4) (f 4))))
        (pair (ObjectProperty.homMk (positiveHalf S c (t 5) (f 5))))
        (pair (ObjectProperty.homMk (negativeLeft S c (t 6) (f 6))))
        (pair (ObjectProperty.homMk (positive S c (t 7) (f 7))))
        (pair (ObjectProperty.homMk (negativeLeft S c (t 8) (f 8))))) →
      HasSignedValue hθ D W L (labelObj S) P Q (crossPictureBack S c d obj hobj r i R h) := by
  intro ω t f E hE pair hv
  let _ := GModular.neutralBraided S
  refine hasSignedValue_crossPictureBackRest c obj hobj i _ _ _ _ _ h.2 hi ?_
  have e := (hasSignedValue_letterPictureBack hv).cast
    (flatMap_startRow S c obj hobj ω.pre ω.post ω.isWindow).symm
    (flatMap_letterRow S c obj hobj ω.pre ω.post ω.isWindow)
  simp only [windowPictureBack, startIso, endIso, Iso.trans_hom, Iso.trans_inv, castIso_inv,
    Category.assoc] at e ⊢
  exact e

variable {i R}

/-- The letter `(i, false)`: the crossing of the stage before it. -/
theorem hasSignedValue_letterPictureMap_false {R' : Row G ι} (h' : IsRow d r R')
    (e : IsCrossing d r (i, false) R R') :
    letI := GModular.neutralBraided S
    HasSignedValue hθ D W L (labelObj S) P Q (crossPicture S c d obj hobj r i R h) →
      HasSignedValue hθ D W L (labelObj S) P Q
        (letterPictureMap S c d obj hobj r (i, false) R R' h h' e) := by
  intro hv
  let _ := GModular.neutralBraided S
  subst e
  simpa [letterPictureMap] using hv

/-- The letter `(i, true)`: the crossing of the stage after it, run backwards. -/
theorem hasSignedValue_letterPictureMap_true {R' : Row G ι} (h' : IsRow d r R')
    (e : IsCrossing d r (i, true) R R') :
    letI := GModular.neutralBraided S
    HasSignedValue hθ D W L (labelObj S) P Q (crossPictureBack S c d obj hobj r i R' h') →
      HasSignedValue hθ D W L (labelObj S) P Q
        (letterPictureMap S c d obj hobj r (i, true) R R' h h' e) := by
  intro hv
  let _ := GModular.neutralBraided S
  subst e
  simpa [letterPictureMap] using hv

omit h in
/-- **The chain of a book**: with falling heights from the top row, the values of the letters and
of what is above the first stage give the picture of the word under that of what is above it. -/
theorem hasSignedValue_wordPicture_comp (hL : L ⊆ Set.Ioo 0 1) :
    letI := GModular.neutralBraided S
    ∀ (w : List (ℕ × Bool)) (R : ℕ → Row G ι) (hR : ∀ j, IsRow d r (R j))
      (hc : ∀ j (hj : j < w.length), IsCrossing d r w[j] (R j) (R (j + 1))) (P : ℕ → D.Row)
      (T : D.Row) {m : List (PageLabel S)}
      (s : pictureObj S c d obj hobj r (R 0) (hR 0) ⟶ listObj (labelObj S) m),
      T.height ∈ insert 1 L → (P w.length).height ∈ insert 0 L →
      (∀ j < w.length, (P j).height ∈ L) → (P 0).height < T.height →
      (∀ j < w.length, (P (j + 1)).height < (P j).height) →
      (∀ j (hj : j < w.length), HasSignedValue hθ D W L (labelObj S) (P (j + 1)) (P j)
        (letterPictureMap S c d obj hobj r w[j] (R j) (R (j + 1)) (hR j) (hR (j + 1))
          (hc j hj))) →
      HasSignedValue hθ D W L (labelObj S) (P 0) T s →
      HasSignedValue hθ D W L (labelObj S) (P w.length) T
        (wordPicture S c d obj hobj r w R hR hc ≫ s) := by
  intro w
  let _ := GModular.neutralBraided S
  induction w with
  | nil =>
    intro R hR hc P T m s _ _ _ _ _ _ hs
    simpa [wordPicture] using hs
  | cons a w ih =>
    intro R hR hc P T m s htop hbot hmid h0 hlt hv hs
    have hP0 : (P 0).height ∈ L := hmid 0 w.length.succ_pos
    have hP1 : (P 1).height ∈ insert 0 L := by
      rcases w with _ | ⟨b, w⟩
      exacts [hbot, Or.inr (hmid 1 (by simp))]
    have first := (hv 0 w.length.succ_pos).trans hs hP0 hP1 htop hL (hlt 0 w.length.succ_pos) h0
    simpa [wordPicture] using ih (fun j => R (j + 1)) (fun j => hR _)
      (fun j hj => hc (j + 1) (Nat.succ_lt_succ hj)) (fun j => P (j + 1)) T _ htop hbot
      (fun j hj => hmid (j + 1) (Nat.succ_lt_succ hj))
      ((hlt 0 w.length.succ_pos).trans h0) (fun j hj => hlt (j + 1) (Nat.succ_lt_succ hj))
      (fun j hj => hv (j + 1) (Nat.succ_lt_succ hj)) first

end DefectTQFT.BookPage

end
