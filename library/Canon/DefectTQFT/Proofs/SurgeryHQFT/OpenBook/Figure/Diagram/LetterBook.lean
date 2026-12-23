/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.WordPage
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.StageWords
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.StageCover
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookLevels
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BlockFactors

/-!
# The value of a letter in the picture of a book

During a letter the branches of the picture of a labelled book have the colours and directions of
the entries of the window of the letter, and the nine germs show the coupons of the tetrahedra of
the crossing.  So the slab of a letter has the picture of the letter between the stages before and
after it.

## Main results

* `Presentation.map_stageFactor`: the labels of the branches of a stage of a letter.
* `Presentation.isLetterWindow`, `isLetterWindow_back`: the windows.
* `Presentation.hasSignedValue_bookLetter`: the slab of a letter.
* `Presentation.hasSignedValue_letters`: the letters of the word of a book.
-/

open Set CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT.BookPicture (Strand startRow letterRow)
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open TangleB.RibbonCat (signedObj)
open scoped Manifold ContDiff

universe w'' w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open BookPage TetraSystem Stages
open ReshetikhinTuraev (Component)

attribute [local instance] GModular.neutralBraided TensorCat.Grading.componentRigid

variable {n : ℕ} {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M] [T2Space M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  {o : Manifold.Orientation J M} {g : C(M, X)} (P : Presentation φ w t d o g)
  {Cs : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs h) {ρ : PathDegree M G}
  {B B' : Set M} (hB : B = ∅) {e : M ≃ₜ M} (he : e '' B = B')
variable {k : Type w''} [Field k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  (S : BraidedGCrossed k G C) (c : ∀ g, (S.grading.component g).FullSubcategory)

local instance : PivotalCategoryB (S.grading.component 1).FullSubcategory :=
  (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h

variable {j : ℕ} (hj : j < (bookWord w).length)
  (Y : Component w → (S.grading.component 1).FullSubcategory)

/-- The factor of a slot of a stage: its colour, downwards. -/
abbrev slotFactor (j : ℕ) (i : Fin n) : (S.grading.component 1).FullSubcategory × Bool :=
  (Y (stageLab w j i), false)

variable (hfix : ∀ l y, (∃ i, (y : stdSimplex ℝ (Fin 4)) i = 0) →
  e (((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y) =
    ((bookLayering w).withHeights hh).cellMap P.isBookMap_bookMap l y)
  (hρ : P.IsRowLabelled ρ t d)

/-- The colour and direction of a triangle or slot of a stage of a letter are those of its strand
in the letter. -/
theorem stageFactor_eq (m : Fin 10) (y : PageStrand n) :
    Sum.elim (fun i => (((bookLayering w).withHeights hh).colour
          ((ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S)
            fun h => h).obj (letterStart n j + m) i,
          !(after (rowTable n) ((bookFlips w).take (letterStart n j + m)) i).2))
        (fun i => (Y (Component.mk w i), false))
        ((Equiv.sumCongr (wordIndex ((bookWord w).take j))
          (Braid.strandPerm ((bookWord w).take j))).symm y) =
      P.strandFactor hh ρ hB he S c hj (slotFactor S Y j) m y := by
  rcases y with y | y
  · refine Prod.ext rfl ?_
    show (!(after (rowTable n) _ ((wordIndex _).symm y)).2) = _
    rw [after_letterStart_add hj (Nat.lt_succ_iff.1 m.isLt)]
    rfl
  · rfl

include hfix hρ

/-- **The labels of the branches at a stage of a letter** are the factors of the entries of its
window. -/
theorem map_stageFactor (m : Fin 10) {y : Strand}
    (hy : y ∈ pictureRow (windowStep (bookWord w)[j].2 m)) :
    (expandStrand (bookWord w)[j] m y).map
        (Sum.elim (fun i => (((bookLayering w).withHeights hh).colour
            ((ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S)
              fun h => h).obj (letterStart n j + m) i,
            !(after (rowTable n) ((bookFlips w).take (letterStart n j + m)) i).2))
          (fun i => (Y (Component.mk w i), false)) ∘
          (Equiv.sumCongr (wordIndex ((bookWord w).take j))
            (Braid.strandPerm ((bookWord w).take j))).symm) =
      P.windowFactors hh ρ hB he S c hj (slotFactor S Y j) y := by
  rw [← P.map_strandFactor hh hB he S c hj (slotFactor S Y j) hfix hρ m hy]
  exact List.map_congr_left fun z _ => P.stageFactor_eq hh hB he S c hj Y m z

/-! ### The windows -/

variable {obj : Component w → C} {hobj : ∀ a, S.grading.component 1 (obj a)}
  {A A' : Boundary (S.grading.component 1).FullSubcategory} {D : Diagram A A'}
  {W : Finset (ℝ × ℝ)} {L : Set ℝ} (G₀ : StagedGerm D) (c₀ : Fin D.graph.coupons)

/-- **A window of a letter with the left slot below** from its cut, its coupon and the words
beside its legs. -/
theorem isLetterWindow (hb : (bookWord w)[j].2 = false) (m : Fin 9)
    (hi : (bookWord w)[j].1.val + 1 < (P.stageRow hh ρ j).blocks.length) :
    let Dd := (ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S)
      fun h => h
    let flip : Fin (bookFlips w).length := ⟨letterStart n j + m, letterFlip_lt hj m⟩
    let Ew := P.windowFactors hh ρ hB he S c hj (slotFactor S Y j)
    Cell.IsWindowCut G₀ (Cell.windowPlan m false) W L →
    (if flipPositive m false then
      Cell.IsCouponOf G₀ c₀ (fun i => Dd.obj (flip, i)) 2 0 1 3
    else Cell.IsCouponOf G₀ c₀ (fun i => Dd.obj (flip, i)) 1 3 2 0) →
    Arrow.mk (D.colouring.coupon c₀) = Arrow.mk (Dd.coupon flip) →
    G₀.toGerm.leftWord = flatMap' Ew ((letterRow m).take (flipPlace m)) →
    G₀.toGerm.rightWord = flatMap' Ew ((letterRow m).drop (flipPlace m + 2)) →
    ∀ {P₀ Q₀ : D.Row}, P₀.height = G₀.rowHeight false 0 → Q₀.height = G₀.rowHeight true 0 →
      IsLetterWindow c (windowAt c obj hobj (bookWord w)[j].1 (P.stageRow hh ρ j)
        (P.isRow_stageRow hh hρ j) hi) W L Ew m false G₀ P₀ Q₀ := by
  intro Dd flip Ew hcut hK harrow hl hr P₀ Q₀ hP hQ
  obtain ⟨hf, ht⟩ := P.coupon_letter hh hB he S c hj hfix hρ (obj := obj) (hobj := hobj) hb m hi
  refine ⟨hcut, ⟨c₀, ?_⟩, hl, hr, hP, hQ⟩
  have hcol : (fun i => Dd.obj (flip, i)) = PageWindow.faces c (windowAt c obj hobj
      (bookWord w)[j].1 (P.stageRow hh ρ j) (P.isRow_stageRow hh hρ j) hi) m := funext hf
  rw [hcol] at hK
  split_ifs at hK ht ⊢
  exacts [⟨hK, harrow.trans ht⟩, ⟨hK, harrow.trans ht⟩]

/-- **A window of a letter with the left slot above**, the last flip first. -/
theorem isLetterWindow_back (hb : (bookWord w)[j].2 = true) (m : Fin 9)
    (hi : (bookWord w)[j].1.val + 1 < (P.stageRow hh ρ (j + 1)).blocks.length) :
    let Dd := (ρ.labelling ((P.system hh hB).map e he)).data c (NeutralBraiding.ofCrossed S)
      fun h => h
    let flip : Fin (bookFlips w).length := ⟨letterStart n j + m.rev, letterFlip_lt hj m.rev⟩
    let Ew := P.windowFactors hh ρ hB he S c hj (slotFactor S Y j)
    Cell.IsWindowCut G₀ (Cell.windowPlan m true) W L →
    (if flipPositive m true then
      Cell.IsCouponOf G₀ c₀ (fun i => Dd.obj (flip, i)) 2 0 1 3
    else Cell.IsCouponOf G₀ c₀ (fun i => Dd.obj (flip, i)) 1 3 2 0) →
    Arrow.mk (D.colouring.coupon c₀) = Arrow.mk (Dd.coupon flip) →
    G₀.toGerm.leftWord = flatMap' Ew ((letterRow m).take (flipPlace m)) →
    G₀.toGerm.rightWord = flatMap' Ew ((letterRow m).drop (flipPlace m + 2)) →
    ∀ {P₀ Q₀ : D.Row}, P₀.height = G₀.rowHeight false 0 → Q₀.height = G₀.rowHeight true 0 →
      IsLetterWindow c (windowAt c obj hobj (bookWord w)[j].1 (P.stageRow hh ρ (j + 1))
        (P.isRow_stageRow hh hρ (j + 1)) hi) W L Ew m true G₀ P₀ Q₀ := by
  intro Dd flip Ew hcut hK harrow hl hr P₀ Q₀ hP hQ
  obtain ⟨hf, ht⟩ :=
    P.coupon_letter_back hh hB he S c hj hfix hρ (obj := obj) (hobj := hobj) hb m hi
  refine ⟨hcut, ⟨c₀, ?_⟩, hl, hr, hP, hQ⟩
  have hcol : (fun i => Dd.obj (flip, i)) = PageWindow.faces c (windowAt c obj hobj
      (bookWord w)[j].1 (P.stageRow hh ρ (j + 1)) (P.isRow_stageRow hh hρ (j + 1)) hi) m :=
    funext hf
  rw [hcol] at hK
  split_ifs at hK ht ⊢
  exacts [⟨hK, harrow.trans ht⟩, ⟨hK, harrow.trans ht⟩]

/-! ### The letter -/

omit [PivotalCategoryB C] hfix hρ in
/-- The sign of a flip of a letter is that of the coupon of its place in the crossing. -/
theorem positive_letterFlip (m : Fin 9) :
    ((bookFlips w)[letterStart n j + m.val]'(letterFlip_lt hj m)).positive =
      flipPositive (Cell.letterPlace (bookWord w)[j].2 m) (bookWord w)[j].2 := by
  cases hb : (bookWord w)[j].2 with
  | false =>
    simp only [getElem_bookFlips hj m.isLt, letterFlips, windowFlips, hb, List.getElem_map,
      List.getElem_ofFn, Flip.map, Fin.eta, Cell.letterPlace, cond_false, (flipPositive_eq m).1]
  | true =>
    simp only [getElem_bookFlips hj m.isLt, letterFlips, windowFlips, hb, List.getElem_map,
      List.getElem_ofFn, Flip.map, Flip.back, Fin.eta, Cell.letterPlace, cond_true,
      (flipPositive_eq m.rev).2]

variable {hθ : TensorCat.IsRibbon
    (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality)}

/-- **The slab of a letter of a book**: from the nine germs in the order of time, the bands between
them and the bands without crossings at its two ends, the picture of the letter between the
stages before and after it. -/
theorem hasSignedValue_bookLetter
    (hY : ∀ a, signedObj (Y a, false) = ⟨obj a, hobj a⟩)
    (germ : Fin 9 → StagedGerm D) (coupon : Fin 9 → Fin D.graph.coupons)
    (Pw : ℕ → D.Row) {P₀ Q₀ : D.Row} (hL : L ⊆ Set.Ioo 0 1)
    (hlow : ∀ m : Fin 9, (Pw (16 - 2 * m.val)).height = (germ m).rowHeight false 0)
    (hhigh : ∀ m : Fin 9, (Pw (17 - 2 * m.val)).height = (germ m).rowHeight true 0)
    (hlt : ∀ i < 17, (Pw i).height < (Pw (i + 1)).height)
    (hP₀ : P₀.height ∈ insert 0 L) (hQ₀ : Q₀.height ∈ insert 1 L)
    (hlt₀ : P₀.height < (Pw 0).height) (hlt₁ : (Pw 17).height < Q₀.height)
    (hcut : ∀ m, Cell.IsWindowCut (germ m)
      (Cell.windowPlan (Cell.letterPlace (bookWord w)[j].2 m) (bookWord w)[j].2) W L)
    (hK : ∀ m : Fin 9,
      let flip : Fin (bookFlips w).length := ⟨letterStart n j + m, letterFlip_lt hj m⟩
      let col := fun i => ((ρ.labelling ((P.system hh hB).map e he)).data c
        (NeutralBraiding.ofCrossed S) fun h => h).obj (flip, i)
      if (bookFlips w)[flip.val].positive then
        Cell.IsCouponOf (germ m) (coupon m) col 2 0 1 3
      else Cell.IsCouponOf (germ m) (coupon m) col 1 3 2 0)
    (harrow : ∀ m : Fin 9, Arrow.mk (D.colouring.coupon (coupon m)) =
      Arrow.mk (((ρ.labelling ((P.system hh hB).map e he)).data c
        (NeutralBraiding.ofCrossed S) fun h => h).coupon
          ⟨letterStart n j + m, letterFlip_lt hj m⟩))
    (hleft : ∀ m, let q := Cell.letterPlace (bookWord w)[j].2 m
      (germ m).toGerm.leftWord = flatMap' (P.windowFactors hh ρ hB he S c hj (slotFactor S Y j))
        ((letterRow q).take (flipPlace q)))
    (hright : ∀ m, let q := Cell.letterPlace (bookWord w)[j].2 m
      (germ m).toGerm.rightWord = flatMap' (P.windowFactors hh ρ hB he S c hj (slotFactor S Y j))
        ((letterRow q).drop (flipPlace q + 2)))
    (hforth : (bookWord w)[j].2 = false → ∀ q : Fin 8, HasBlockValue hθ D W L
      (P.windowFactors hh ρ hB he S c hj (slotFactor S Y j)) (Pw (15 - 2 * q)) (Pw (16 - 2 * q))
      (braidTo (blockObj _) _ (between_braidList q)))
    (hback : (bookWord w)[j].2 = true → ∀ q : Fin 8, HasBlockValue hθ D W L
      (P.windowFactors hh ρ hB he S c hj (slotFactor S Y j)) (Pw (15 - 2 * q)) (Pw (16 - 2 * q))
      (braidTo (blockObj _) _ (betweenBack_braidList q)))
    {E₀ E₁ : Strand → List ((S.grading.component 1).FullSubcategory × Bool)}
    {l₀ m₀ l₁ m₁ : List Strand} {h₀ : braidList [] l₀ = m₀} {h₁ : braidList [] l₁ = m₁}
    (hfirst : HasBlockValue hθ D W L E₀ P₀ (Pw 0) (braidTo (blockObj E₀) [] h₀))
    (hlast : HasBlockValue hθ D W L E₁ (Pw 17) Q₀ (braidTo (blockObj E₁) [] h₁))
    (hc : IsCrossing d (rimOf (P.rowEdge hh ρ))
      ((bookWord w)[j].1.val, (bookWord w)[j].2) (P.stageRow hh ρ j) (P.stageRow hh ρ (j + 1))) :
    HasSignedValue hθ D W L (BookPage.labelObj S) P₀ Q₀
      (letterPictureMap S c d obj hobj (rimOf (P.rowEdge hh ρ))
        ((bookWord w)[j].1.val, (bookWord w)[j].2) (P.stageRow hh ρ j) (P.stageRow hh ρ (j + 1))
        (P.isRow_stageRow hh hρ j) (P.isRow_stageRow hh hρ (j + 1)) hc) := by
  have hlen : ∀ i, (P.stageRow hh ρ i).blocks.length = n := fun i => List.length_ofFn
  have hbot : (Pw 0).height ∈ L := hlow 8 ▸ (hcut 8).level_mem false 0 (Nat.zero_le 4)
  have htop : (Pw 17).height ∈ L := hhigh 0 ▸ (hcut 0).level_mem true 0 (Nat.zero_le 4)
  have hmid : ∀ i, 0 < i → i < 17 → (Pw i).height ∈ L := fun i _ hi => by
    rcases Nat.even_or_odd' i with ⟨q, rfl | rfl⟩
    · have := hlow ⟨8 - q, by omega⟩
      rw [show 16 - 2 * (8 - q) = 2 * q by omega] at this
      exact this ▸ (hcut _).level_mem false 0 (Nat.zero_le 4)
    · have := hhigh ⟨8 - q, by omega⟩
      rw [show 17 - 2 * (8 - q) = 2 * q + 1 by omega] at this
      exact this ▸ (hcut _).level_mem true 0 (Nat.zero_le 4)
  have hup : ∀ i, i < 17 → (Pw i).height < (Pw 17).height := fun i hi => by
    have key : ∀ m, i < m → m ≤ 17 → (Pw i).height < (Pw m).height := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => exact fun h => hlt i (by omega)
      | succ m _ ih => exact fun h => (ih (by omega)).trans (hlt m (by omega))
    exact key 17 hi le_rfl
  suffices hval : HasSignedValue hθ D W L (BookPage.labelObj S) (Pw 0) (Pw 17)
      (letterPictureMap S c d obj hobj (rimOf (P.rowEdge hh ρ))
        ((bookWord w)[j].1.val, (bookWord w)[j].2) (P.stageRow hh ρ j) (P.stageRow hh ρ (j + 1))
        (P.isRow_stageRow hh hρ j) (P.isRow_stageRow hh hρ (j + 1)) hc) from
    hfirst.trans_signed
      (hval.trans_block hlast htop (Or.inr hbot) hQ₀ hL (hup 0 (by norm_num)) hlt₁)
      hbot hP₀ hQ₀ hL hlt₀ ((hup 0 (by norm_num)).trans hlt₁)
  have hsl : ∀ i, signedObj (slotFactor S Y j i) = ⟨obj (stageLab w j i), hobj _⟩ :=
    fun i => hY _
  generalize hb : (bookWord w)[j].2 = b at hc ⊢
  cases b with
  | false =>
    have hi : (bookWord w)[j].1.val + 1 < (P.stageRow hh ρ j).blocks.length := by
      rw [hlen]; omega
    refine hasSignedValue_letterPictureMap_false c obj hobj _ _ _
      (hasSignedValue_crossPicture_windows c obj hobj _ _ _ hi
        (P.signedObj_windowFactors hh hB he S c hj _ hfix hρ hsl hb hi)
        (P.windowFactors_old hh hB he S c hj _ hfix hρ hb hi)
        (P.windowFactors_new hh hB he S c hj _ hfix hρ hb hi) germ Pw hL (Or.inr hbot)
        (Or.inr htop) hmid hlt (fun m => ?_) (hforth hb))
    have hp : Cell.letterPlace (bookWord w)[j].2 m = m := by rw [hb]; rfl
    refine P.isLetterWindow hh hB he S c hj Y hfix hρ (germ m) (coupon m) hb m hi ?_ ?_ (harrow m)
      ?_ ?_ (hlow m) (hhigh m)
    · have := hcut m
      rw [hp, hb] at this
      exact this
    · have := hK m
      simp only [positive_letterFlip hj m] at this
      rw [hp, hb] at this
      exact this
    · simpa [hp] using hleft m
    · simpa [hp] using hright m
  | true =>
    have hi : (bookWord w)[j].1.val + 1 < (P.stageRow hh ρ (j + 1)).blocks.length := by
      rw [hlen]; omega
    refine hasSignedValue_letterPictureMap_true c obj hobj _ _ _
      (hasSignedValue_crossPictureBack_windows c obj hobj _ _ _ hi
        (P.signedObj_windowFactors_back hh hB he S c hj _ hfix hρ hsl hb hi)
        (P.windowFactors_old_back hh hB he S c hj _ hfix hρ hb hi)
        (P.windowFactors_new_back hh hB he S c hj _ hfix hρ hb hi) (fun m => germ m.rev) Pw hL
        (Or.inr hbot) (Or.inr htop) hmid hlt (fun m => ?_) (hback hb))
    have hp : Cell.letterPlace (bookWord w)[j].2 m.rev = m := by
      rw [hb]; exact Fin.rev_rev m
    have hrev : 8 - m.val = m.rev.val := by rw [Fin.val_rev]; omega
    refine P.isLetterWindow_back hh hB he S c hj Y hfix hρ (germ m.rev) (coupon m.rev) hb m hi
      ?_ ?_ (harrow m.rev) ?_ ?_ ?_ ?_
    · have := hcut m.rev
      rw [hp, hb] at this
      exact this
    · have := hK m.rev
      simp only [positive_letterFlip hj m.rev] at this
      rw [hp, hb] at this
      exact this
    · simpa [hp] using hleft m.rev
    · simpa [hp] using hright m.rev
    · rw [← hlow m.rev, ← hrev]
      congr 2
      omega
    · rw [← hhigh m.rev, ← hrev]
      congr 2
      omega

omit hfix in
/-- **The letters of the word of a book** are the excursions of all letters and the word. -/
theorem hasSignedValue_letters (R : ℕ → D.Row)
    (hv : ∀ j (hj : j < (bookWord w).length)
      (hc : IsCrossing d (rimOf (P.rowEdge hh ρ)) (letterCode (bookWord w)[j])
        (P.stageRow hh ρ j)
        (P.stageRow hh ρ (j + 1))),
      HasSignedValue hθ D W L (BookPage.labelObj S) (R (j + 1)) (R j)
        (letterPictureMap S c d obj hobj (rimOf (P.rowEdge hh ρ)) (letterCode (bookWord w)[j])
          (P.stageRow hh ρ j) (P.stageRow hh ρ (j + 1)) (P.isRow_stageRow hh hρ j)
          (P.isRow_stageRow hh hρ (j + 1)) hc))
    (hc : ∀ j (hj : j < ((excursion (allLetters n)).map letterCode ++ w.map letterCode).length),
      IsCrossing d (rimOf (P.rowEdge hh ρ))
        ((excursion (allLetters n)).map letterCode ++ w.map letterCode)[j]
        (P.stageRow hh ρ j) (P.stageRow hh ρ (j + 1)))
    (j : ℕ) (hj : j < ((excursion (allLetters n)).map letterCode ++ w.map letterCode).length) :
    HasSignedValue hθ D W L (BookPage.labelObj S) (R (j + 1)) (R j)
      (letterPictureMap S c d obj hobj (rimOf (P.rowEdge hh ρ))
        ((excursion (allLetters n)).map letterCode ++ w.map letterCode)[j] (P.stageRow hh ρ j)
        (P.stageRow hh ρ (j + 1)) (P.isRow_stageRow hh hρ j) (P.isRow_stageRow hh hρ (j + 1))
        (hc j hj)) := by
  have key : ∀ {code : ℕ × Bool} (hj' : j < (bookWord w).length)
      (_ : code = letterCode (bookWord w)[j])
      (h : IsCrossing d (rimOf (P.rowEdge hh ρ)) code (P.stageRow hh ρ j) (P.stageRow hh ρ (j + 1))),
      HasSignedValue hθ D W L (BookPage.labelObj S) (R (j + 1)) (R j)
        (letterPictureMap S c d obj hobj (rimOf (P.rowEdge hh ρ)) code (P.stageRow hh ρ j)
          (P.stageRow hh ρ (j + 1)) (P.isRow_stageRow hh hρ j) (P.isRow_stageRow hh hρ (j + 1))
          h) := by
    rintro _ hj' rfl h
    exact hv j hj' h
  refine key (by simpa [bookWord] using hj) ?_ _
  simp only [← List.map_append, List.getElem_map]
  rfl

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end
