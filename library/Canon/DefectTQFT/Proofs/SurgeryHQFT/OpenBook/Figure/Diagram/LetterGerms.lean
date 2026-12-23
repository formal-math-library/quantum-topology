/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.CrossingPatterns
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookChain
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterValue
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.WindowSlabs

/-!
# A letter from the germs of its windows

The germ of a flip of a crossing shows the coupon of its tetrahedron, with the legs turned and
crossed as its plan says, on the colours of the four faces.  These are the objects of the two
entries of the flip below and above it, so the germ has the coupon of the page as its value between
the two rows of blocks.  With the bands between the flips the nine germs give the crossing.

## Main definitions

* `DefectTQFT.BookPage.PageWindow.faces`: the colours of the faces of a tetrahedron of a window.
* `DefectTQFT.BookPage.PageWindow.oldLetter`, `newLetter`: the letters of the strands of a window.
* `DefectTQFT.BookPage.IsTetraCoupon`: a germ shows the coupon of a tetrahedron.
* `DefectTQFT.BookPage.IsLetterWindow`: a germ shows a flip of a crossing.

## Main results

* `DefectTQFT.BookPage.PageWindow.signedObj_oldLetter`, `signedObj_newLetter`: the objects of the
  letters.
* `DefectTQFT.BookPage.hasSignedValue_crossPicture_windows`,
  `hasSignedValue_crossPictureBack_windows`: the crossing and the crossing run backwards.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding DefectTQFT.BookPicture
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open DefectTQFT.SurgeryHQFT.OpenBook (Cell.IsWindowCut Cell.IsCouponOf Cell.windowPlan
  Cell.isTurnRight_windowPlan Cell.isTurnLeft_windowPlan Cell.isTurnTwice_windowPlan)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (between_braidList betweenBack_braidList)
open TangleB.RibbonCat (signedObj)

noncomputable section

universe w w' v u

namespace RibbonGraphB.Diagram.Germ.HasSpanValue

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {A B : Boundary C} {D : Diagram A B} {W : Finset (ℝ × ℝ)}
  {L : Set ℝ} {lo up : ℝ} {J : Type*} {G : Germ D lo up J} {z z' : ℝ}
  {es es' : List J} {P Q : D.Row} {M : Type w} {o : M → C} {d : M → ℕ} {pre post : List M}
  {lab : Strand → M} {E : Strand → List (C × Bool)}
  {hE : ∀ s, (E s).map signedObj = (rowLabels d pre post lab s).map o}
  {a b a' b' : Strand} {x y x' y' : C × Bool} {i : ℕ} {row : List Strand}

/-- The coupon of a window with a crossing of its blocks below. -/
theorem hasBlockValue_windowPair_below {p : Bool}
    {g : signedObj y ⊗ signedObj x ⟶ signedObj x' ⊗ signedObj y'}
    (h : G.HasSpanValue hθ W L z z' [] es es' [] (Mc := [x, y]) (Mc' := [x', y'])
      (crossMap p (signedObj x) (signedObj y) ≫ g))
    (hP : P.height = z) (hQ : Q.height = z')
    (hr : ∀ s ∈ [b, a, a', b'], ∀ blk c, s ≠ .rest blk c) (ha : E a = [x]) (hb : E b = [y])
    (ha' : E a' = [x']) (hb' : E b' = [y'])
    (pa : signedObj x = rowObj o d pre post lab a) (pb : signedObj y = rowObj o d pre post lab b)
    (pa' : signedObj x' = rowObj o d pre post lab a')
    (pb' : signedObj y' = rowObj o d pre post lab b')
    (eL : G.leftWord = flatMap' E (row.take i)) (eR : G.rightWord = flatMap' E (row.drop (i + 2)))
    {f : rowObj o d pre post lab b ⊗ rowObj o d pre post lab a ⟶
      rowObj o d pre post lab a' ⊗ rowObj o d pre post lab b'}
    (hg : g = (eqToHom pb ⊗ₘ eqToHom pa) ≫ f ≫ (eqToHom pa'.symm ⊗ₘ eqToHom pb'.symm))
    {m : List Strand} (hn : i ≤ row.length) (hm : m = replaced a b i row)
    (hw : braidList [(i, p)] m = replaced b a i row) :
    HasBlockValue hθ D W L E P Q (braidTo (fun c => listObj signedObj (E c)) [(i, p)] hw ≫
      pairAct (fun c => listObj signedObj (E c)) (windowPair o d pre post lab hE f)
        (pairAt i row)) := by
  rw [windowPair_eq_blockPair o d pre post lab hE hr hb ha ha' hb' pb pa pa' pb' f, ← hg]
  exact h.hasBlockValue_crossing_below hP hQ ha hb ha' hb' ((List.append_nil _).trans eL) eR
    (List.length_take_of_le hn).symm hm hw

/-- The coupon of a window with a crossing of its blocks above. -/
theorem hasBlockValue_windowPair_above {p : Bool}
    {g : signedObj x ⊗ signedObj y ⟶ signedObj y' ⊗ signedObj x'}
    (h : G.HasSpanValue hθ W L z z' [] es es' [] (Mc := [x, y]) (Mc' := [x', y'])
      (g ≫ crossMap p (signedObj y') (signedObj x')))
    (hP : P.height = z) (hQ : Q.height = z')
    (hr : ∀ s ∈ [a, b, b', a'], ∀ blk c, s ≠ .rest blk c) (ha : E a = [x]) (hb : E b = [y])
    (ha' : E a' = [x']) (hb' : E b' = [y'])
    (pa : signedObj x = rowObj o d pre post lab a) (pb : signedObj y = rowObj o d pre post lab b)
    (pa' : signedObj x' = rowObj o d pre post lab a')
    (pb' : signedObj y' = rowObj o d pre post lab b')
    (eL : G.leftWord = flatMap' E (row.take i)) (eR : G.rightWord = flatMap' E (row.drop (i + 2)))
    {f : rowObj o d pre post lab a ⊗ rowObj o d pre post lab b ⟶
      rowObj o d pre post lab b' ⊗ rowObj o d pre post lab a'}
    (hg : g = (eqToHom pa ⊗ₘ eqToHom pb) ≫ f ≫ (eqToHom pb'.symm ⊗ₘ eqToHom pa'.symm))
    {m : List Strand} (hn : i ≤ row.length) (hm : replaced a' b' i row = m)
    (hw : braidList [(i, p)] (replaced b' a' i row) = m) :
    HasBlockValue hθ D W L E P Q (pairAct (fun c => listObj signedObj (E c))
        (windowPair o d pre post lab hE f) (pairAt i row) ≫
      braidTo (fun c => listObj signedObj (E c)) [(i, p)] hw) := by
  rw [windowPair_eq_blockPair o d pre post lab hE hr ha hb hb' ha' pa pb pb' pa' f, ← hg]
  exact h.hasBlockValue_crossing_above hP hQ ha hb ha' hb' ((List.append_nil _).trans eL) eR
    (List.length_take_of_le hn).symm hm hw

end RibbonGraphB.Diagram.Germ.HasSpanValue

namespace DefectTQFT.BookPage

attribute [local instance] GModular.neutralBraided TensorCat.Grading.componentRigid

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type}
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C}

local instance : PivotalCategoryB (S.grading.component 1).FullSubcategory :=
  (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h

variable (c : ∀ g, (S.grading.component g).FullSubcategory) {d : ι → G}

/-- **The colours of the faces** of a tetrahedron, by their corners. -/
abbrev tetraFaces (T : Tetra G) (h : T.g02 = T.g01 * T.g12)
    (h' : T.g03 = T.g02 * T.g23 ∧ T.g13 = T.g12 * T.g23) :
    Fin 4 → (S.grading.component 1).FullSubcategory :=
  ![face₀ S c T h', face₁ S c T h', face₂ S c T h h', face₃ S c T h]

/-- **The colours of the faces** of the tetrahedron `m` of a window, by their corners. -/
def PageWindow.faces (ω : PageWindow (ι := ι) S d) (m : Fin 9) :
    Fin 4 → (S.grading.component 1).FullSubcategory :=
  let T := crossTetra d ω.u ω.ut ω.left ω.right ω.gap ω.leg ω.top m
  tetraFaces c T (crossTetra_face ω.isWindow m) (crossTetra_faces ω.isWindow m)

/-- The letters of the triangles of a window before the crossing. -/
def PageWindow.oldLetter (ω : PageWindow (ι := ι) S d) :
    Fin 10 → (S.grading.component 1).FullSubcategory × Bool :=
  let h := ω.isWindow
  ![(fallColour S c h.left_leg, true), (fallColour S c h.left_top, false),
    (fallColour S c (mul_one ω.left.leg).symm, false), (fallColour S c h.left_slot, true),
    (fallColour S c h.middle_leg, true), (fallColour S c h.middle_top, false),
    (fallColour S c (mul_one ω.right.leg).symm, false), (fallColour S c h.right_slot, true),
    (fallColour S c h.right_leg, true), (fallColour S c h.right_top, false)]

/-- The letters of the two new triangles of a flip. -/
def PageWindow.newLetter (ω : PageWindow (ι := ι) S d) (m : Fin 9) (b : Bool) :
    (S.grading.component 1).FullSubcategory × Bool :=
  (ω.faces c m (if b then ![1, 2, 3, 0, 2, 2, 1, 1, 2] m else ![0, 3, 0, 3, 1, 0, 2, 3, 1] m),
    if b then ![false, true, true, false, false, false, false, true, true] m
    else ![true, false, false, true, true, false, true, true, false] m)

variable {A B : Boundary (S.grading.component 1).FullSubcategory} {D : Diagram A B}

/-- **A germ shows the coupon of a tetrahedron**, positive for `true`: its legs meet in it, with
the colours of the faces. -/
def IsTetraCoupon (T : Tetra G) (h : T.g02 = T.g01 * T.g12)
    (h' : T.g03 = T.g02 * T.g23 ∧ T.g13 = T.g12 * T.g23) (pos : Bool) (G₀ : StagedGerm D) : Prop :=
  ∃ c₀, if pos then
      Cell.IsCouponOf G₀ c₀ (tetraFaces c T h h') 2 0 1 3 ∧
        Arrow.mk (D.colouring.coupon c₀) = Arrow.mk (positiveHom S c T h h')
    else
      Cell.IsCouponOf G₀ c₀ (tetraFaces c T h h') 1 3 2 0 ∧
        Arrow.mk (D.colouring.coupon c₀) = Arrow.mk (negativeHom S c T h h')

/-- The place of the pair of a flip in its row. -/
def flipPlace : Fin 9 → ℕ :=
  ![3, 13, 13, 3, 8, 15, 14, 1, 2]

/-- The coupon of a flip is that of a positive tetrahedron. -/
def flipPositive (m : Fin 9) (back : Bool) : Bool :=
  back != decide (m = 0 ∨ m = 1 ∨ m = 6 ∨ m = 8)

/-- **A germ shows a flip of a crossing**: it follows the plan, its coupon is the coupon of the
tetrahedron on the colours of the faces, and beside it stand the other entries of the row. -/
structure IsLetterWindow (ω : PageWindow (ι := ι) S d) (W : Finset (ℝ × ℝ)) (L : Set ℝ)
    (E : Strand → List ((S.grading.component 1).FullSubcategory × Bool)) (m : Fin 9) (back : Bool)
    (G : StagedGerm D) (P Q : D.Row) : Prop where
  cut : Cell.IsWindowCut G (Cell.windowPlan m back) W L
  coupon : IsTetraCoupon c (crossTetra d ω.u ω.ut ω.left ω.right ω.gap ω.leg ω.top m)
    (crossTetra_face ω.isWindow m) (crossTetra_faces ω.isWindow m) (flipPositive m back) G
  left : G.toGerm.leftWord = flatMap' E ((letterRow m).take (flipPlace m))
  right : G.toGerm.rightWord = flatMap' E ((letterRow m).drop (flipPlace m + 2))
  bottom : P.height = G.rowHeight false 0
  top : Q.height = G.rowHeight true 0

section

variable (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a)) (ω : PageWindow (ι := ι) S d)

/-- The letter of an old strand of a window has its object. -/
theorem PageWindow.signedObj_oldLetter (j : Fin 10) :
    signedObj (ω.oldLetter c j) = windowColour S c d obj hobj ω.isWindow (.old j) := by
  fin_cases j <;> rfl

/-- The letter of a new strand of a window has its object. -/
theorem PageWindow.signedObj_newLetter (m : Fin 9) (b : Bool) :
    signedObj (ω.newLetter c m b) = windowColour S c d obj hobj ω.isWindow (.new m b) := by
  fin_cases m <;> cases b <;> rfl

end

variable (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a)) {r : Rim G}
  {hθ : TensorCat.IsRibbon
    (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality)}
  {W : Finset (ℝ × ℝ)} {L : Set ℝ} (i : ℕ) (R : Row G ι) (h : IsRow d r R)
  (hi : i + 1 < R.blocks.length)
  {E : Strand → List ((S.grading.component 1).FullSubcategory × Bool)}

/-- Transports along equalities of an object with itself drop. -/
private theorem eq_transport {D₀ : Type*} [Category D₀] [MonoidalCategory D₀]
    {X Y X' Y' : D₀} {f g : X ⊗ Y ⟶ X' ⊗ Y'} (h : g = f) :
    g = (eqToHom (rfl : X = X) ⊗ₘ eqToHom (rfl : Y = Y)) ≫ f ≫
      (eqToHom (rfl : X' = X').symm ⊗ₘ eqToHom (rfl : Y' = Y').symm) := by
  simp [h]

/-- **A crossing from the germs of its nine windows** and the bands between them. -/
theorem hasSignedValue_crossPicture_windows
    (hE : ∀ s, (E s).map signedObj =
      (PageWindow.labels c obj hobj (windowAt c obj hobj i R h hi) s).map (labelObj S))
    (hold : ∀ j, E (.old j) = [PageWindow.oldLetter c (windowAt c obj hobj i R h hi) j])
    (hnew : ∀ m b, E (.new m b) = [PageWindow.newLetter c (windowAt c obj hobj i R h hi) m b])
    (germ : Fin 9 → StagedGerm D) (P : ℕ → D.Row) (hL : L ⊆ Set.Ioo 0 1)
    (hbot : (P 0).height ∈ insert 0 L) (htop : (P 17).height ∈ insert 1 L)
    (hmid : ∀ j, 0 < j → j < 17 → (P j).height ∈ L)
    (hlt : ∀ j < 17, (P j).height < (P (j + 1)).height)
    (hgerm : ∀ m, IsLetterWindow c (windowAt c obj hobj i R h hi) W L E m false (germ m) (P (16 - 2 * m.val))
      (P (17 - 2 * m.val)))
    (b : ∀ k : Fin 8, HasBlockValue hθ D W L E (P (15 - 2 * k)) (P (16 - 2 * k))
      (braidTo (blockObj E) _ (between_braidList k))) :
    HasSignedValue hθ D W L (labelObj S) (P 0) (P 17) (crossPicture S c d obj hobj r i R h) := by
  refine hasSignedValue_crossPicture c obj hobj i R h hi hE
    (hasBlockValue_letterPicture_windows hL hbot htop hmid hlt
      (c₈ := ?_) (c₇ := ?_) (c₆ := ?_) (c₅ := ?_) (c₄ := ?_) (c₃ := ?_) (c₂ := ?_) (c₁ := ?_)
      (c₀ := ?_) b)
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 8
    exact (hS.hasSpanValue_turnRight hK Cell.isTurnRight_windowPlan.2.2.2.2
      (positiveHom S c _ _ _) ht.symm).hasBlockValue_windowPair hP hQ (by simp)
      (hnew 8 false) (hnew 8 true) (hnew 7 false) (hnew 4 true) rfl rfl rfl rfl
      ((List.append_nil _).trans hl) hr
      (eq_transport (ObjectProperty.hom_ext _ (positiveRight_eq_turn S c _ _ _)))
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 7
    exact (hS.hasSpanValue_lowSeven hK
      (negativeHom S c _ _ _) ht.symm).hasBlockValue_windowPair hP hQ (by simp)
      (hnew 7 true) (hnew 7 false) (hold 0) (hnew 2 true) rfl rfl rfl rfl
      ((List.append_nil _).trans hl) hr (eq_transport rfl)
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 6
    exact (hS.hasSpanValue_turnRight hK Cell.isTurnRight_windowPlan.2.2.2.1
      (positiveHom S c _ _ _) ht.symm).hasBlockValue_windowPair hP hQ (by simp)
      (hnew 6 true) (hnew 6 false) (hnew 4 false) (hnew 5 false) rfl rfl rfl rfl
      ((List.append_nil _).trans hl) hr
      (eq_transport (ObjectProperty.hom_ext _ (positiveRight_eq_turn S c _ _ _)))
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 5
    exact (hS.hasSpanValue_turnTwice hK Cell.isTurnTwice_windowPlan.1
      (negativeHom S c _ _ _) ht.symm).hasBlockValue_windowPair hP hQ (by simp)
      (hnew 5 false) (hnew 5 true) (hnew 3 true) (hold 9) rfl rfl rfl rfl
      ((List.append_nil _).trans hl) hr
      (eq_transport (ObjectProperty.hom_ext _ (negativeHalf_eq_turns S c _ _ _)))
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 4
    exact (hS.hasSpanValue_turnRight hK Cell.isTurnRight_windowPlan.2.2.1
      (negativeHom S c _ _ _) ht.symm).hasBlockValue_windowPair hP hQ (by simp)
      (hnew 4 true) (hnew 4 false) (hnew 0 false) (hnew 1 false) rfl rfl rfl rfl
      ((List.append_nil _).trans hl) hr
      (eq_transport (ObjectProperty.hom_ext _ (negativeRight_eq_turn S c _ _ _)))
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 3
    exact (hS.hasSpanValue_turnLeft hK Cell.isTurnLeft_windowPlan.2.1
      (negativeHom S c _ _ _) ht.symm).hasBlockValue_windowPair hP hQ (by simp)
      (hnew 3 false) (hnew 3 true) (hnew 0 true) (hold 8) rfl rfl rfl rfl
      ((List.append_nil _).trans hl) hr
      (eq_transport (ObjectProperty.hom_ext _ (negativeLeft_eq_turn S c _ _ _)))
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 2
    exact (hS.hasSpanValue_turnLeft hK Cell.isTurnLeft_windowPlan.1
      (negativeHom S c _ _ _) ht.symm).hasBlockValue_windowPair hP hQ (by simp)
      (hnew 2 true) (hnew 2 false) (hold 1) (hnew 1 true) rfl rfl rfl rfl
      ((List.append_nil _).trans hl) hr
      (eq_transport (ObjectProperty.hom_ext _ (negativeLeft_eq_turn S c _ _ _)))
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 1
    refine (hS.hasSpanValue_lowOne hK
      (positiveHom S c _ _ _) ht.symm).hasBlockValue_windowPair_below hP hQ (by simp)
      (hnew 1 false) (hnew 1 true) (hold 3) (hold 5) rfl rfl rfl rfl hl hr
      ?_ (by decide) (by decide) _
    exact eq_transport (ObjectProperty.hom_ext _ (positiveSaddle_eq_cross S c _ _ _))
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 0
    refine (hS.hasSpanValue_lowZero hK
      (positiveHom S c _ _ _) ht.symm).hasBlockValue_windowPair_below hP hQ (by simp)
      (hnew 0 true) (hnew 0 false) (hold 4) (hold 6) rfl rfl rfl rfl hl hr
      ?_ (by decide) (by decide) _
    exact eq_transport (ObjectProperty.hom_ext _ (positiveSaddleTurned_eq_turns S c _ _ _))

/-- **A crossing run backwards from the germs of its nine windows** and the bands between them. -/
theorem hasSignedValue_crossPictureBack_windows
    (hE : ∀ s, (E s).map signedObj =
      (PageWindow.labels c obj hobj (windowAt c obj hobj i R h hi) s).map (labelObj S))
    (hold : ∀ j, E (.old j) = [PageWindow.oldLetter c (windowAt c obj hobj i R h hi) j])
    (hnew : ∀ m b, E (.new m b) = [PageWindow.newLetter c (windowAt c obj hobj i R h hi) m b])
    (germ : Fin 9 → StagedGerm D) (P : ℕ → D.Row) (hL : L ⊆ Set.Ioo 0 1)
    (hbot : (P 0).height ∈ insert 0 L) (htop : (P 17).height ∈ insert 1 L)
    (hmid : ∀ j, 0 < j → j < 17 → (P j).height ∈ L)
    (hlt : ∀ j < 17, (P j).height < (P (j + 1)).height)
    (hgerm : ∀ m, IsLetterWindow c (windowAt c obj hobj i R h hi) W L E m true (germ m) (P (2 * m.val))
      (P (2 * m.val + 1)))
    (b : ∀ k : Fin 8, HasBlockValue hθ D W L E (P (15 - 2 * k)) (P (16 - 2 * k))
      (braidTo (blockObj E) _ (betweenBack_braidList k))) :
    HasSignedValue hθ D W L (labelObj S) (P 0) (P 17) (crossPictureBack S c d obj hobj r i R h) := by
  refine hasSignedValue_crossPictureBack c obj hobj i R h hi hE
    (hasBlockValue_letterPictureBack_windows hL hbot htop hmid hlt
      (c₀ := ?_) (c₁ := ?_) (c₂ := ?_) (c₃ := ?_) (c₄ := ?_) (c₅ := ?_) (c₆ := ?_) (c₇ := ?_)
      (c₈ := ?_) b)
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 0
    refine (hS.hasSpanValue_lowZeroBack hK
      (negativeHom S c _ _ _) ht.symm).hasBlockValue_windowPair_above hP hQ (by simp)
      (hold 4) (hold 6) (hnew 0 true) (hnew 0 false) rfl rfl rfl rfl hl hr
      ?_ (by decide) (by decide) _
    exact eq_transport (ObjectProperty.hom_ext _ (negativeSaddleTurned_eq_turns S c _ _ _))
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 1
    refine (hS.hasSpanValue_lowOneBack hK
      (negativeHom S c _ _ _) ht.symm).hasBlockValue_windowPair_above hP hQ (by simp)
      (hold 3) (hold 5) (hnew 1 false) (hnew 1 true) rfl rfl rfl rfl hl hr
      ?_ (by decide) (by decide) _
    exact eq_transport (ObjectProperty.hom_ext _ (negativeSaddle_eq_cross S c _ _ _))
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 2
    exact (hS.hasSpanValue_turnRight hK Cell.isTurnRight_windowPlan.1
      (positiveHom S c _ _ _) ht.symm).hasBlockValue_windowPair hP hQ (by simp)
      (hold 1) (hnew 1 true) (hnew 2 true) (hnew 2 false) rfl rfl rfl rfl
      ((List.append_nil _).trans hl) hr
      (eq_transport (ObjectProperty.hom_ext _ (positiveRight_eq_turn S c _ _ _)))
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 3
    exact (hS.hasSpanValue_turnRight hK Cell.isTurnRight_windowPlan.2.1
      (positiveHom S c _ _ _) ht.symm).hasBlockValue_windowPair hP hQ (by simp)
      (hnew 0 true) (hold 8) (hnew 3 false) (hnew 3 true) rfl rfl rfl rfl
      ((List.append_nil _).trans hl) hr
      (eq_transport (ObjectProperty.hom_ext _ (positiveRight_eq_turn S c _ _ _)))
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 4
    exact (hS.hasSpanValue_turnLeft hK Cell.isTurnLeft_windowPlan.2.2.1
      (positiveHom S c _ _ _) ht.symm).hasBlockValue_windowPair hP hQ (by simp)
      (hnew 0 false) (hnew 1 false) (hnew 4 true) (hnew 4 false) rfl rfl rfl rfl
      ((List.append_nil _).trans hl) hr
      (eq_transport (ObjectProperty.hom_ext _ (positiveLeft_eq_turn S c _ _ _)))
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 5
    exact (hS.hasSpanValue_turnTwice hK Cell.isTurnTwice_windowPlan.2
      (positiveHom S c _ _ _) ht.symm).hasBlockValue_windowPair hP hQ (by simp)
      (hnew 3 true) (hold 9) (hnew 5 false) (hnew 5 true) rfl rfl rfl rfl
      ((List.append_nil _).trans hl) hr
      (eq_transport (ObjectProperty.hom_ext _ (positiveHalf_eq_turns S c _ _ _)))
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 6
    exact (hS.hasSpanValue_turnLeft hK Cell.isTurnLeft_windowPlan.2.2.2.1
      (negativeHom S c _ _ _) ht.symm).hasBlockValue_windowPair hP hQ (by simp)
      (hnew 4 false) (hnew 5 false) (hnew 6 true) (hnew 6 false) rfl rfl rfl rfl
      ((List.append_nil _).trans hl) hr
      (eq_transport (ObjectProperty.hom_ext _ (negativeLeft_eq_turn S c _ _ _)))
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 7
    exact (hS.hasSpanValue_lowSevenBack hK
      (positiveHom S c _ _ _) ht.symm).hasBlockValue_windowPair hP hQ (by simp)
      (hold 0) (hnew 2 true) (hnew 7 true) (hnew 7 false) rfl rfl rfl rfl
      ((List.append_nil _).trans hl) hr (eq_transport rfl)
  · obtain ⟨hS, ⟨c₀, hK, ht⟩, hl, hr, hP, hQ⟩ := hgerm 8
    exact (hS.hasSpanValue_turnLeft hK Cell.isTurnLeft_windowPlan.2.2.2.2
      (negativeHom S c _ _ _) ht.symm).hasBlockValue_windowPair hP hQ (by simp)
      (hnew 7 false) (hnew 4 true) (hnew 8 false) (hnew 8 true) rfl rfl rfl rfl
      ((List.append_nil _).trans hl) hr
      (eq_transport (ObjectProperty.hom_ext _ (negativeLeft_eq_turn S c _ _ _)))

end DefectTQFT.BookPage

end
