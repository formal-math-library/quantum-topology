/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.LetterGerms
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.RestValue
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BraidSlabs

/-!
# An excursion at rest from the germs of its windows

An excursion at rest is a flip and back: the germ of the inverse flip below, that of the flip on
top and a band between them that does nothing.  The germs show the coupon of the tetrahedron with
its legs turned as the plans say; a crossing beside the coupon occurs in both and cancels.  So
each pair of germs is the pair of coupons of the excursion on two neighbouring objects of the page.
At a corner through which another excursion passes, a germ is taken up to its crossing only.

## Main definitions

* `DefectTQFT.BookPage.IsRestWindow`: a germ shows a flip at rest.

## Main results

* `DefectTQFT.BookPage.hasSignedValue_turnLeft_turnRight`,
  `hasSignedValue_turnRight_turnLeft`: the excursions with one turn.
* `DefectTQFT.BookPage.hasSignedValue_highRight`, `hasSignedValue_lowLeft`: those with a crossing.
* `DefectTQFT.BookPage.hasSignedValue_cornerPair`: the excursion at a corner.
* `DefectTQFT.BookPage.hasSignedValue_negativeRight`, `hasSignedValue_positiveLeft`: the two flips
  at a corner without their crossings.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding DefectTQFT.BookPicture
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open DefectTQFT.SurgeryHQFT.OpenBook
open TangleB.RibbonCat (signedObj)

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

attribute [local instance] GModular.neutralBraided TensorCat.Grading.componentRigid

variable {k : Type w} [Field k] {G : Type w'} [Group G]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C}

local instance : PivotalCategoryB (S.grading.component 1).FullSubcategory :=
  (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h

/-- Transports along equalities of an object with itself drop. -/
private theorem transport_eq {D₀ : Type*} [Category D₀] [MonoidalCategory D₀]
    {X Y X' Y' : D₀} {f g : X ⊗ Y ⟶ X' ⊗ Y'} (h : g = f) :
    (eqToHom (rfl : X = X) ⊗ₘ eqToHom (rfl : Y = Y)) ≫ f =
      g ≫ (eqToHom (rfl : X' = X') ⊗ₘ eqToHom (rfl : Y' = Y')) := by
  simp [h]

/-- Spectators on the left of a span without further strands. -/
private theorem left_nil {α β ι : Type*} {f : α → β} {g : ι → α} {u : List α} {v : List β}
    (hu : u.map f = v) : (u ++ ([] : List ι).map g).map f = v :=
  (congrArg (List.map f) (List.append_nil u)).trans hu

/-- A crossing and the crossing back undo each other. -/
private theorem comp_crossMap_crossMap {D₀ : Type*} [Category D₀] [MonoidalCategory D₀]
    [BraidedCategory D₀] {X Y A B : D₀} (f : X ⟶ A ⊗ B) (g : A ⊗ B ⟶ Y) :
    (f ≫ Autonomous.crossMap false A B) ≫ Autonomous.crossMap true B A ≫ g = f ≫ g := by
  simp [Autonomous.crossMap]

variable (c : ∀ g, (S.grading.component g).FullSubcategory)
variable {A B : Boundary (S.grading.component 1).FullSubcategory} {D : Diagram A B}

/-- **A germ shows a flip at rest**: it follows the plan, its coupon is that of the tetrahedron,
and beside it stand letters with the other objects of the page. -/
structure IsRestWindow (T : Tetra G) (h : T.g02 = T.g01 * T.g12)
    (h' : T.g03 = T.g02 * T.g23 ∧ T.g13 = T.g12 * T.g23) (pos : Bool) (plan : Cell.WindowPlan)
    (W : Finset (ℝ × ℝ)) (L : Set ℝ) (pre post : List (PageLabel S)) (G₀ : StagedGerm D) :
    Prop where
  cut : Cell.IsWindowCut G₀ plan W L
  coupon : IsTetraCoupon c T h h' pos G₀
  left : G₀.toGerm.leftWord.map signedObj = pre.map (labelObj S)
  right : G₀.toGerm.rightWord.map signedObj = post.map (labelObj S)

variable {hθ : TensorCat.IsRibbon
    (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality)}
  {W : Finset (ℝ × ℝ)} {L : Set ℝ} {T : Tetra G} {h : T.g02 = T.g01 * T.g12}
  {h' : T.g03 = T.g02 * T.g23 ∧ T.g13 = T.g12 * T.g23} {pre post : List (PageLabel S)}
  {plan₀ plan₁ : Cell.WindowPlan} {G₀ G₁ : StagedGerm D} {i j i' j' : Fin 3} {P : ℕ → D.Row}

/-- The rows about two germs with a band between them: where they stand and that they are cuts. -/
structure IsExcursion (G₀ G₁ : StagedGerm D) (L : Set ℝ) (P : ℕ → D.Row) : Prop where
  bottom₀ : (P 0).height = G₀.rowHeight false 0
  top₀ : (P 1).height = G₀.rowHeight true 0
  bottom₁ : (P 2).height = G₁.rowHeight false 0
  top₁ : (P 3).height = G₁.rowHeight true 0
  subset : L ⊆ Set.Ioo 0 1
  bottom_mem : (P 0).height ∈ insert 0 L
  top_mem : (P 3).height ∈ insert 1 L
  mid_mem : ∀ n, 0 < n → n < 3 → (P n).height ∈ L
  lt : ∀ n < 3, (P n).height < (P (n + 1)).height

/-- The three slabs of an excursion. -/
private theorem IsExcursion.there_and_back {M : Type*}
    {o : M → (S.grading.component 1).FullSubcategory} {x y x' y' x'' y'' : M}
    {g₁ : o x ⊗ o y ⟶ o x' ⊗ o y'} {g₂ : o x' ⊗ o y' ⟶ o x'' ⊗ o y''} {l : List (Option M)}
    {g : o x ⊗ o y ⟶ o x'' ⊗ o y''} (hX : IsExcursion G₀ G₁ L P) (hg : g = g₁ ≫ g₂)
    (ha : HasSignedValue hθ D W L o (P 0) (P 1) (pairAct o g₁ l))
    (hm : HasBraidValue hθ D W L [] (P 1) (P 2))
    (hb : HasSignedValue hθ D W L o (P 2) (P 3) (pairAct o g₂ l)) :
    HasSignedValue hθ D W L o (P 0) (P 3) (pairAct o g l) :=
  hg ▸ HasSignedValue.there_and_back ha (hm.hasSignedValue ha.snd.fst rfl) hb hX.subset
    hX.bottom_mem
    (hX.mid_mem 1 (by omega) (by omega)) (hX.mid_mem 2 (by omega) (by omega)) hX.top_mem
    (hX.lt 0 (by omega)) (hX.lt 1 (by omega)) (hX.lt 2 (by omega))

/-- **Back by a turn to the left, out by a turn to the right**: the excursions in the middle and at
the sides. -/
theorem hasSignedValue_turnLeft_turnRight (h₀ : plan₀.IsTurnLeft 1 3 2 0 0 0)
    (h₁ : plan₁.IsTurnRight 2 0 1 3 0 0)
    (hG₀ : IsRestWindow c T h h' false plan₀ W L pre post G₀)
    (hG₁ : IsRestWindow c T h h' true plan₁ W L pre post G₁) (hX : IsExcursion G₀ G₁ L P)
    (hband : HasBraidValue hθ D W L [] (P 1) (P 2)) :
    HasSignedValue hθ D W L (labelObj S) (P 0) (P 3) (pairAct (labelObj S)
      (a := (i, fallColour S c h)) (b := (j, riseColour S c h'.2))
      (a' := (i, fallColour S c h)) (b' := (j, riseColour S c h'.2))
      (ObjectProperty.homMk (negativeLeft S c T h ≫ positiveRight S c T h))
      (pre.map some ++ none :: post.map some)) := by
  obtain ⟨hS₀, ⟨c₀, hK₀, ht₀⟩, hl₀, hr₀⟩ := hG₀
  obtain ⟨hS₁, ⟨c₁, hK₁, ht₁⟩, hl₁, hr₁⟩ := hG₁
  refine hX.there_and_back (x' := (0, riseColour S c h'.1))
    (y' := (0, fallColour S c (g03_eq h h'))) (g₁ := ObjectProperty.homMk
    (negativeLeft S c T h))
    (g₂ := ObjectProperty.homMk (positiveRight S c T h))
    rfl ?_ hband ?_
  · exact (hS₀.hasSpanValue_turnLeft hK₀ h₀ (negativeHom S c T h h') ht₀.symm).hasSignedValue
      hX.bottom₀ hX.top₀ (left_nil hl₀) hr₀ rfl rfl rfl rfl
      (transport_eq (ObjectProperty.hom_ext _ (negativeLeft_eq_turn S c T h h')))
  · exact (hS₁.hasSpanValue_turnRight hK₁ h₁ (positiveHom S c T h h') ht₁.symm).hasSignedValue
      hX.bottom₁ hX.top₁ (left_nil hl₁) hr₁ rfl rfl rfl rfl
      (transport_eq (ObjectProperty.hom_ext _ (positiveRight_eq_turn S c T h h')))

/-- **Back by a turn to the right, out by a turn to the left**: the excursions below on the right
and above on the left. -/
theorem hasSignedValue_turnRight_turnLeft (h₀ : plan₀.IsTurnRight 2 0 1 3 0 0)
    (h₁ : plan₁.IsTurnLeft 1 3 2 0 0 0)
    (hG₀ : IsRestWindow c T h h' true plan₀ W L pre post G₀)
    (hG₁ : IsRestWindow c T h h' false plan₁ W L pre post G₁) (hX : IsExcursion G₀ G₁ L P)
    (hband : HasBraidValue hθ D W L [] (P 1) (P 2)) :
    HasSignedValue hθ D W L (labelObj S) (P 0) (P 3) (pairAct (labelObj S)
      (a := (i, riseColour S c h'.1)) (b := (j, fallColour S c (g03_eq h h')))
      (a' := (i, riseColour S c h'.1)) (b' := (j, fallColour S c (g03_eq h h')))
      (ObjectProperty.homMk (positiveRight S c T h ≫ negativeLeft S c T h))
      (pre.map some ++ none :: post.map some)) := by
  obtain ⟨hS₀, ⟨c₀, hK₀, ht₀⟩, hl₀, hr₀⟩ := hG₀
  obtain ⟨hS₁, ⟨c₁, hK₁, ht₁⟩, hl₁, hr₁⟩ := hG₁
  refine hX.there_and_back (x' := (0, fallColour S c h))
    (y' := (0, riseColour S c h'.2)) (g₁ := ObjectProperty.homMk
    (positiveRight S c T h))
    (g₂ := ObjectProperty.homMk (negativeLeft S c T h))
    rfl ?_ hband ?_
  · exact (hS₀.hasSpanValue_turnRight hK₀ h₀ (positiveHom S c T h h') ht₀.symm).hasSignedValue
      hX.bottom₀ hX.top₀ (left_nil hl₀) hr₀ rfl rfl rfl rfl
      (transport_eq (ObjectProperty.hom_ext _ (positiveRight_eq_turn S c T h h')))
  · exact (hS₁.hasSpanValue_turnLeft hK₁ h₁ (negativeHom S c T h h') ht₁.symm).hasSignedValue
      hX.bottom₁ hX.top₁ (left_nil hl₁) hr₁ rfl rfl rfl rfl
      (transport_eq (ObjectProperty.hom_ext _ (negativeLeft_eq_turn S c T h h')))

/-- **The excursion above on the right**: the two coupons with a crossing between them that
cancels. -/
theorem hasSignedValue_highRight
    (hG₀ : IsRestWindow c T h h' true (Cell.restPlan .highRight true) W L pre post G₀)
    (hG₁ : IsRestWindow c T h h' false (Cell.restPlan .highRight false) W L pre post G₁)
    (hX : IsExcursion G₀ G₁ L P)
    (hband : HasBraidValue hθ D W L [] (P 1) (P 2)) :
    HasSignedValue hθ D W L (labelObj S) (P 0) (P 3) (pairAct (labelObj S)
      (a := (i, fallColour S c (g03_eq h h'))) (b := (j, fallColour S c h'.2))
      (a' := (i, fallColour S c (g03_eq h h'))) (b' := (j, fallColour S c h'.2))
      (ObjectProperty.homMk (positive S c T h ≫ negative S c T h))
      (pre.map some ++ none :: post.map some)) := by
  obtain ⟨hS₀, ⟨c₀, hK₀, ht₀⟩, hl₀, hr₀⟩ := hG₀
  obtain ⟨hS₁, ⟨c₁, hK₁, ht₁⟩, hl₁, hr₁⟩ := hG₁
  have e : ObjectProperty.homMk (positive S c T h ≫ negative S c T h) =
      (positiveHom S c T h h' ≫ Autonomous.crossMap false (face₁ S c T h') (face₃ S c T h)) ≫
        Autonomous.crossMap true (face₃ S c T h) (face₁ S c T h') ≫ negativeHom S c T h h' :=
    (comp_crossMap_crossMap (positiveHom S c T h h') (negativeHom S c T h h')).symm
  refine hX.there_and_back (x := (i, fallColour S c (g03_eq h h')))
    (y := (j, fallColour S c h'.2))
    (x' := (0, fallColour S c h))
    (y' := (0, fallColour S c h'.1))
    (x'' := (i, fallColour S c (g03_eq h h')))
    (y'' := (j, fallColour S c h'.2)) e ?_ hband ?_
  · exact (hS₀.hasSpanValue_highRightBack hK₀ (positiveHom S c T h h') ht₀.symm).hasSignedValue
      hX.bottom₀ hX.top₀ (left_nil hl₀) hr₀ rfl rfl rfl rfl
      (transport_eq rfl)
  · exact (hS₁.hasSpanValue_highRight hK₁ (negativeHom S c T h h') ht₁.symm).hasSignedValue
      hX.bottom₁ hX.top₁ (left_nil hl₁) hr₁ rfl rfl rfl rfl
      (transport_eq rfl)

/-- **The excursion below on the left**: the coupons turned half round with a crossing between
them that cancels. -/
theorem hasSignedValue_lowLeft
    (hG₀ : IsRestWindow c T h h' true (Cell.restPlan .lowLeft true) W L pre post G₀)
    (hG₁ : IsRestWindow c T h h' false (Cell.restPlan .lowLeft false) W L pre post G₁)
    (hX : IsExcursion G₀ G₁ L P)
    (hband : HasBraidValue hθ D W L [] (P 1) (P 2)) :
    HasSignedValue hθ D W L (labelObj S) (P 0) (P 3) (pairAct (labelObj S)
      (a := (i, riseColour S c h)) (b := (j, riseColour S c h'.1))
      (a' := (i, riseColour S c h)) (b' := (j, riseColour S c h'.1))
      (ObjectProperty.homMk (positiveHalf S c T h ≫ negativeHalf S c T h))
      (pre.map some ++ none :: post.map some)) := by
  obtain ⟨hS₀, ⟨c₀, hK₀, ht₀⟩, hl₀, hr₀⟩ := hG₀
  obtain ⟨hS₁, ⟨c₁, hK₁, ht₁⟩, hl₁, hr₁⟩ := hG₁
  let p : riseColour S c h ⊗ riseColour S c h'.1 ⟶
      riseColour S c h'.2 ⊗ riseColour S c (g03_eq h h') :=
    ObjectProperty.homMk (positiveHalf S c T h)
  let q : riseColour S c h'.2 ⊗ riseColour S c (g03_eq h h') ⟶
      riseColour S c h ⊗ riseColour S c h'.1 :=
    ObjectProperty.homMk (negativeHalf S c T h)
  have e : p ≫ q =
      (p ≫
          Autonomous.crossMap false (riseColour S c h'.2) (riseColour S c (g03_eq h h'))) ≫
        Autonomous.crossMap true (riseColour S c (g03_eq h h')) (riseColour S c h'.2) ≫
          q :=
    (comp_crossMap_crossMap p q).symm
  refine hX.there_and_back (x := (i, riseColour S c h))
    (y := (j, riseColour S c h'.1))
    (x' := (0, riseColour S c (g03_eq h h')))
    (y' := (0, riseColour S c h'.2))
    (x'' := (i, riseColour S c h))
    (y'' := (j, riseColour S c h'.1)) e ?_ hband ?_
  · exact (hS₀.hasSpanValue_lowLeftBack hK₀ (positiveHom S c T h h') ht₀.symm).hasSignedValue
      hX.bottom₀ hX.top₀ (left_nil hl₀) hr₀ rfl rfl rfl rfl
      (transport_eq (congrArg (· ≫ _)
        (ObjectProperty.hom_ext _ (positiveHalf_eq_turns S c T h h'))))
  · exact (hS₁.hasSpanValue_lowLeft hK₁ (negativeHom S c T h h') ht₁.symm).hasSignedValue
      hX.bottom₁ hX.top₁ (left_nil hl₁) hr₁ rfl rfl rfl rfl
      (transport_eq (congrArg (_ ≫ ·)
        (ObjectProperty.hom_ext _ (negativeHalf_eq_turns S c T h h'))))

variable {n : ℕ} {s : Cell.RestKind n}

/-- **The excursion at a corner**: its two coupons with the crossings that cancel. -/
theorem hasSignedValue_cornerPair (hs : s = .cornerLeft n ∨ s = .cornerRight n)
    (hG₀ : IsRestWindow c T h h' false (Cell.restPlan s true) W L pre post G₀)
    (hG₁ : IsRestWindow c T h h' true (Cell.restPlan s false) W L pre post G₁)
    (hX : IsExcursion G₀ G₁ L P)
    (hband : HasBraidValue hθ D W L [] (P 1) (P 2)) :
    HasSignedValue hθ D W L (labelObj S) (P 0) (P 3) (pairAct (labelObj S)
      (a := (i, riseColour S c (g03_eq h h'))) (b := (j, fallColour S c h'.1))
      (a' := (i, riseColour S c (g03_eq h h'))) (b' := (j, fallColour S c h'.1))
      (ObjectProperty.homMk (cornerPair S c T h))
      (pre.map some ++ none :: post.map some)) := by
  obtain ⟨hS₀, ⟨c₀, hK₀, ht₀⟩, hl₀, hr₀⟩ := hG₀
  obtain ⟨hS₁, ⟨c₁, hK₁, ht₁⟩, hl₁, hr₁⟩ := hG₁
  let p : riseColour S c (g03_eq h h') ⊗ fallColour S c h'.1 ⟶
      fallColour S c h'.2 ⊗ riseColour S c h :=
    ObjectProperty.homMk (negativeRight S c T h)
  let q : fallColour S c h'.2 ⊗ riseColour S c h ⟶
      riseColour S c (g03_eq h h') ⊗ fallColour S c h'.1 :=
    ObjectProperty.homMk (positiveLeft S c T h)
  have e : p ≫ q =
      (p ≫
          Autonomous.crossMap false (fallColour S c h'.2) (riseColour S c h)) ≫
        Autonomous.crossMap true (riseColour S c h) (fallColour S c h'.2) ≫
          q :=
    (comp_crossMap_crossMap p q).symm
  refine hX.there_and_back (x := (i, riseColour S c (g03_eq h h')))
    (y := (j, fallColour S c h'.1))
    (x' := (0, riseColour S c h))
    (y' := (0, fallColour S c h'.2))
    (x'' := (i, riseColour S c (g03_eq h h')))
    (y'' := (j, fallColour S c h'.1)) e ?_ hband ?_
  · exact (hS₀.hasSpanValue_cornerBack hs hK₀ (negativeHom S c T h h') ht₀.symm).hasSignedValue
      hX.bottom₀ hX.top₀ (left_nil hl₀) hr₀ rfl rfl rfl rfl
      (transport_eq (congrArg (· ≫ _)
        (ObjectProperty.hom_ext _ (negativeRight_eq_turn S c T h h'))))
  · exact (hS₁.hasSpanValue_corner hs hK₁ (positiveHom S c T h h') ht₁.symm).hasSignedValue
      hX.bottom₁ hX.top₁ (left_nil hl₁) hr₁ rfl rfl rfl rfl
      (transport_eq (congrArg (_ ≫ ·)
        (ObjectProperty.hom_ext _ (positiveLeft_eq_turn S c T h h'))))

variable {Q R : D.Row}

/-- **The inverse flip at a corner up to its crossing**, the coupon below an excursion through the
corner. -/
theorem hasSignedValue_negativeRight (hs : s = .cornerLeft n ∨ s = .cornerRight n)
    (hG₀ : IsRestWindow c T h h' false (Cell.restPlan s true) W L pre post G₀)
    (hQ : Q.height = G₀.rowHeight false 0) (hR : R.height = G₀.rowHeight true 1) :
    HasSignedValue hθ D W L (labelObj S) Q R (pairAct (labelObj S)
      (a := (i, riseColour S c (g03_eq h h'))) (b := (j, fallColour S c h'.1))
      (a' := (i', fallColour S c h'.2)) (b' := (j', riseColour S c h))
      (ObjectProperty.homMk (negativeRight S c T h))
      (pre.map some ++ none :: post.map some)) := by
  obtain ⟨hS₀, ⟨c₀, hK₀, ht₀⟩, hl₀, hr₀⟩ := hG₀
  exact (hS₀.hasSpanValue_turnRight hK₀ (Cell.isTurn_corner hs).2 (negativeHom S c T h h')
      ht₀.symm).hasSignedValue hQ hR (left_nil hl₀) hr₀ rfl rfl rfl rfl
    (transport_eq (ObjectProperty.hom_ext _ (negativeRight_eq_turn S c T h h')))

/-- **The flip at a corner from its crossing on**, the coupon above an excursion through the
corner. -/
theorem hasSignedValue_positiveLeft (hs : s = .cornerLeft n ∨ s = .cornerRight n)
    (hG₁ : IsRestWindow c T h h' true (Cell.restPlan s false) W L pre post G₁)
    (hQ : Q.height = G₁.rowHeight false 1) (hR : R.height = G₁.rowHeight true 0) :
    HasSignedValue hθ D W L (labelObj S) Q R (pairAct (labelObj S)
      (a := (i', fallColour S c h'.2)) (b := (j', riseColour S c h))
      (a' := (i, riseColour S c (g03_eq h h'))) (b' := (j, fallColour S c h'.1))
      (ObjectProperty.homMk (positiveLeft S c T h))
      (pre.map some ++ none :: post.map some)) := by
  obtain ⟨hS₁, ⟨c₁, hK₁, ht₁⟩, hl₁, hr₁⟩ := hG₁
  exact (hS₁.hasSpanValue_turnLeft hK₁ (Cell.isTurn_corner hs).1 (positiveHom S c T h h')
      ht₁.symm).hasSignedValue hQ hR (left_nil hl₁) hr₁ rfl rfl rfl rfl
    (transport_eq (ObjectProperty.hom_ext _ (positiveLeft_eq_turn S c T h h')))

end DefectTQFT.BookPage

end
