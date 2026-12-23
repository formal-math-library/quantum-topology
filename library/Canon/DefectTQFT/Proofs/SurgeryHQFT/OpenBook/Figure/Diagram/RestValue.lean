/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Algebra.RestPicture
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.SignedSlabs

/-!
# The value of the excursions at rest

Between the stage at rest and the top the front picture shows the excursions one under another,
the first on top.  An excursion that is one flip and back is two coupons with bands between them
that undo each other; one through a corner has such a pair between a coupon at the corner, a band
and their inverses.  So the slabs of the windows and bands give the pictures of the excursions,
and these the picture of the static part of the book, the top of the chain of the stages.

## Main results

* `DefectTQFT.BookPage.hasSignedValue_throughCorner`: an excursion through a corner.
* `DefectTQFT.BookPage.hasSignedValue_middlePicture`, `hasSignedValue_leftCornerPicture`,
  `hasSignedValue_rightCornerPicture`: the excursions that end next to each other.
* `DefectTQFT.BookPage.hasSignedValue_staticPicture_nil`, `hasSignedValue_staticPicture_single`,
  `hasSignedValue_staticPicture_cons`: all excursions at rest, for no, one and more slots.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT.BookCells DefectTQFT.NeutralBraiding DefectTQFT.BookPicture DefectTQFT.BookRest

noncomputable section

universe w w' v u

namespace DefectTQFT.BookPage

section Slabs

variable {D₀ : Type u} [Category.{v} D₀] [MonoidalCategory D₀] [RightRigidCategory D₀]
  [Preadditive D₀] [MonoidalPreadditive D₀] [BraidedCategory D₀] {θ : 𝟭 D₀ ≅ 𝟭 D₀}
  {hθ : TensorCat.IsRibbon θ} {A B : Boundary D₀} {D : Diagram A B} {W : Finset (ℝ × ℝ)}
  {L : Set ℝ} {M : Type w} {o : M → D₀}

/-- **An excursion through a corner**: the coupon at the corner, the band to the inner flip, that
flip and back with bands between that undo each other, the band back and the coupon that undoes
the first. -/
theorem hasSignedValue_throughCorner {a b a' b' x y x' y' : M} {lc li : List (Option M)}
    {fA : o a ⊗ o b ⟶ o a' ⊗ o b'} {g₁ : o x ⊗ o y ⟶ o x' ⊗ o y'}
    {g₂ : o x' ⊗ o y' ⟶ o x ⊗ o y} {fB : o a' ⊗ o b' ⟶ o a ⊗ o b} {w w' : List (ℕ × Bool)}
    {hw : braidList w (flatMap' (pairE a' b') lc) = flatMap' (pairE x y) li}
    {hw' : braidList w' (flatMap' (pairE x y) li) = flatMap' (pairE a' b') lc}
    {P : ℕ → D.Row} (h₀ : HasSignedValue hθ D W L o (P 0) (P 1) (pairAct o fA lc))
    (h₁ : HasSignedValue hθ D W L o (P 1) (P 2) (braidTo o w hw))
    (h₂ : HasSignedValue hθ D W L o (P 2) (P 3) (pairAct o g₁ li))
    (h₃ : HasSignedValue hθ D W L o (P 3) (P 4)
      (braidTo o [] (rfl : braidList [] (flatMap' (pairE x' y') li) = _)))
    (h₄ : HasSignedValue hθ D W L o (P 4) (P 5) (pairAct o g₂ li))
    (h₅ : HasSignedValue hθ D W L o (P 5) (P 6) (braidTo o w' hw'))
    (h₆ : HasSignedValue hθ D W L o (P 6) (P 7) (pairAct o fB lc)) (hL : L ⊆ Set.Ioo 0 1)
    (hbot : (P 0).height ∈ insert 0 L) (htop : (P 7).height ∈ insert 1 L)
    (hmid : ∀ j, 0 < j → j < 7 → (P j).height ∈ L)
    (hlt : ∀ j < 7, (P j).height < (P (j + 1)).height) :
    HasSignedValue hθ D W L o (P 0) (P 7) (pairAct o fA lc ≫ braidTo o w hw ≫
      pairAct o (g₁ ≫ g₂) li ≫ braidTo o w' hw' ≫ pairAct o fB lc) := by
  have inner := HasSignedValue.there_and_back h₂ h₃ h₄ hL (Or.inr (hmid 2 (by omega) (by omega)))
    (hmid 3 (by omega) (by omega)) (hmid 4 (by omega) (by omega))
    (Or.inr (hmid 5 (by omega) (by omega))) (hlt 2 (by omega)) (hlt 3 (by omega))
    (hlt 4 (by omega))
  let Q : ℕ → D.Row := fun j => P ([0, 1, 2, 5, 6, 7].getD j 0)
  have l25 : (P 2).height < (P 5).height :=
    (hlt 2 (by omega)).trans ((hlt 3 (by omega)).trans (hlt 4 (by omega)))
  refine HasSignedValue.trans_five (P := Q) h₀ h₁ inner h₅ h₆ hL hbot htop (fun j hj hj' => ?_)
    fun j hj => ?_
  · interval_cases j <;> exact hmid _ (by simp) (by simp)
  · interval_cases j
    exacts [hlt 0 (by omega), hlt 1 (by omega), l25, hlt 5 (by omega), hlt 6 (by omega)]

omit [BraidedCategory D₀] [RightRigidCategory D₀] [Preadditive D₀]
  [MonoidalPreadditive D₀] in
/-- A coupon on two neighbouring factors as a coupon in front of the later ones. -/
theorem pairAct_couponFront {x y : M} (g : o x ⊗ o y ⟶ o x ⊗ o y) (pre post : List M)
    {l : List M} (e : l = pre ++ x :: y :: post)
    (e' : flatMap' (pairE x y) (pre.map some ++ none :: post.map some) = l) :
    (castIso o e').inv ≫ pairAct o g (pre.map some ++ none :: post.map some) ≫
        (castIso o e').hom =
      (castIso o e).hom ≫ listWhiskerLeft o pre (a := x :: y :: post) (b := x :: y :: post)
        (couponFront (A := o x) (B := o y) (A' := o x) (B' := o y) g _) ≫ (castIso o e).inv := by
  rw [pairAct_map o g pre post (e'.trans e) (e'.trans e).symm]
  simp [castIso, couponFront]

/-- **An excursion next to each other**: the value of its coupon, read among the other factors. -/
theorem hasSignedValue_couponFront {P Q : D.Row} {x y : M} {g : o x ⊗ o y ⟶ o x ⊗ o y}
    {pre post l : List M} (e : l = pre ++ x :: y :: post)
    (hv : HasSignedValue hθ D W L o P Q (pairAct o g (pre.map some ++ none :: post.map some))) :
    HasSignedValue hθ D W L o P Q ((castIso o e).hom ≫ listWhiskerLeft o pre
      (a := x :: y :: post) (b := x :: y :: post)
      (couponFront (A := o x) (B := o y) (A' := o x) (B' := o y) g _) ≫ (castIso o e).inv) := by
  have e' : flatMap' (pairE x y) (pre.map some ++ none :: post.map some) = l := by
    subst e
    simp [flatMap', pairE, List.flatMap_map]
  have h := hv.cast e'.symm e'
  rw [← pairAct_couponFront g pre post e e']
  simpa [castIso] using h

end Slabs

variable {k : Type w} [Field k] {G : Type w'} [Group G] {ι : Type}
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C} (c : ∀ g, (S.grading.component g).FullSubcategory)
  {d : ι → G} (obj : ι → C) (hobj : ∀ a, S.grading.component 1 (obj a)) {r : Rim G}

/-- The top edge of the last slot of the rest of a row. -/
abbrev lastTop (ut : G) (l : List (Block G ι)) : G :=
  (l.map Block.behindTop).getLastD ut

/-- The degrees multiply along the two triangles at the right corner. -/
theorem IsRowFrom.last_eq {last : G} : ∀ {u ut : G} {l : List (Block G ι)},
    IsRowFrom d r last u ut l → r.gt = last * lastTop ut l ∧ r.gt = r.gf * r.ft
  | _, _, [], h => ⟨h.2.1, h.2.2⟩
  | _, ut, s :: l, h => by
    have e : lastTop ut (s :: l) = lastTop s.behindTop l := by
      simp only [lastTop, List.map_cons, List.getLastD_cons]
    exact e ▸ IsRowFrom.last_eq h.2.2.2

/-- The coupon of the excursion at the right corner is on the last two objects of the picture. -/
theorem rightCornerPictureRest_eq : ∀ (pre : List (PageLabel S)) (u ut last : G)
    (l : List (Block G ι)) (h : IsRowFrom d r last u ut l) (Pre : List (PageLabel S))
    (e : blockList S (pre ++ restLabels S c obj hobj u ut l h) = Pre ++
      [(2, riseColour S c h.last_eq.1), (2, fallColour S c h.last_eq.2)]),
    rightCornerPictureRest S c obj hobj pre u ut last l h =
      (castIso (labelObj S) e).hom ≫ listWhiskerLeft (labelObj S) Pre (couponFront
        (A := riseColour S c h.last_eq.1) (B := fallColour S c h.last_eq.2)
        (A' := riseColour S c h.last_eq.1) (B' := fallColour S c h.last_eq.2)
        (ObjectProperty.homMk (cornerPair S c (rightTetra r last (lastTop ut l))
          (mul_inv_cancel_left _ _).symm)) _) ≫ (castIso (labelObj S) e).inv
  | pre, _, ut, last, [], h, Pre, e => by
    obtain rfl := List.append_cancel_right ((blockList_top S pre (fallColour S c h.gap_eq)
      (riseColour S c h.top_eq) (fallColour S c h.2.2)).symm.trans e)
    rfl
  | pre, _, ut, last, s :: l, h, Pre, e => by
    have e₁ : lastTop ut (s :: l) = lastTop s.behindTop l := by
      simp only [lastTop, List.map_cons, List.getLastD_cons]
    have e₂ := congrArg (blockList S) (List.append_assoc pre (frontLabels S c obj hobj h)
      (restLabels S c obj hobj s.leg s.behindTop l h.2.2.2))
    have key : ∀ (T : G) (_ : lastTop ut (s :: l) = T) (p : r.gt = last * T)
        (e : blockList S (pre ++ restLabels S c obj hobj _ ut (s :: l) h) = Pre ++
          [(2, riseColour S c p), (2, fallColour S c h.last_eq.2)])
        (e' : blockList S ((pre ++ frontLabels S c obj hobj h) ++
            restLabels S c obj hobj s.leg s.behindTop l h.2.2.2) = Pre ++
          [(2, riseColour S c p), (2, fallColour S c h.last_eq.2)]),
        T = lastTop s.behindTop l →
        rightCornerPictureRest S c obj hobj pre _ ut last (s :: l) h =
          (castIso (labelObj S) e).hom ≫ listWhiskerLeft (labelObj S) Pre (couponFront
            (A := riseColour S c p) (B := fallColour S c h.last_eq.2)
            (A' := riseColour S c p) (B' := fallColour S c h.last_eq.2)
            (ObjectProperty.homMk (cornerPair S c (rightTetra r last T)
              (mul_inv_cancel_left _ _).symm)) _) ≫ (castIso (labelObj S) e).inv := by
      rintro T - p e e' rfl
      rw [rightCornerPictureRest, rightCornerPictureRest_eq (pre ++ frontLabels S c obj hobj h)
        s.leg s.behindTop _ l h.2.2.2 Pre e']
      have cast_cast : ∀ {L₁ L₂ L₃ : List (PageLabel S)} (p₁ : listObj (labelObj S) L₁ =
          listObj (labelObj S) L₂) (p₂ : L₂ = L₃) (p₃ : L₁ = L₃)
          (X : listObj (labelObj S) L₃ ⟶ listObj (labelObj S) L₃),
          eqToHom p₁ ≫ ((castIso (labelObj S) p₂).hom ≫ X ≫ (castIso (labelObj S) p₂).inv) ≫
              eqToHom p₁.symm =
            (castIso (labelObj S) p₃).hom ≫ X ≫ (castIso (labelObj S) p₃).inv := by
        rintro L₁ L₂ _ p₁ rfl rfl X
        simp
      exact cast_cast _ e' e _
    exact key _ rfl h.last_eq.1 e (e₂.trans e) e₁

variable [RightRigidCategory (S.grading.component 1).FullSubcategory]
  {θ : 𝟭 (S.grading.component 1).FullSubcategory ≅ 𝟭 (S.grading.component 1).FullSubcategory}
  {hθ : letI := GModular.neutralBraided S; TensorCat.IsRibbon θ}
  {A B : Boundary (S.grading.component 1).FullSubcategory} {D : Diagram A B}
  {W : Finset (ℝ × ℝ)} {L : Set ℝ} {P Q : D.Row}

/-- **The excursion at the left corner**: its coupon on the first two objects. -/
theorem hasSignedValue_leftCornerPicture (R : Row G ι) (h : IsRow d r R)
    (post : List (PageLabel S))
    (e : blockList S (pageLabels S c d obj hobj r R h) =
      (0, riseColour S c h.1) :: (0, fallColour S c h.2.gap_eq) :: post) :
    letI := GModular.neutralBraided S
    HasSignedValue hθ D W L (labelObj S) P Q (pairAct (labelObj S)
        (a := (0, riseColour S c h.1)) (b := (0, fallColour S c h.2.gap_eq))
        (a' := (0, riseColour S c h.1)) (b' := (0, fallColour S c h.2.gap_eq))
        (ObjectProperty.homMk
          (cornerPair S c (leftTetra r (nextLeg r R.blocks) (nextGap R.last R.blocks))
            (mul_inv_cancel_left _ _).symm))
        (none :: post.map some)) →
      HasSignedValue hθ D W L (labelObj S) P Q (leftCornerPicture S c d obj hobj r R h) := by
  intro hv
  let _ := GModular.neutralBraided S
  obtain rfl : _ = post := List.tail_eq_of_cons_eq (List.tail_eq_of_cons_eq e)
  have := hasSignedValue_couponFront (pre := []) (l := _ :: _ :: _) rfl hv
  exact Eq.mp (congrArg (HasSignedValue hθ D W L (labelObj S) P Q)
    ((Category.id_comp _).trans (Category.comp_id _))) this

/-- **The excursion at the right corner**: its coupon on the last two objects. -/
theorem hasSignedValue_rightCornerPicture (R : Row G ι) (h : IsRow d r R)
    (Pre : List (PageLabel S))
    (e : blockList S (pageLabels S c d obj hobj r R h) = Pre ++
      [(2, riseColour S c h.2.last_eq.1), (2, fallColour S c h.2.last_eq.2)]) :
    letI := GModular.neutralBraided S
    HasSignedValue hθ D W L (labelObj S) P Q (pairAct (labelObj S)
        (a := (2, riseColour S c h.2.last_eq.1)) (b := (2, fallColour S c h.2.last_eq.2))
        (a' := (2, riseColour S c h.2.last_eq.1)) (b' := (2, fallColour S c h.2.last_eq.2))
        (ObjectProperty.homMk (cornerPair S c (rightTetra r R.last (lastTop r.wt R.blocks))
          (mul_inv_cancel_left _ _).symm))
        (Pre.map some ++ [none])) →
      HasSignedValue hθ D W L (labelObj S) P Q (rightCornerPicture S c d obj hobj r R h) := by
  intro hv
  let _ := GModular.neutralBraided S
  rw [rightCornerPicture, rightCornerPictureRest_eq c obj hobj _ _ _ _ _ h.2 Pre e]
  exact hasSignedValue_couponFront (post := []) e hv

/-- **The excursion in the middle without slots**: its coupon on the middle two objects. -/
theorem hasSignedValue_middlePicture {last : G} (h : IsRow d r (⟨[], last⟩ : Row G ι)) :
    letI := GModular.neutralBraided S
    HasSignedValue hθ D W L (labelObj S) P Q (pairAct (labelObj S)
        (a := (0, fallColour S c h.2.1)) (b := (2, riseColour S c h.2.2.1))
        (a' := (0, fallColour S c h.2.1)) (b' := (2, riseColour S c h.2.2.1))
        (ObjectProperty.homMk (negativeLeft S c (middleTetra r last) h.2.1 ≫
          positiveRight S c (middleTetra r last) h.2.1))
        [some (0, riseColour S c h.1), none, some (2, fallColour S c h.2.2.2)]) →
      HasSignedValue hθ D W L (labelObj S) P Q (middlePicture S c obj hobj h) := by
  intro hv
  let _ := GModular.neutralBraided S
  have := hasSignedValue_couponFront (pre := [(0, riseColour S c h.1)])
    (post := [(2, fallColour S c h.2.2.2)]) (l := _ :: _ :: _ :: _ :: _) rfl hv
  exact Eq.mp (congrArg (HasSignedValue hθ D W L (labelObj S) P Q)
    ((Category.id_comp _).trans (Category.comp_id _))) this

variable {T : D.Row}

/-- **The excursions at rest without slots**, the middle one below the right corner's, that of the
left corner on top. -/
theorem hasSignedValue_staticPicture_nil {last : G} (h : IsRow d r (⟨[], last⟩ : Row G ι))
    {Q' : D.Row} :
    letI := GModular.neutralBraided S
    HasSignedValue hθ D W L (labelObj S) P Q (middlePicture S c obj hobj h) →
      HasSignedValue hθ D W L (labelObj S) Q Q' (rightCornerPicture S c d obj hobj r _ h) →
      HasSignedValue hθ D W L (labelObj S) Q' T (leftCornerPicture S c d obj hobj r _ h) →
      L ⊆ Set.Ioo 0 1 → P.height ∈ insert 0 L → Q.height ∈ L → Q'.height ∈ L →
      T.height ∈ insert 1 L → P.height < Q.height → Q.height < Q'.height → Q'.height < T.height →
      HasSignedValue hθ D W L (labelObj S) P T (staticPicture S c d obj hobj r _ h) := by
  intro hm hr hl hL hP hQ hQ' hT h₁ h₂ h₃
  let _ := GModular.neutralBraided S
  exact hm.trans (hr.trans hl hQ' (Or.inr hQ) hT hL h₂ h₃) hQ hP hT hL h₁ (h₂.trans h₃)

/-- **The excursions at rest with one slot**, in the order of their heights. -/
theorem hasSignedValue_staticPicture_single {s : Block G ι} {last : G}
    (h : IsRow d r ⟨[s], last⟩) {P : ℕ → D.Row} :
    letI := GModular.neutralBraided S
    HasSignedValue hθ D W L (labelObj S) (P 0) (P 1) (highRightRest S c obj hobj h) →
      HasSignedValue hθ D W L (labelObj S) (P 1) (P 2) (sideRightRest S c obj hobj h) →
      HasSignedValue hθ D W L (labelObj S) (P 2) (P 3) (lowLeftRest S c obj hobj h) →
      HasSignedValue hθ D W L (labelObj S) (P 3) (P 4) (sideLeftRest S c obj hobj h) →
      HasSignedValue hθ D W L (labelObj S) (P 4) (P 5) (highLeftRest S c obj hobj h) →
      HasSignedValue hθ D W L (labelObj S) (P 5) (P 6) (lowRightRest S c obj hobj h) →
      HasSignedValue hθ D W L (labelObj S) (P 6) (P 7)
        (rightCornerPicture S c d obj hobj r _ h) →
      HasSignedValue hθ D W L (labelObj S) (P 7) (P 8)
        (leftCornerPicture S c d obj hobj r _ h) →
      L ⊆ Set.Ioo 0 1 → (P 0).height ∈ insert 0 L → (P 8).height ∈ insert 1 L →
      (∀ j, 0 < j → j < 8 → (P j).height ∈ L) →
      (∀ j < 8, (P j).height < (P (j + 1)).height) →
      HasSignedValue hθ D W L (labelObj S) (P 0) (P 8) (staticPicture S c d obj hobj r _ h) := by
  intro h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ hL hbot htop hmid hlt
  let _ := GModular.neutralBraided S
  have below : ∀ i j, i < j → j ≤ 8 → (P i).height < (P j).height := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun hj => hlt i (by omega)
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (hlt j (by omega))
  have step : ∀ {i : ℕ} {l m n : List (PageLabel S)}
      {f : listObj (labelObj S) l ⟶ listObj (labelObj S) m}
      {g : listObj (labelObj S) m ⟶ listObj (labelObj S) n}, i < 7 →
      HasSignedValue hθ D W L (labelObj S) (P i) (P (i + 1)) f →
      HasSignedValue hθ D W L (labelObj S) (P (i + 1)) (P 8) g →
        HasSignedValue hθ D W L (labelObj S) (P i) (P 8) (f ≫ g) := by
    intro i l m n f g hi hf hg
    refine hf.trans hg (hmid _ i.succ_pos (by omega)) ?_ htop hL (hlt i (by omega))
      (below _ _ (by omega) le_rfl)
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    exacts [hbot, Or.inr (hmid i hi' (by omega))]
  exact step (by omega) h₀ <| step (by omega) h₁ <| step (by omega) h₂ <| step (by omega) h₃ <|
    step (by omega) h₄ <| step (by omega) h₅ <| step (by omega) h₆ h₇

/-- **The excursions at rest with more slots**: the corners, the left one on top. -/
theorem hasSignedValue_staticPicture_cons {s s' : Block G ι} {l : List (Block G ι)} {last : G}
    (h : IsRow d r ⟨s :: s' :: l, last⟩) :
    letI := GModular.neutralBraided S
    HasSignedValue hθ D W L (labelObj S) P Q (rightCornerPicture S c d obj hobj r _ h) →
      HasSignedValue hθ D W L (labelObj S) Q T (leftCornerPicture S c d obj hobj r _ h) →
      L ⊆ Set.Ioo 0 1 → P.height ∈ insert 0 L → Q.height ∈ L → T.height ∈ insert 1 L →
      P.height < Q.height → Q.height < T.height →
      HasSignedValue hθ D W L (labelObj S) P T (staticPicture S c d obj hobj r _ h) := by
  intro hr hl hL hP hQ hT h₁ h₂
  let _ := GModular.neutralBraided S
  exact hr.trans hl hQ hP hT hL h₁ h₂

end DefectTQFT.BookPage

end
