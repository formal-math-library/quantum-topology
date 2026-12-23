/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookWindows.RestChain
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookWindows.RestOperators

/-!
# The windows at rest of one colour from their germs

When the germs of the windows at rest show coupons on one colour of triangles, turned as the
plans ask, and beside them the letters of their stages, the chain of these windows has the
operator at rest as its value.

## Main definitions

* `FieldTheoryResults.Orbifold.prepFactor`: the letters of a stage at rest.
* `FieldTheoryResults.Orbifold.IsRestShown`: the germs show such coupons among such letters.

## Main results

* `FieldTheoryResults.Orbifold.IsRestColumn.hasSignedValue_restOp`: the value of the windows at rest.
-/

open CategoryTheory MonoidalCategory Autonomous RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (RestKind restFlip restPlan sideStrands IsWindowCut
  IsCouponOf)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (PageStrand Flip rowTable after staticFlips)
open DefectTQFT.BookPage (pictureStrands)
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} (X : C) {n : ℕ}

/-- **The letters of a stage at rest** after the preparation `prep`. -/
def prepFactor (sl : Fin n → C) (prep : List (Flip (Model.Vertex n) (4 * (n + 1)))) :
    PageStrand n → C × Bool :=
  Sum.elim (fun x => (X, !(after (rowTable n) prep x).2)) fun i => (sl i, false)

/-- Without preparation they are the letters of the row. -/
theorem prepFactor_nil (sl : Fin n → C) : prepFactor X sl [] = pageFactor X sl := rfl

/-- The letters of the objects of a page with one slot. -/
theorem pageFactor_oneSlot (sl : Fin 1 → C) (right : Bool) {i : Fin 11} (hi : i.val < 9) :
    pageFactor X sl (BookPage.oneSlotStrand right i) = restLabel X sl i := by
  fin_cases i <;> first
    | exact (pageFactor_number sl _).trans rfl
    | exact absurd hi (by decide)
    | rfl

/-- **Behind a corner** the two triangles of its flip are the outputs of the corner. -/
theorem prepFactor_oneSlot (sl : Fin 1 → C) (right : Bool) {i : Fin 11}
    (h₀ : i ≠ bif right then 7 else 0) (h₁ : i ≠ bif right then 8 else 1) :
    prepFactor X sl [(bif right then RestKind.cornerRight 1 else RestKind.cornerLeft 1).flip]
      (BookPage.oneSlotStrand right i) = restLabel X sl i := by
  set c := (bif right then RestKind.cornerRight 1 else RestKind.cornerLeft 1).flip with hc
  have hne : c.pair false ≠ c.pair true := by
    cases right <;> exact Stages.quadFlip_pair_ne (by decide) _ _ _
  by_cases hi : i.val < 9
  · rw [← pageFactor_oneSlot X sl right hi]
    have h := BookPage.oneSlotStrand_ne right hi h₀ h₁
    generalize BookPage.oneSlotStrand right i = y at h
    rcases y with x | x
    · exact Prod.ext rfl (congrArg not (congrArg Prod.snd
        (Flip.apply_of_ne c (rowTable 1) (i := x) fun b e => h b (congrArg Sum.inl e.symm))))
    · rfl
  · obtain ⟨b, hb⟩ : ∃ b, i = bif b then 10 else 9 := by
      obtain rfl | rfl : i = 9 ∨ i = 10 := by omega
      exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
    subst hb
    have e : BookPage.oneSlotStrand right (bif b then 10 else 9) = Sum.inl (c.pair b) := by
      cases b <;> rfl
    rw [e]
    refine (Prod.ext rfl (congrArg not (congrArg Prod.snd
      (Flip.apply_pair hne (rowTable 1) b))) :
      prepFactor X sl [c] (Sum.inl (c.pair b)) = (X, !(c.upper b).2)).trans ?_
    cases b <;> cases right <;> rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- **The germs of the windows at rest show their flips** with one colour `X` of triangles, the
coupons `f` and the objects `sl` at the slots: they follow their plans, their legs meet in the
coupon, and beside them stand the letters of their stages. -/
structure IsRestShown (sl : Fin n → C) (f : ℕ → (X ⊗ X ⟶ X ⊗ X)) (W : Finset (ℝ × ℝ))
    (L : Set ℝ) (germ : ℕ → StagedGerm D) : Prop where
  cut : ∀ m (s : RestKind n) back, (staticFlips n)[m]? = some (restFlip s back) →
    IsWindowCut (germ m) (restPlan s back) W L
  coupon : ∀ m (s : RestKind n) back, (staticFlips n)[m]? = some (restFlip s back) →
    ∃ c₀, (if (restFlip s back).positive then IsCouponOf (germ m) c₀ (fun _ => X) 2 0 1 3
      else IsCouponOf (germ m) c₀ (fun _ => X) 1 3 2 0) ∧
        Arrow.mk (f m) = Arrow.mk (D.colouring.coupon c₀)
  left : ∀ m (s : RestKind n) back, (staticFlips n)[m]? = some (restFlip s back) →
    (germ m).toGerm.leftWord.map signedObj =
      ((sideStrands s false).map (prepFactor X sl s.prep)).map signedObj
  right : ∀ m (s : RestKind n) back, (staticFlips n)[m]? = some (restFlip s back) →
    (germ m).toGerm.rightWord.map signedObj =
      ((sideStrands s true).map (prepFactor X sl s.prep)).map signedObj

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ} {germ : ℕ → StagedGerm D}
  {X} {sl : Fin n → C} {f : ℕ → (X ⊗ X ⟶ X ⊗ X)}
  {P : ℕ → Fin 3 → D.Row} {R : ℕ → D.Row} {m : ℕ} {s : RestKind n} {back : Bool}
  {lo up z z' : ℝ} {ι : Type*} {G₀ : Germ D lo up ι} {es es' : List ι}
  {x y x' y' : C × Bool} {pre post : List (C × Bool)}

/-- A germ with a coupon on two letters among given ones. -/
theorem hasSignedValue_germ {g : signedObj x ⊗ signedObj y ⟶ signedObj x' ⊗ signedObj y'}
    (h : G₀.HasSpanValue hθ W L z z' [] es es' [] (Mc := [x, y]) (Mc' := [x', y']) g)
    {Q Q' : D.Row} (hQ : Q.height = z) (hQ' : Q'.height = z')
    (hl : G₀.leftWord.map signedObj = pre.map signedObj)
    (hr : G₀.rightWord.map signedObj = post.map signedObj) :
    HasSignedValue hθ D W L signedObj Q Q'
      (pairAct signedObj g (pre.map some ++ none :: post.map some)) :=
  h.hasSignedValue hQ hQ' ((congrArg (List.map signedObj) (List.append_nil _)).trans hl) hr rfl
    rfl rfl rfl (by simp)

omit [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- A crossing and the crossing back between two turns cancel. -/
theorem turns_cancel {Y Z U V : C} (p : Y ⟶ U ⊗ V) (q : U ⊗ V ⟶ Z) :
    (p ≫ crossMap false U V) ≫ crossMap true V U ≫ q = p ≫ q := by
  simp [crossMap]

namespace IsRestShown

variable (hG : IsRestShown X sl f W L germ)
include hG

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The coupon of a positive flip. -/
theorem coupon_pos (hm : (staticFlips n)[m]? = some (restFlip s back))
    (hp : (restFlip s back).positive = true) :
    ∃ c₀, IsCouponOf (germ m) c₀ (fun _ => X) 2 0 1 3 ∧
      Arrow.mk (f m) = Arrow.mk (D.colouring.coupon c₀) := by
  obtain ⟨c₀, hK, e⟩ := hG.coupon m s back hm
  rw [if_pos hp] at hK
  exact ⟨c₀, hK, e⟩

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The coupon of a negative flip. -/
theorem coupon_neg (hm : (staticFlips n)[m]? = some (restFlip s back))
    (hp : (restFlip s back).positive = false) :
    ∃ c₀, IsCouponOf (germ m) c₀ (fun _ => X) 1 3 2 0 ∧
      Arrow.mk (f m) = Arrow.mk (D.colouring.coupon c₀) := by
  obtain ⟨c₀, hK, e⟩ := hG.coupon m s back hm
  rw [hp, if_neg Bool.false_ne_true] at hK
  exact ⟨c₀, hK, e⟩

variable (hC : IsRestColumn hθ W L n germ P R)
  (hm : (staticFlips n)[m]? = some (restFlip s back))
  (hl : (sideStrands s false).map (prepFactor X sl s.prep) = pre)
  (hr : (sideStrands s true).map (prepFactor X sl s.prep) = post)
include hC hm hl hr

/-- **A positive flip that turns to the right.** -/
theorem turnRight (hp : (restFlip s back).positive = true)
    (h : (restPlan s back).IsTurnRight 2 0 1 3 0 0) :
    HasSignedValue hθ D W L signedObj (P m 0) (P m 1)
      (pairAct signedObj (a := (X, false)) (b := (X, true)) (a' := (X, true)) (b' := (X, false))
        (rightTurn θ X (f m)) (pre.map some ++ none :: post.map some)) := by
  obtain ⟨k, -⟩ := List.getElem?_eq_some_iff.1 hm
  obtain ⟨c₀, hK, e⟩ := hG.coupon_pos hm hp
  exact hasSignedValue_germ ((hG.cut m s back hm).hasSpanValue_turnRight hK h (f m) e)
    (hC.germ_bottom m k) (hC.germ_top m k) ((hG.left m s back hm).trans (by rw [hl]))
    ((hG.right m s back hm).trans (by rw [hr]))

/-- **A negative flip that turns to the left.** -/
theorem turnLeft (hp : (restFlip s back).positive = false)
    (h : (restPlan s back).IsTurnLeft 1 3 2 0 0 0) :
    HasSignedValue hθ D W L signedObj (P m 0) (P m 1)
      (pairAct signedObj (a := (X, true)) (b := (X, false)) (a' := (X, false)) (b' := (X, true))
        (leftTurn θ X (f m)) (pre.map some ++ none :: post.map some)) := by
  obtain ⟨k, -⟩ := List.getElem?_eq_some_iff.1 hm
  obtain ⟨c₀, hK, e⟩ := hG.coupon_neg hm hp
  exact hasSignedValue_germ ((hG.cut m s back hm).hasSpanValue_turnLeft hK h (f m) e)
    (hC.germ_bottom m k) (hC.germ_top m k) ((hG.left m s back hm).trans (by rw [hl]))
    ((hG.right m s back hm).trans (by rw [hr]))

/-- **A corner run backwards up to its crossing.** -/
theorem cornerBelow (hs : s = .cornerLeft n ∨ s = .cornerRight n) (hb : back = true)
    {Q : D.Row} (hQ : Q.height = (germ m).rowHeight true 1) :
    HasSignedValue hθ D W L signedObj (P m 0) Q
      (pairAct signedObj (a := (X, false)) (b := (X, true)) (a' := (X, true)) (b' := (X, false))
        (rightTurn θ X (f m)) (pre.map some ++ none :: post.map some)) := by
  subst hb
  obtain ⟨k, -⟩ := List.getElem?_eq_some_iff.1 hm
  obtain ⟨c₀, hK, e⟩ := hG.coupon_neg hm (by rcases hs with rfl | rfl <;> rfl)
  exact hasSignedValue_germ
    ((hG.cut m s true hm).hasSpanValue_turnRight hK (Cell.isTurn_corner hs).2 (f m) e)
    (hC.germ_bottom m k) hQ ((hG.left m s true hm).trans (by rw [hl]))
    ((hG.right m s true hm).trans (by rw [hr]))

/-- **A corner from its crossing on.** -/
theorem cornerAbove (hs : s = .cornerLeft n ∨ s = .cornerRight n) (hb : back = false)
    {Q : D.Row} (hQ : Q.height = (germ m).rowHeight false 1) :
    HasSignedValue hθ D W L signedObj Q (P m 1)
      (pairAct signedObj (a := (X, true)) (b := (X, false)) (a' := (X, false)) (b' := (X, true))
        (leftTurn θ X (f m)) (pre.map some ++ none :: post.map some)) := by
  subst hb
  obtain ⟨k, -⟩ := List.getElem?_eq_some_iff.1 hm
  obtain ⟨c₀, hK, e⟩ := hG.coupon_pos hm (by rcases hs with rfl | rfl <;> rfl)
  exact hasSignedValue_germ
    ((hG.cut m s false hm).hasSpanValue_turnLeft hK (Cell.isTurn_corner hs).1 (f m) e)
    hQ (hC.germ_top m k) ((hG.left m s false hm).trans (by rw [hl]))
    ((hG.right m s false hm).trans (by rw [hr]))

end IsRestShown

/-- The inner excursion above on the right: the two coupons, the crossings between them
cancelling. -/
theorem IsRestShown.inner_highRight {sl : Fin 1 → C} (hG : IsRestShown X sl f W L germ)
    (hC : IsRestColumn hθ W L 1 germ P R) {i : ℕ}
    (hi : (staticFlips 1)[i]? = some (restFlip RestKind.highRight false))
    (hj : (staticFlips 1)[i + 1]? = some (restFlip RestKind.highRight true))
    (hl : (sideStrands RestKind.highRight false).map (prepFactor X sl RestKind.highRight.prep) =
      pre)
    (hr : (sideStrands RestKind.highRight true).map (prepFactor X sl RestKind.highRight.prep) =
      post) :
    HasSignedValue hθ D W L signedObj (P (i + 1) 0) (P i 1)
      (pairAct signedObj (a := (X, true)) (b := (X, true)) (a' := (X, true)) (b' := (X, true))
        (f (i + 1) ≫ f i) (pre.map some ++ none :: post.map some)) := by
  obtain ⟨ki, -⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨kj, -⟩ := List.getElem?_eq_some_iff.1 hj
  obtain ⟨c₁, hK₁, e₁⟩ := hG.coupon_pos hj rfl
  obtain ⟨c₀, hK₀, e₀⟩ := hG.coupon_neg hi rfl
  have h₁ := hasSignedValue_germ ((hG.cut _ _ _ hj).hasSpanValue_highRightBack (hθ := hθ) hK₁
    (f (i + 1)) e₁) (hC.germ_bottom _ kj) (hC.germ_top _ kj)
    ((hG.left _ _ _ hj).trans (by rw [hl])) ((hG.right _ _ _ hj).trans (by rw [hr]))
  have h₀ := hasSignedValue_germ ((hG.cut _ _ _ hi).hasSpanValue_highRight (hθ := hθ) hK₀
    (f i) e₀) (hC.germ_bottom _ ki) (hC.germ_top _ ki)
    ((hG.left _ _ _ hi).trans (by rw [hl])) ((hG.right _ _ _ hi).trans (by rw [hr]))
  have h := hC.pair hi hj h₁ h₀
  erw [turns_cancel] at h
  exact h

/-- The inner excursion below on the left. -/
theorem IsRestShown.inner_lowLeft {sl : Fin 1 → C} (hG : IsRestShown X sl f W L germ)
    (hC : IsRestColumn hθ W L 1 germ P R) {i : ℕ}
    (hi : (staticFlips 1)[i]? = some (restFlip RestKind.lowLeft false))
    (hj : (staticFlips 1)[i + 1]? = some (restFlip RestKind.lowLeft true))
    (hl : (sideStrands RestKind.lowLeft false).map (prepFactor X sl RestKind.lowLeft.prep) = pre)
    (hr : (sideStrands RestKind.lowLeft true).map (prepFactor X sl RestKind.lowLeft.prep) = post) :
    HasSignedValue hθ D W L signedObj (P (i + 1) 0) (P i 1)
      (pairAct signedObj (a := (X, false)) (b := (X, false)) (a' := (X, false)) (b' := (X, false))
        (halfTurn θ X (f (i + 1)) ≫ halfTurn θ X (f i))
        (pre.map some ++ none :: post.map some)) := by
  obtain ⟨ki, -⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨kj, -⟩ := List.getElem?_eq_some_iff.1 hj
  obtain ⟨c₁, hK₁, e₁⟩ := hG.coupon_pos hj rfl
  obtain ⟨c₀, hK₀, e₀⟩ := hG.coupon_neg hi rfl
  have h₁ := hasSignedValue_germ ((hG.cut _ _ _ hj).hasSpanValue_lowLeftBack (hθ := hθ) hK₁
    (f (i + 1)) e₁) (hC.germ_bottom _ kj) (hC.germ_top _ kj)
    ((hG.left _ _ _ hj).trans (by rw [hl])) ((hG.right _ _ _ hj).trans (by rw [hr]))
  have h₀ := hasSignedValue_germ ((hG.cut _ _ _ hi).hasSpanValue_lowLeft (hθ := hθ) hK₀
    (f i) e₀) (hC.germ_bottom _ ki) (hC.germ_top _ ki)
    ((hG.left _ _ _ hi).trans (by rw [hl])) ((hG.right _ _ _ hi).trans (by rw [hr]))
  have h := hC.pair hi hj h₁ h₀
  erw [turns_cancel] at h
  exact h

namespace IsRestColumn

/-- **An excursion at a corner.** -/
theorem corner (hC : IsRestColumn hθ W L n germ P R) (hG : IsRestShown X sl f W L germ) {i : ℕ}
    (hs : s = .cornerLeft n ∨ s = .cornerRight n)
    (hi : (staticFlips n)[i]? = some (restFlip s false))
    (hj : (staticFlips n)[i + 1]? = some (restFlip s true))
    (hl : (sideStrands s false).map (pageFactor X sl) = pre)
    (hr : (sideStrands s true).map (pageFactor X sl) = post) :
    HasSignedValue hθ D W L signedObj (R (i + 2)) (R i)
      (pairAct signedObj (cornerTurns X θ (f i) (f (i + 1)))
        (pre.map some ++ none :: post.map some)) := by
  obtain ⟨ki, -⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨kj, -⟩ := List.getElem?_eq_some_iff.1 hj
  have hp : s.prep = [] := by rcases hs with rfl | rfl <;> rfl
  rw [← prepFactor_nil, ← hp] at hl hr
  obtain ⟨c₁, hK₁, e₁⟩ := hG.coupon_neg hj (by rcases hs with rfl | rfl <;> rfl)
  obtain ⟨c₀, hK₀, e₀⟩ := hG.coupon_pos hi (by rcases hs with rfl | rfl <;> rfl)
  have h₁ := hasSignedValue_germ ((hG.cut _ _ _ hj).hasSpanValue_cornerBack (hθ := hθ) hs hK₁
    (f (i + 1)) e₁) (hC.germ_bottom _ kj) (hC.germ_top _ kj)
    ((hG.left _ _ _ hj).trans (by rw [hl])) ((hG.right _ _ _ hj).trans (by rw [hr]))
  have h₀ := hasSignedValue_germ ((hG.cut _ _ _ hi).hasSpanValue_corner (hθ := hθ) hs hK₀
    (f i) e₀) (hC.germ_bottom _ ki) (hC.germ_top _ ki)
    ((hG.left _ _ _ hi).trans (by rw [hl])) ((hG.right _ _ _ hi).trans (by rw [hr]))
  have h := hC.excursion hi hj hp h₁ h₀
  rw [cornerTurns, rightTurn, leftTurn]
  erw [turns_cancel] at h
  exact h

/-- **The two excursions at the corners of the row.** -/
theorem corners (hC : IsRestColumn hθ W L n germ P R) (hG : IsRestShown X sl f W L germ)
    (h₀ : (staticFlips n)[0]? = some (restFlip (RestKind.cornerLeft n) false))
    (h₁ : (staticFlips n)[1]? = some (restFlip (RestKind.cornerLeft n) true))
    (h₂ : (staticFlips n)[2]? = some (restFlip (RestKind.cornerRight n) false))
    (h₃ : (staticFlips n)[3]? = some (restFlip (RestKind.cornerRight n) true)) :
    HasSignedValue hθ D W L signedObj (R 4) (R 0)
      (rightCornerOp X θ sl (f 2) (f 3) ≫ leftCornerOp X θ sl (f 0) (f 1)) := by
  obtain ⟨k₂, -⟩ := List.getElem?_eq_some_iff.1 h₂
  obtain ⟨k₃, -⟩ := List.getElem?_eq_some_iff.1 h₃
  have hleft := hC.corner hG (pre := [])
    (post := ((pictureStrands n).drop 2).map (pageFactor X sl)) (.inl rfl) h₀ h₁
    (congrArg (List.map _) Cell.sideStrands_cornerLeft.1)
    (congrArg (List.map _) Cell.sideStrands_cornerLeft.2)
  have hright := hC.corner hG
    (pre := (pictureStrands n).dropLast.dropLast.map (pageFactor X sl)) (post := []) (.inr rfl)
    h₂ h₃
    (congrArg (List.map _) Cell.sideStrands_cornerRight.1)
    (congrArg (List.map _) Cell.sideStrands_cornerRight.2)
  have eL := (rowWord_left (X := X) sl).trans
    (flatMap'_pairE (X, false) (X, true) []
      (((pictureStrands n).drop 2).map (pageFactor X sl))).symm
  have eR := (rowWord_right (X := X) sl).trans
    (flatMap'_pairE (X, false) (X, true)
      ((pictureStrands n).dropLast.dropLast.map (pageFactor X sl)) []).symm
  have hl := hleft.cast eL eL.symm
  have hr := hright.cast eR eR.symm
  exact hr.trans hl (hC.mem_between 2 (by omega) k₂) (hC.mem_bottom k₃ (by omega)) hC.top_mem
    hC.subset (hC.lt_between (by omega) k₃) (hC.lt_between (by omega) k₂.le)

/-- **The windows at rest have their operator as value.** -/
theorem hasSignedValue_restOp : ∀ {n : ℕ} {sl : Fin n → C},
    IsRestColumn hθ W L n germ P R → IsRestShown X sl f W L germ →
    HasSignedValue hθ D W L signedObj (R (staticFlips n).length) (R 0) (restOp X θ sl f)
  | 0, sl, hC, hG => by
    have h₄ : (staticFlips 0)[4]? = some (restFlip RestKind.middle false) := rfl
    have h₅ : (staticFlips 0)[5]? = some (restFlip RestKind.middle true) := rfl
    have e : ∀ b, (sideStrands RestKind.middle b).map (prepFactor X sl RestKind.middle.prep) =
        [(X, b)] := fun b => by
      cases b <;> simp only [Cell.sideStrands_middle.1, Cell.sideStrands_middle.2] <;>
        exact congrArg (fun z => [z]) ((pageFactor_number sl _).trans rfl)
    have hm := (hC.excursion h₄ h₅ rfl
      (hG.turnLeft hC h₅ (e false) (e true) rfl Cell.isTurn_middle.2)
      (hG.turnRight hC h₄ (e false) (e true) rfl Cell.isTurn_middle.1)).cast
      (rowWord_zero (X := X) sl) (rowWord_zero (X := X) sl).symm
    exact hm.trans (hC.corners hG rfl rfl rfl rfl)
      (hC.mem_between 4 (by omega) (Nat.lt_of_sub_eq_succ rfl))
      hC.bottom_mem hC.top_mem hC.subset (hC.lt_between (by decide) le_rfl)
      (hC.lt_between (by omega) (Nat.le_of_lt (Nat.lt_of_sub_eq_succ rfl)))
  | 1, sl, hC, hG => by
    have hN : (staticFlips 1).length = 24 := rfl
    have lab : ∀ (s : RestKind 1) (b r : Bool) (idx : List (Fin 11)),
        sideStrands s b = idx.map (BookPage.oneSlotStrand r) →
        (∀ i ∈ idx, s.prep = [] ∧ i.val < 9 ∨
          s.prep = [(bif r then RestKind.cornerRight 1 else RestKind.cornerLeft 1).flip] ∧
            (i ≠ bif r then 7 else 0) ∧ i ≠ bif r then 8 else 1) →
        (sideStrands s b).map (prepFactor X sl s.prep) = idx.map (restLabel X sl) := by
      intro s b r idx e h
      rw [e, List.map_map]
      refine List.map_congr_left fun i hi => ?_
      rcases h i hi with ⟨hp, hi'⟩ | ⟨hp, hi'⟩ <;> rw [Function.comp_apply, hp]
      · exact pageFactor_oneSlot X sl r hi'
      · exact prepFactor_oneSlot X sl r hi'.1 hi'.2
    have row : ∀ (s : RestKind 1) (b r : Bool) (idx : List (Fin 11)),
        sideStrands s b = idx.map (BookPage.oneSlotStrand r) → s.prep = [] →
        (∀ i ∈ idx, i.val < 9) →
        (sideStrands s b).map (prepFactor X sl s.prep) = idx.map (restLabel X sl) :=
      fun s b r idx e hp h => lab s b r idx e fun i hi => .inl ⟨hp, h i hi⟩
    have prep : ∀ (s : RestKind 1) (b r : Bool) (idx : List (Fin 11)),
        sideStrands s b = idx.map (BookPage.oneSlotStrand r) →
        s.prep = [(bif r then RestKind.cornerRight 1 else RestKind.cornerLeft 1).flip] →
        (∀ i ∈ idx, (i ≠ bif r then 7 else 0) ∧ i ≠ bif r then 8 else 1) →
        (sideStrands s b).map (prepFactor X sl s.prep) = idx.map (restLabel X sl) :=
      fun s b r idx e hp h => lab s b r idx e fun i hi => .inr ⟨hp, h i hi⟩
    have side := Cell.sideStrands_one
    have highLeftLeftSide := row RestKind.highLeft false false [0, 1, 5, 6, 4]
      (side RestKind.highLeft).1 rfl (by decide)
    have highLeftRightSide := row RestKind.highLeft true false [7, 8]
      (side RestKind.highLeft).2 rfl (by decide)
    have lowRightLeftSide := row RestKind.lowRight false false [0, 1]
      (side RestKind.lowRight).1 rfl (by decide)
    have lowRightRightSide := row RestKind.lowRight true false [4, 2, 3, 7, 8]
      (side RestKind.lowRight).2 rfl (by decide)
    have cornerLeftLeftSide := row (RestKind.cornerLeft 1) false false []
      (side (RestKind.cornerLeft 1)).1 rfl (by decide)
    have cornerLeftRightSide := row (RestKind.cornerLeft 1) true false [5, 6, 4, 2, 3, 7, 8]
      (side (RestKind.cornerLeft 1)).2 rfl (by decide)
    have sideLeftLeftSide := prep RestKind.sideLeft false false [10, 5, 6, 4]
      (side RestKind.sideLeft).1 rfl (by decide)
    have sideLeftRightSide := prep RestKind.sideLeft true false [3, 7, 8]
      (side RestKind.sideLeft).2 rfl (by decide)
    have lowLeftLeftSide := prep RestKind.lowLeft false false []
      (side RestKind.lowLeft).1 rfl (by decide)
    have lowLeftRightSide := prep RestKind.lowLeft true false [6, 9, 4, 2, 3, 7, 8]
      (side RestKind.lowLeft).2 rfl (by decide)
    have cornerRightLeftSide := row (RestKind.cornerRight 1) false true [0, 1, 5, 6, 4, 2, 3]
      (side (RestKind.cornerRight 1)).1 rfl (by decide)
    have cornerRightRightSide := row (RestKind.cornerRight 1) true true []
      (side (RestKind.cornerRight 1)).2 rfl (by decide)
    have sideRightLeftSide := prep RestKind.sideRight false true [0, 1, 5]
      (side RestKind.sideRight).1 rfl (by decide)
    have sideRightRightSide := prep RestKind.sideRight true true [4, 2, 3, 9]
      (side RestKind.sideRight).2 rfl (by decide)
    have highRightLeftSide := prep RestKind.highRight false true [0, 1, 5, 6, 4, 10, 2]
      (side RestKind.highRight).1 rfl (by decide)
    have highRightRightSide := prep RestKind.highRight true true []
      (side RestKind.highRight).2 rfl (by decide)
    have hlen : ∀ {m} {s : RestKind 1} {back}, (staticFlips 1)[m]? = some (restFlip s back) →
        (germ m).toGerm.leftWord.length = (sideStrands s false).length := fun hm => by
      simpa using congrArg List.length (hG.left _ _ _ hm)
    have h6 : (staticFlips 1)[6]? = some (restFlip RestKind.highLeft false) := rfl
    have h7 : (staticFlips 1)[7]? = some (restFlip RestKind.highLeft true) := rfl
    have e6 := hC.excursion h6 h7 rfl
      (hG.turnRight hC h7 highLeftLeftSide highLeftRightSide
          rfl Cell.isTurn_rest.2.2.2.1)
      (hG.turnLeft hC h6 highLeftLeftSide highLeftRightSide
          rfl Cell.isTurn_rest.2.2.1)
    have h4 : (staticFlips 1)[4]? = some (restFlip RestKind.lowRight false) := rfl
    have h5 : (staticFlips 1)[5]? = some (restFlip RestKind.lowRight true) := rfl
    have e4 := hC.excursion h4 h5 rfl
      (hG.turnRight hC h5 lowRightLeftSide lowRightRightSide
          rfl Cell.isTurn_rest.2.1)
      (hG.turnLeft hC h4 lowRightLeftSide lowRightRightSide
          rfl Cell.isTurn_rest.1)
    have h8 : (staticFlips 1)[8]? = some (restFlip (RestKind.cornerLeft 1) false) := rfl
    have h9 : (staticFlips 1)[9]? = some (restFlip RestKind.sideLeft false) := rfl
    have h10 : (staticFlips 1)[10]? = some (restFlip RestKind.sideLeft true) := rfl
    have h11 : (staticFlips 1)[11]? = some (restFlip (RestKind.cornerLeft 1) true) := rfl
    have e8 := hC.throughCorner (right := false) rfl h8 h9 h10 h11
      (hG.cut _ _ _ h8) (hG.cut _ _ _ h11)
      (by rw [hlen h8, (side (RestKind.cornerLeft 1)).1]; rfl)
      (by rw [hlen h11, (side (RestKind.cornerLeft 1)).1]; rfl)
      Cell.isStretchWord_sideLeft.1 Cell.isStretchWord_sideLeft.2
      (fun Q hQ => hG.cornerBelow hC h11 cornerLeftLeftSide cornerLeftRightSide
          (.inl rfl) rfl hQ)
      (hC.pair h9 h10
        (hG.turnLeft hC h10 sideLeftLeftSide sideLeftRightSide
          rfl Cell.isTurn_rest.2.2.2.2.2.1)
        (hG.turnRight hC h9 sideLeftLeftSide sideLeftRightSide
          rfl Cell.isTurn_rest.2.2.2.2.1))
      (fun Q hQ => hG.cornerAbove hC h8 cornerLeftLeftSide cornerLeftRightSide
          (.inl rfl) rfl hQ)
      rfl rfl
    have h12 : (staticFlips 1)[12]? = some (restFlip (RestKind.cornerLeft 1) false) := rfl
    have h13 : (staticFlips 1)[13]? = some (restFlip RestKind.lowLeft false) := rfl
    have h14 : (staticFlips 1)[14]? = some (restFlip RestKind.lowLeft true) := rfl
    have h15 : (staticFlips 1)[15]? = some (restFlip (RestKind.cornerLeft 1) true) := rfl
    have e12 := hC.throughCorner (right := false) rfl h12 h13 h14 h15
      (hG.cut _ _ _ h12) (hG.cut _ _ _ h15)
      (by rw [hlen h12, (side (RestKind.cornerLeft 1)).1]; rfl)
      (by rw [hlen h15, (side (RestKind.cornerLeft 1)).1]; rfl)
      Cell.isStretchWord_lowLeft.1 Cell.isStretchWord_lowLeft.2
      (fun Q hQ => hG.cornerBelow hC h15 cornerLeftLeftSide cornerLeftRightSide
          (.inl rfl) rfl hQ)
      (hG.inner_lowLeft hC h13 h14 lowLeftLeftSide lowLeftRightSide)
      (fun Q hQ => hG.cornerAbove hC h12 cornerLeftLeftSide cornerLeftRightSide
          (.inl rfl) rfl hQ)
      rfl rfl
    have h16 : (staticFlips 1)[16]? = some (restFlip (RestKind.cornerRight 1) false) := rfl
    have h17 : (staticFlips 1)[17]? = some (restFlip RestKind.sideRight false) := rfl
    have h18 : (staticFlips 1)[18]? = some (restFlip RestKind.sideRight true) := rfl
    have h19 : (staticFlips 1)[19]? = some (restFlip (RestKind.cornerRight 1) true) := rfl
    have e16 := hC.throughCorner (right := true) rfl h16 h17 h18 h19
      (hG.cut _ _ _ h16) (hG.cut _ _ _ h19)
      (by rw [hlen h16, (side (RestKind.cornerRight 1)).1]; rfl)
      (by rw [hlen h19, (side (RestKind.cornerRight 1)).1]; rfl)
      Cell.isStretchWord_sideRight.1 Cell.isStretchWord_sideRight.2
      (fun Q hQ => hG.cornerBelow hC h19 cornerRightLeftSide cornerRightRightSide
          (.inr rfl) rfl hQ)
      (hC.pair h17 h18
        (hG.turnLeft hC h18 sideRightLeftSide sideRightRightSide
          rfl Cell.isTurn_rest.2.2.2.2.2.2.2)
        (hG.turnRight hC h17 sideRightLeftSide sideRightRightSide
          rfl Cell.isTurn_rest.2.2.2.2.2.2.1))
      (fun Q hQ => hG.cornerAbove hC h16 cornerRightLeftSide cornerRightRightSide
          (.inr rfl) rfl hQ)
      rfl rfl
    have h20 : (staticFlips 1)[20]? = some (restFlip (RestKind.cornerRight 1) false) := rfl
    have h21 : (staticFlips 1)[21]? = some (restFlip RestKind.highRight false) := rfl
    have h22 : (staticFlips 1)[22]? = some (restFlip RestKind.highRight true) := rfl
    have h23 : (staticFlips 1)[23]? = some (restFlip (RestKind.cornerRight 1) true) := rfl
    have e20 := hC.throughCorner (right := true) rfl h20 h21 h22 h23
      (hG.cut _ _ _ h20) (hG.cut _ _ _ h23)
      (by rw [hlen h20, (side (RestKind.cornerRight 1)).1]; rfl)
      (by rw [hlen h23, (side (RestKind.cornerRight 1)).1]; rfl)
      Cell.isStretchWord_highRight.1 Cell.isStretchWord_highRight.2
      (fun Q hQ => hG.cornerBelow hC h23 cornerRightLeftSide cornerRightRightSide
          (.inr rfl) rfl hQ)
      (hG.inner_highRight hC h21 h22 highRightLeftSide highRightRightSide)
      (fun Q hQ => hG.cornerAbove hC h20 cornerRightLeftSide cornerRightRightSide
          (.inr rfl) rfl hQ)
      rfl rfl
    let Q : ℕ → D.Row := fun j => R ([24, 20, 16, 12, 8, 4].getD j 4)
    have hplain := e6.trans e4 (hC.mem_between 6 (by omega) (by simp [hN]))
      (hC.mem_bottom (m := 8) (by simp [hN]) (by omega)) (hC.mem_top (by simp [hN])) hC.subset
      (hC.lt_between (by omega) (by simp [hN])) (hC.lt_between (by omega) (by simp [hN]))
    have five : HasSignedValue hθ D W L signedObj (R 24) (R 4)
        (highRightExcursion X θ sl f ≫ sideRightExcursion X θ sl f ≫ lowLeftExcursion X θ sl f ≫
          sideLeftExcursion X θ sl f ≫ plainExcursions X θ sl f) :=
      HasSignedValue.trans_five (P := Q) e20 e16 e12 e8 hplain hC.subset
        (hC.mem_bottom (by simp [hN]) (by simp)) (hC.mem_top (by simp [hN]))
        (fun j hj hj' => by interval_cases j <;> exact hC.mem_between _ (by simp) (by simp [hN]))
        fun j hj => by interval_cases j <;> exact hC.lt_between (by simp) (by simp [hN])
    have h := (five.cast (rowWord_one (X := X) sl) (rowWord_one (X := X) sl).symm).trans
      (hC.corners hG rfl rfl rfl rfl) (hC.mem_between 4 (by omega) (by simp [hN]))
      (hC.mem_bottom (by simp [hN]) (by omega)) hC.top_mem hC.subset
      (hC.lt_between (by omega) (by simp [hN])) (hC.lt_between (by omega) (by simp [hN]))
    rw [hN]
    exact h
  | k + 2, sl, hC, hG => hC.corners hG rfl rfl rfl rfl

end IsRestColumn

end FieldTheoryResults.Orbifold

end
