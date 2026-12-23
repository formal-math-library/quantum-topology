/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.BookWindows.Operators
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BlockFactors

/-!
# A letter of one colour from the germs of its windows

The germ of each of the nine flips of a letter shows its coupon, turned as its plan asks, between
the two rows of blocks.  With the bands between the flips the nine germs give the operator of the
letter between the rows at rest after and before it.

## Main results

* `FieldTheoryResults.Orbifold.hasBlockValue_letterPictureOf`,
  `FieldTheoryResults.Orbifold.hasBlockValue_letterPictureBackOf`: the two pictures.
* `FieldTheoryResults.Orbifold.hasSignedValue_of_hasBlockValue`: blocks read between the rows at rest.
-/

open CategoryTheory MonoidalCategory Autonomous
open RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages
open DefectTQFT.BookPicture (Strand startRow letterRow signedIso)
open DefectTQFT.BookPage (flipPlace flipPositive)
open TangleB.RibbonCat

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {A B : Boundary C} {D : Diagram A B} {W : Finset (ℝ × ℝ)}
  {L : Set ℝ} {X : C} {n : ℕ}

/-- **A block value between named rows**, read in the category. -/
theorem hasSignedValue_of_hasBlockValue {L₁ : Type*} {E : L₁ → List (C × Bool)} {P Q : D.Row}
    {l m : List L₁} {F : listObj (fun x => listObj signedObj (E x)) l ⟶
      listObj (fun x => listObj signedObj (E x)) m}
    (h : HasBlockValue hθ D W L E P Q F) {u v : List (C × Bool)} (hu : u = flatMap' E l)
    (hv : flatMap' E m = v) :
    HasSignedValue hθ D W L signedObj P Q
      ((castIso signedObj hu).hom ≫ factorMap signedObj E F ≫ (castIso signedObj hv).hom) := by
  obtain ⟨hP, hQ, h⟩ := h
  subst hu hv
  refine ⟨congrArg (List.map signedObj) hP, congrArg (List.map signedObj) hQ, ?_⟩
  have key : ∀ {u u' : List (C × Bool)} (e : u = u') (e' : u.map signedObj = u'.map signedObj),
      (signedIso signedObj e').hom = (castIso signedObj e).hom ∧
        (signedIso signedObj e').inv = (castIso signedObj e).inv := by
    rintro u _ rfl e'
    simp [signedIso]
  rw [(key hP _).1, (key hQ _).2]
  simpa using h

variable {a : Fin (n - 1) × Bool} {sl : Fin n → C} {f : Fin 9 → (X ⊗ X ⟶ X ⊗ X)}
  (germ : Fin 9 → StagedGerm D) (coupon : Fin 9 → Fin D.graph.coupons) (P : ℕ → D.Row)

/-- **The windows of a letter with the left slit below give its picture.** -/
theorem hasBlockValue_letterPictureOf (hL : L ⊆ Set.Ioo 0 1)
    (hbot : (P 0).height ∈ insert 0 L) (htop : (P 17).height ∈ insert 1 L)
    (hmid : ∀ j, 0 < j → j < 17 → (P j).height ∈ L)
    (hlt : ∀ j < 17, (P j).height < (P (j + 1)).height)
    (hcut : ∀ q, Cell.IsWindowCut (germ q) (Cell.windowPlan q false) W L)
    (hK : ∀ q, if flipPositive q false then
        Cell.IsCouponOf (germ q) (coupon q) (fun _ => X) 2 0 1 3
      else Cell.IsCouponOf (germ q) (coupon q) (fun _ => X) 1 3 2 0)
    (harrow : ∀ q, Arrow.mk (D.colouring.coupon (coupon q)) = Arrow.mk (f q))
    (hlow : ∀ q : Fin 9, (P (16 - 2 * q.val)).height = (germ q).rowHeight false 0)
    (hhigh : ∀ q : Fin 9, (P (17 - 2 * q.val)).height = (germ q).rowHeight true 0)
    (hleft : ∀ q : Fin 9, (germ q).toGerm.leftWord =
      flatMap' (letterFactors X a sl) ((letterRow q).take (flipPlace q)))
    (hright : ∀ q : Fin 9, (germ q).toGerm.rightWord =
      flatMap' (letterFactors X a sl) ((letterRow q).drop (flipPlace q + 2)))
    (b : ∀ k : Fin 8, HasBlockValue hθ D W L (letterFactors X a sl) (P (15 - 2 * k))
      (P (16 - 2 * k)) (braidTo (blockObj (letterFactors X a sl)) _ (between_braidList k))) :
    HasBlockValue hθ D W L (letterFactors X a sl) (P 0) (P 17)
      (letterPictureOf θ X a sl f) := by
  refine hasBlockValue_letterPicture_windows hL hbot htop hmid hlt
      (c₈ := ?_) (c₇ := ?_) (c₆ := ?_) (c₅ := ?_) (c₄ := ?_) (c₃ := ?_) (c₂ := ?_) (c₁ := ?_)
      (c₀ := ?_) b
  · exact ((hcut 8).hasSpanValue_turnRight (hK 8) Cell.isTurnRight_windowPlan.2.2.2.2 (f 8)
      (harrow 8).symm).hasBlockValue (E := letterFactors X a sl)
        (hlow 8) (hhigh 8) (a := .new 8 false) (b := .new 8 true)
      rfl rfl rfl rfl ((List.append_nil _).trans (hleft 8)) (hright 8)
  · exact ((hcut 7).hasSpanValue_lowSeven (hK 7) (f 7)
      (harrow 7).symm).hasBlockValue (E := letterFactors X a sl)
        (hlow 7) (hhigh 7) (a := .new 7 true) (b := .new 7 false)
      rfl rfl rfl rfl ((List.append_nil _).trans (hleft 7)) (hright 7)
  · exact ((hcut 6).hasSpanValue_turnRight (hK 6) Cell.isTurnRight_windowPlan.2.2.2.1 (f 6)
      (harrow 6).symm).hasBlockValue (E := letterFactors X a sl)
        (hlow 6) (hhigh 6) (a := .new 6 true) (b := .new 6 false)
      rfl rfl rfl rfl ((List.append_nil _).trans (hleft 6)) (hright 6)
  · exact ((hcut 5).hasSpanValue_turnTwice (hK 5) Cell.isTurnTwice_windowPlan.1 (f 5)
      (harrow 5).symm).hasBlockValue (E := letterFactors X a sl)
        (hlow 5) (hhigh 5) (a := .new 5 false) (b := .new 5 true)
      rfl rfl rfl rfl ((List.append_nil _).trans (hleft 5)) (hright 5)
  · exact ((hcut 4).hasSpanValue_turnRight (hK 4) Cell.isTurnRight_windowPlan.2.2.1 (f 4)
      (harrow 4).symm).hasBlockValue (E := letterFactors X a sl)
        (hlow 4) (hhigh 4) (a := .new 4 true) (b := .new 4 false)
      rfl rfl rfl rfl ((List.append_nil _).trans (hleft 4)) (hright 4)
  · exact ((hcut 3).hasSpanValue_turnLeft (hK 3) Cell.isTurnLeft_windowPlan.2.1 (f 3)
      (harrow 3).symm).hasBlockValue (E := letterFactors X a sl)
        (hlow 3) (hhigh 3) (a := .new 3 false) (b := .new 3 true)
      rfl rfl rfl rfl ((List.append_nil _).trans (hleft 3)) (hright 3)
  · exact ((hcut 2).hasSpanValue_turnLeft (hK 2) Cell.isTurnLeft_windowPlan.1 (f 2)
      (harrow 2).symm).hasBlockValue (E := letterFactors X a sl)
        (hlow 2) (hhigh 2) (a := .new 2 true) (b := .new 2 false)
      rfl rfl rfl rfl ((List.append_nil _).trans (hleft 2)) (hright 2)
  · exact ((hcut 1).hasSpanValue_lowOne (hK 1) (f 1)
      (harrow 1).symm).hasBlockValue_crossing_below (E := letterFactors X a sl)
        (hlow 1) (hhigh 1) (a := .new 1 false)
      (b := .new 1 true) rfl rfl rfl rfl ((List.append_nil _).trans (hleft 1)) (hright 1)
      (by decide) (by decide) _
  · exact ((hcut 0).hasSpanValue_lowZero (hK 0) (f 0)
      (harrow 0).symm).hasBlockValue_crossing_below (E := letterFactors X a sl)
        (hlow 0) (hhigh 0) (a := .new 0 true)
      (b := .new 0 false) rfl rfl rfl rfl ((List.append_nil _).trans (hleft 0)) (hright 0)
      (by decide) (by decide) _

/-- **The windows of a letter with the left slit above give its picture.** -/
theorem hasBlockValue_letterPictureBackOf (hL : L ⊆ Set.Ioo 0 1)
    (hbot : (P 0).height ∈ insert 0 L) (htop : (P 17).height ∈ insert 1 L)
    (hmid : ∀ j, 0 < j → j < 17 → (P j).height ∈ L)
    (hlt : ∀ j < 17, (P j).height < (P (j + 1)).height)
    (hcut : ∀ q, Cell.IsWindowCut (germ q) (Cell.windowPlan q true) W L)
    (hK : ∀ q, if flipPositive q true then
        Cell.IsCouponOf (germ q) (coupon q) (fun _ => X) 2 0 1 3
      else Cell.IsCouponOf (germ q) (coupon q) (fun _ => X) 1 3 2 0)
    (harrow : ∀ q, Arrow.mk (D.colouring.coupon (coupon q)) = Arrow.mk (f q))
    (hlow : ∀ q : Fin 9, (P (2 * q.val)).height = (germ q).rowHeight false 0)
    (hhigh : ∀ q : Fin 9, (P (2 * q.val + 1)).height = (germ q).rowHeight true 0)
    (hleft : ∀ q : Fin 9, (germ q).toGerm.leftWord =
      flatMap' (letterFactors X a sl) ((letterRow q).take (flipPlace q)))
    (hright : ∀ q : Fin 9, (germ q).toGerm.rightWord =
      flatMap' (letterFactors X a sl) ((letterRow q).drop (flipPlace q + 2)))
    (b : ∀ k : Fin 8, HasBlockValue hθ D W L (letterFactors X a sl) (P (15 - 2 * k))
      (P (16 - 2 * k)) (braidTo (blockObj (letterFactors X a sl)) _ (betweenBack_braidList k))) :
    HasBlockValue hθ D W L (letterFactors X a sl) (P 0) (P 17)
      (letterPictureBackOf θ X a sl f) := by
  refine hasBlockValue_letterPictureBack_windows hL hbot htop hmid hlt
      (c₀ := ?_) (c₁ := ?_) (c₂ := ?_) (c₃ := ?_) (c₄ := ?_) (c₅ := ?_) (c₆ := ?_) (c₇ := ?_)
      (c₈ := ?_) b
  · exact ((hcut 0).hasSpanValue_lowZeroBack (hK 0) (f 0)
      (harrow 0).symm).hasBlockValue_crossing_above (E := letterFactors X a sl)
        (hlow 0) (hhigh 0) (a := .old 4) (b := .old 6)
      (a' := .new 0 true) (b' := .new 0 false)
      rfl rfl rfl rfl ((List.append_nil _).trans (hleft 0)) (hright 0)
      (by decide) (by decide) _
  · exact ((hcut 1).hasSpanValue_lowOneBack (hK 1) (f 1)
      (harrow 1).symm).hasBlockValue_crossing_above (E := letterFactors X a sl)
        (hlow 1) (hhigh 1) (a := .old 3) (b := .old 5)
      (a' := .new 1 false) (b' := .new 1 true)
      rfl rfl rfl rfl ((List.append_nil _).trans (hleft 1)) (hright 1)
      (by decide) (by decide) _
  · exact ((hcut 2).hasSpanValue_turnRight (hK 2) Cell.isTurnRight_windowPlan.1 (f 2)
      (harrow 2).symm).hasBlockValue (E := letterFactors X a sl)
        (hlow 2) (hhigh 2) (a := .old 1) (b := .new 1 true)
      rfl rfl rfl rfl ((List.append_nil _).trans (hleft 2)) (hright 2)
  · exact ((hcut 3).hasSpanValue_turnRight (hK 3) Cell.isTurnRight_windowPlan.2.1 (f 3)
      (harrow 3).symm).hasBlockValue (E := letterFactors X a sl)
        (hlow 3) (hhigh 3) (a := .new 0 true) (b := .old 8)
      rfl rfl rfl rfl ((List.append_nil _).trans (hleft 3)) (hright 3)
  · exact ((hcut 4).hasSpanValue_turnLeft (hK 4) Cell.isTurnLeft_windowPlan.2.2.1 (f 4)
      (harrow 4).symm).hasBlockValue (E := letterFactors X a sl)
        (hlow 4) (hhigh 4) (a := .new 0 false) (b := .new 1 false)
      rfl rfl rfl rfl ((List.append_nil _).trans (hleft 4)) (hright 4)
  · exact ((hcut 5).hasSpanValue_turnTwice (hK 5) Cell.isTurnTwice_windowPlan.2 (f 5)
      (harrow 5).symm).hasBlockValue (E := letterFactors X a sl)
        (hlow 5) (hhigh 5) (a := .new 3 true) (b := .old 9)
      rfl rfl rfl rfl ((List.append_nil _).trans (hleft 5)) (hright 5)
  · exact ((hcut 6).hasSpanValue_turnLeft (hK 6) Cell.isTurnLeft_windowPlan.2.2.2.1 (f 6)
      (harrow 6).symm).hasBlockValue (E := letterFactors X a sl)
        (hlow 6) (hhigh 6) (a := .new 4 false) (b := .new 5 false)
      rfl rfl rfl rfl ((List.append_nil _).trans (hleft 6)) (hright 6)
  · exact ((hcut 7).hasSpanValue_lowSevenBack (hK 7) (f 7)
      (harrow 7).symm).hasBlockValue (E := letterFactors X a sl)
        (hlow 7) (hhigh 7) (a := .old 0) (b := .new 2 true)
      rfl rfl rfl rfl ((List.append_nil _).trans (hleft 7)) (hright 7)
  · exact ((hcut 8).hasSpanValue_turnLeft (hK 8) Cell.isTurnLeft_windowPlan.2.2.2.2 (f 8)
      (harrow 8).symm).hasBlockValue (E := letterFactors X a sl)
        (hlow 8) (hhigh 8) (a := .new 7 false) (b := .new 4 true)
      rfl rfl rfl rfl ((List.append_nil _).trans (hleft 8)) (hright 8)

end FieldTheoryResults.Orbifold

end
