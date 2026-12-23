/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookSlabs

/-!
# A labelled diagram on the screen of a book

The diagram on the screen of a book with its pieces, coupons, labels and the germs of its windows,
collected so that the values of its slabs can be computed independently of each other.

## Main definitions

* `FieldTheoryResults.SurgeryHQFT.BookDrawing`: such a diagram, with given objects at the faces and slots.
* `FieldTheoryResults.SurgeryHQFT.BookDrawing.levels`: the levels at which it is cut.

## Main results

* `FieldTheoryResults.SurgeryHQFT.BookDrawing.isCouponOf`: the legs of a flip meet in its coupon.
-/

open Set CategoryTheory MonoidalCategory RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (bookFlips bookWord bookSchedule)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (centres)
open DefectTQFT.SurgeryHQFT.OpenBook.Cell (BookShears BookChoices BookScene IsBookPlan
  HasPlannedLines WindowPlan facePorts leaves shownPlaque)

universe v u

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {s : BookShears w} {slack : ℝ}
  {C : BookChoices s slack}
  {Cat : Type u} [Category.{v} Cat] [MonoidalCategory Cat] [RightRigidCategory Cat]

/-- **A diagram on the screen of a book** with the objects `obj` at the faces, the coupons `coupon`
and the objects `slotCol` at the slots: it is a front picture whose ribbons pass the back at most
once and run in their directions, it shows the pieces and coupons of the flips, and each window
has a germ along its plan. -/
structure BookDrawing (E : BookScene C) (obj : Fin (bookFlips w).length → Fin 4 → Cat)
    (coupon : Fin (bookFlips w).length → Arrow Cat) (slotCol : Fin n → Cat)
    (A : Boundary Cat) where
  /-- The diagram. -/
  diagram : Diagram A A
  /-- It shows the curves of the screen. -/
  shows : diagram.ShowsPieces E.curve
  /-- The coupon of each flip. -/
  couponEquiv : Fin (bookFlips w).length ≃ Fin diagram.graph.coupons
  centred : A.IsCentred
  front : diagram.IsFrontPicture
  dir : ∀ r, diagram.graph.dir r = true
  passage : ∀ r, IsInFront (diagram.strand r) (diagram.framing r) ∨
    HasPassage (diagram.strand r) (diagram.framing r)
  forward : ∀ p, shows.forward p =
    Sum.elim (fun a => leaves (bookFlips w)[a.1.1] a.2) (fun _ => false) p
  colour : ∀ p, diagram.colouring.ribbon (shows.ribbon p) =
    Sum.elim (fun a => obj a.1 a.2) slotCol p
  plaque : ∀ m, diagram.plaque (couponEquiv m) =
    shownPlaque (centres (bookWord w) ∘ (bookSchedule w).time) (bookFlips w) C.straighten E.map m
  coupon_eq : ∀ m, Arrow.mk (diagram.colouring.coupon (couponEquiv m)) = coupon m
  legs : ∀ m top, diagram.graph.legs (couponEquiv m) top =
    (facePorts (bookFlips w)[m.1].positive top).map fun j => (shows.ribbon (.inl (m, j)), !top)
  /-- The plan of a window. -/
  plan : Fin (bookFlips w).length → WindowPlan
  /-- The germ of a window. -/
  germ : Fin (bookFlips w).length → diagram.StagedGerm
  plannedLines : ∀ k, HasPlannedLines (s.forms k) (s.line k) (plan k)
  isGerm : ∀ k, E.IsGermOf shows k (plan k) (germ k)

namespace BookDrawing

variable {E : BookScene C} {obj : Fin (bookFlips w).length → Fin 4 → Cat}
  {coupon : Fin (bookFlips w).length → Arrow Cat} {slotCol : Fin n → Cat} {A : Boundary Cat}
  (B : BookDrawing E obj coupon slotCol A)

/-- The legs run out of their coupons as their faces do. -/
theorem forward_leg (a : Fin (bookFlips w).length × Fin 4) :
    B.shows.forward (.inl a) = leaves (bookFlips w)[a.1.1] a.2 :=
  B.forward (.inl a)

/-- The directions and colours of the ribbons, in the form that the bands ask for, the slots
running down. -/
theorem label (p : (Fin (bookFlips w).length × Fin 4) ⊕ Fin n) :
    B.diagram.graph.dir (B.shows.ribbon p) =
        (Sum.elim (fun a => leaves (bookFlips w)[a.1.1] a.2) (fun _ => false) p ==
          B.shows.forward p) ∧
      B.diagram.colouring.ribbon (B.shows.ribbon p) = Sum.elim (fun a => obj a.1 a.2) slotCol p :=
  ⟨by rw [B.dir, B.forward, beq_self_eq_true], B.colour p⟩

/-- The levels at which a diagram on the screen of a book is cut. -/
def levels : BookLevels (bookFlips w).length :=
  BookScene.germLevels B.isGerm

/-- The legs of a flip meet in its coupon with the objects of its faces. -/
theorem isCouponOf (k : Fin (bookFlips w).length) {a b c d : Fin 4}
    (hab : facePorts (bookFlips w)[k.1].positive false = [a, b])
    (hcd : facePorts (bookFlips w)[k.1].positive true = [c, d]) :
    Cell.IsCouponOf (B.germ k) (B.couponEquiv k) (obj k) a b c d :=
  BookScene.isCouponOf B.isGerm B.forward_leg B.plaque B.legs B.front B.dir k
    (fun j => B.colour (.inl (k, j))) hab hcd

end BookDrawing

end FieldTheoryResults.SurgeryHQFT

end
