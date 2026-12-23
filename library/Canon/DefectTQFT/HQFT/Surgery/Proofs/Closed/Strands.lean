/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FieldTheoryResults.SurgeryHQFT.CouponBraid
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Closed braids without coupons

A level that only strands pass is an identity, and renaming the labels of the strands does not
change the morphism of a word.  Hence the invariant of a closed braid with a level of passing
strands is that of the coloured closed braid.

## Main results

* `ShortProofs.SurgeryHQFT.couponBraidTrace_passingStrands`: the invariant without coupons.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT FieldTheoryResults.SurgeryHQFT

universe w w' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C) {ι κ : Type}

section Level

variable (V : ι → C) {m : ℕ} (i o : Fin m → List (G × ι)) (g : Fin m → G)

/-- Passing strands are their own row above the word. -/
theorem layerTop_passing : ∀ r : List (G × ι), layerTop i g (r.map Sum.inr) = r
  | [] => rfl
  | a :: r => congrArg (a :: ·) (layerTop_passing r)

/-- Passing strands are their own row below the word. -/
theorem layerBottom_passing : ∀ r : List (G × ι), layerBottom o g (r.map Sum.inr) = r
  | [] => rfl
  | a :: r => congrArg (a :: ·) (layerBottom_passing r)

/-- A level that only strands pass is an identity. -/
theorem layerHom_passing (f : ∀ c, rowObj S V (i c) ⟶ rowObj S V (o c)) : ∀ r : List (G × ι),
    layerHom S V i o g f (r.map Sum.inr) = eqToHom (congrArg (rowObj S V)
      ((layerTop_passing i g r).trans (layerBottom_passing o g r).symm))
  | [] => (eqToHom_refl _ rfl).symm
  | a :: r => by
    have strand : ∀ {A B : C} (φ : A ⟶ B) (Y : C),
        (Y ◁ (λ_ A).inv ≫ (α_ Y (𝟙_ C) A).inv) ≫ (𝟙 (Y ⊗ 𝟙_ C) ⊗ₘ φ) ≫
          ((α_ Y (𝟙_ C) B).hom ≫ Y ◁ (λ_ B).hom) = Y ◁ φ := fun φ Y => by
      monoidal
    change (rowAppendIso S V [a] _).hom ≫ (𝟙 _ ⊗ₘ layerHom S V i o g f (r.map Sum.inr)) ≫
      (rowAppendIso S V [a] _).inv = _
    rw [layerHom_passing f r]
    refine (strand _ _).trans ?_
    exact MonoidalCategory.whiskerLeft_eqToHom _ _

end Level

variable (f : κ → ι) (d : ι → G) (V : ι → C) (hV : ∀ c, S.grading.component (d c) (V c))

/-- Renamed rows cross alike. -/
theorem crossRow_rename : ∀ (i : ℕ) (e : Bool) (r : List (G × κ)),
    crossRow d i e (r.map (Prod.map id f)) =
      (crossRow (fun c => d (f c)) i e r).map (Prod.map id f)
  | 0, true, [] => rfl
  | 0, false, [] => rfl
  | 0, true, [_] => rfl
  | 0, false, [_] => rfl
  | 0, true, _ :: _ :: _ => rfl
  | 0, false, _ :: _ :: _ => rfl
  | _ + 1, _, [] => rfl
  | i + 1, e, a :: r => congrArg (Prod.map id f a :: ·) (crossRow_rename i e r)

/-- Renamed rows rise alike along a word. -/
theorem wordRow_rename {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × κ)),
    wordRow d w (r.map (Prod.map id f)) = (wordRow (fun c => d (f c)) w r).map (Prod.map id f)
  | [], _ => rfl
  | a :: w, r => by rw [wordRow, wordRow_rename w r, crossRow_rename f d, wordRow]

/-- The morphism of a crossing does not see the names of the labels. -/
theorem crossHom_rename : ∀ (i : ℕ) (e : Bool) (r : List (G × κ)),
    HEq (crossHom S d V hV i e (r.map (Prod.map id f)))
      (crossHom S (fun c => d (f c)) (fun c => V (f c)) (fun c => hV (f c)) i e r)
  | 0, true, [] => HEq.rfl
  | 0, false, [] => HEq.rfl
  | 0, true, [_] => by
    simp only [crossHom]
    exact HEq.rfl
  | 0, false, [_] => by
    simp only [crossHom]
    exact HEq.rfl
  | 0, true, a :: b :: r => by
    have key : ∀ {A B A' : C} {Z Z' : C} (h : Z = Z') (φ : A ⊗ B ⟶ A' ⊗ A),
        HEq ((α_ A B Z).inv ≫ φ ▷ Z ≫ (α_ A' A Z).hom)
          ((α_ A B Z').inv ≫ φ ▷ Z' ≫ (α_ A' A Z').hom) := by
      rintro A B A' Z _ rfl φ
      rfl
    exact key (rowObj_map S V f r) _
  | 0, false, a :: b :: r => by
    have key : ∀ {A B B' : C} {Z Z' : C} (h : Z = Z') (φ : A ⊗ B ⟶ B ⊗ B'),
        HEq ((α_ A B Z).inv ≫ φ ▷ Z ≫ (α_ B B' Z).hom)
          ((α_ A B Z').inv ≫ φ ▷ Z' ≫ (α_ B B' Z').hom) := by
      rintro A B B' Z _ rfl φ
      rfl
    exact key (rowObj_map S V f r) _
  | _ + 1, _, [] => HEq.rfl
  | i + 1, e, a :: r => by
    have key : ∀ {Y Y' Z Z' : C} (A : C) (_ : Y = Y') (_ : Z = Z') {φ : Y ⟶ Z} {ψ : Y' ⟶ Z'},
        HEq φ ψ → HEq (A ◁ φ) (A ◁ ψ) := by
      rintro Y _ Z _ A rfl rfl φ ψ h
      rw [eq_of_heq h]
    exact key _ (rowObj_map S V f r)
      (by rw [crossRow_rename f d]; exact rowObj_map S V f _) (crossHom_rename i e r)

/-- The morphism of a word does not see the names of the labels. -/
theorem wordHom_rename {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r : List (G × κ)),
    HEq (wordHom S d V hV w (r.map (Prod.map id f)))
      (wordHom S (fun c => d (f c)) (fun c => V (f c)) (fun c => hV (f c)) w r)
  | [], r => by
    have key : ∀ {A A' : C}, A = A' → HEq (𝟙 A) (𝟙 A') := by rintro A _ rfl; rfl
    exact key (rowObj_map S V f r)
  | a :: w, r => by
    have hmid := (congrArg (rowObj S V) (wordRow_rename f d w r)).trans (rowObj_map S V f _)
    have htop := (congrArg (rowObj S V) (wordRow_rename f d (a :: w) r)).trans (rowObj_map S V f _)
    have hc : HEq (crossHom S d V hV a.1.val a.2 (wordRow d w (r.map (Prod.map id f))))
        (crossHom S (fun c => d (f c)) (fun c => V (f c)) (fun c => hV (f c)) a.1.val a.2
          (wordRow (fun c => d (f c)) w r)) := by
      rw [wordRow_rename f d w r]
      exact crossHom_rename S f d V hV _ _ _
    have key : ∀ {A A' B B' Z Z' : C} (_ : A = A') (_ : B = B') (_ : Z = Z') {p : A ⟶ B}
        {p' : A' ⟶ B'} {q : B ⟶ Z} {q' : B' ⟶ Z'}, HEq p p' → HEq q q' →
        HEq (p ≫ q) (p' ≫ q') := by
      rintro A _ B _ Z _ rfl rfl rfl p p' q q' hp hq
      rw [eq_of_heq hp, eq_of_heq hq]
    exact key (rowObj_map S V f r) hmid htop (wordHom_rename w r) hc

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **No coupon.**  A level of passing strands with renamed labels gives the invariant of the
coloured closed braid. -/
theorem couponBraidTrace_passingStrands {n : ℕ} (w : List (Fin (n - 1) × Bool)) (t : Fin n → G)
    (e : ReshetikhinTuraev.Component w → ι) {m : ℕ} (i o : Fin m → List (G × ι)) (g : Fin m → G)
    (φ : ∀ c, rowObj S V (i c) ⟶ rowObj S V (o c)) (segs : List (Fin m ⊕ (G × ι)))
    (hsegs : segs = ((slotRow w t).map (Prod.map id e)).map Sum.inr)
    (ht : wordRow (fun c => d (e c)) w (slotRow w t) = slotRow w t)
    (h : wordRow d w (layerBottom o g segs) = layerTop i g segs) :
    couponBraidTrace S V i o g φ d hV w segs h =
      colouredBraidTrace S w t (fun c => d (e c)) (fun c => V (e c)) (fun c => hV (e c)) ht := by
  subst hsegs
  unfold couponBraidTrace colouredBraidTrace
  rw [layerHom_passing, eqToHom_trans]
  have key : ∀ (r : List (G × ι)) (e' : r = (slotRow w t).map (Prod.map id e))
      (hr : wordRow d w r = r),
      PivotalCategoryB.scalarTrace k
          (wordHom S d V hV w r ≫ eqToHom (congrArg (rowObj S V) hr)) =
        PivotalCategoryB.scalarTrace k
          (wordHom S (fun c => d (e c)) (fun c => V (e c)) (fun c => hV (e c)) w (slotRow w t) ≫
            eqToHom (congrArg (rowObj S fun c => V (e c)) ht)) := by
    rintro _ rfl hr
    have same : ∀ {A A' B B' : C} (_ : A = A') (_ : B = B') {p : A ⟶ B} {p' : A' ⟶ B'}
        (hB : B = A) (hB' : B' = A'), HEq p p' →
        PivotalCategoryB.scalarTrace k (p ≫ eqToHom hB) =
          PivotalCategoryB.scalarTrace k (p' ≫ eqToHom hB') := by
      rintro A _ B _ rfl rfl p p' hB hB' hp
      rw [eq_of_heq hp]
    refine same (rowObj_map S V e _) ?_ _ _ (wordHom_rename S e d V hV w _)
    rw [wordRow_rename e d]
    exact rowObj_map S V e _
  exact key _ (layerBottom_passing o g _) (by rw [layerBottom_passing, wordRow_rename e d, ht])

end ShortProofs.SurgeryHQFT

end
