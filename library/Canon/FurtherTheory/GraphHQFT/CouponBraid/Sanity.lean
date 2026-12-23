/-
Tests of the value of coloured braids with coupons.
-/
import Canon.FurtherTheory.GraphHQFT.ClosedBraid.Sanity
import Canon.FurtherTheory.GraphHQFT.CouponBraid
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponBraid

/-!
# Tests for coloured braids with coupons

* The value is that of the functor of coloured `G`-graphs on the graph that is drawn, and its trace
  is the invariant of the closure.  Without coupons the trace is that of the coloured closed braid.
* A coupon on all strands, without crossings, has its colour as the value.
* Graphs coloured by lines: the value of every braid of strands with charges.  A crossing, a coupon
  under a braid on three strands, and two coupons beside each other.
-/

namespace FurtherTheory.GraphHQFT.CouponBraidSanity

open CategoryTheory MonoidalCategory TensorCat DefectTQFT CrossedRibbon
open DefectTQFT.SurgeryInvariantSanity (length_wordRow)
open Equiv (swap)
open GraphDiagramSanity (S₃)
open ClosedBraidSanity (charged exponent val_pageDiagram val_wordDiagram)
open ReshetikhinTuraev (Component)
open FieldTheoryResults.SurgeryHQFT (couponBraidTrace layerTop layerBottom rowAppendIso)
open FieldTheoryResults.SurgeryHQFT.CouponBraidSanity (couponBraidTrace_strands)

universe w w' v u

noncomputable section

/-! ### Any crossed category -/

section General

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C} {ι : Type}
  {d : ι → G} {V : ι → C} (hV : ∀ a, S.grading.component (d a) (V a)) {m : ℕ}
  {inputs outputs : Fin m → List (G × ι)} (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
  {n : ℕ} (w : List (Fin (n - 1) × Bool)) (page : List (Fin m ⊕ (G × ι))) (label : Fin n → G × ι)

/-- Cutting off the empty row. -/
theorem eqToHom_comp_rowAppendIso : ∀ r : List (G × ι),
    eqToHom (congrArg (rowObj S V) r.append_nil.symm) ≫ (rowAppendIso S V r []).hom =
      (ρ_ (rowObj S V r)).inv
  | [] => (Category.id_comp _).trans unitors_inv_equal
  | a :: r => by
    have key : ∀ {A R R' : C} {e : R = R'} {i : R' ⟶ R ⊗ 𝟙_ C} (_ : eqToHom e ≫ i = (ρ_ R).inv),
        eqToHom (congrArg (A ⊗ ·) e) ≫ A ◁ i ≫ (α_ A R (𝟙_ C)).inv = (ρ_ (A ⊗ R)).inv := by
      rintro A R _ rfl i h
      obtain rfl : i = (ρ_ R).inv := (Category.id_comp _).symm.trans h
      simp
    exact key (eqToHom_comp_rowAppendIso r)

/-- **A coupon on all strands**, without crossings, has its colour as the value. -/
theorem couponBraidHom_coupon (f : End (rowObj S V (List.ofFn label))) (h h') :
    couponBraidHom hV (inputs := fun _ : Fin 1 => List.ofFn label)
      (outputs := fun _ => List.ofFn label) (fun _ => f) [] [.inl 0] label h h' = f := by
  have key : ∀ {X Y : C} {e : X = Y} {i : Y ≅ X ⊗ 𝟙_ C} {f : X ⟶ X} {e' : Y = X}
      (_ : eqToHom e ≫ i.hom = (ρ_ X).inv),
        eqToHom e ≫ (i.hom ≫ (f ⊗ₘ 𝟙 (𝟙_ C)) ≫ i.inv) ≫ 𝟙 Y ≫ eqToHom e' = f := by
    rintro X _ rfl i f _ h
    obtain rfl : i = (ρ_ X).symm := Iso.ext ((Category.id_comp _).symm.trans h)
    simp
  exact key (eqToHom_comp_rowAppendIso (List.ofFn label))

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- **The value `F(Ω)`** is that of the functor of coloured `G`-graphs on the graph that is drawn:
the page of the coupons with the braid on top of it. -/
theorem couponBraidHom_eq_eval (h h') : ∃ e e', couponBraidHom hV f w page label h h' =
    eqToHom e ≫ ((pageDiagram hV f (fun _ => 1) page).comp (wordDiagram hV w _)).eval ≫
      eqToHom e' := by
  have hi : ∀ {r r' : List (G × ι)} (e : r = r'), (strandRowIsoOf hV e).hom =
      eqToHom ((obj_strandRow hV r).trans (congrArg (rowObj S V) e)) := by
    rintro r _ rfl
    rw [strandRowIsoOf_rfl, strandRowIso_eq]
    rfl
  have hp := eval_pageDiagram hV f (fun _ => 1) page
  have hw := eval_wordDiagramOf hV w
    ((layerBottom_eq outputs (fun _ => 1) page).symm.trans (layerBottom_one page))
  rw [hi, hi, layerHom_one] at hp
  rw [hi, hi] at hw
  have key : ∀ {A B D A' B' D' P Q R T : C} {p : A ⟶ B} {q : B ⟶ D} {p' : A' ⟶ B'} {q' : B' ⟶ D'}
      {a : A = P} {b : B = Q} {b' : B = B'} {c : D = D'} {u : P = A'} {v : B' = Q} {x : R = A'}
      {y : D' = T} (_ : p ≫ eqToHom b = eqToHom a ≫ eqToHom u ≫ p' ≫ eqToHom v)
      (_ : q ≫ eqToHom c = eqToHom b' ≫ q'), ∃ e e',
        eqToHom x ≫ p' ≫ q' ≫ eqToHom y = eqToHom e ≫ (p ≫ q) ≫ eqToHom e' := by
    rintro A B D _ _ _ _ _ _ _ p q p' q' rfl rfl rfl rfl rfl _ rfl rfl h h'
    refine ⟨rfl, rfl, ?_⟩
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h h' ⊢
    rw [h, h']
  exact key hp hw

/-- **The trace** is the invariant of the closure of the braid, with its coupons. -/
theorem scalarTrace_closure (h h' h'') :
    PivotalCategoryB.scalarTrace k (couponBraidHom hV f w page label h h') =
      couponBraidTrace S V inputs outputs (fun _ => 1) f d hV w page h'' :=
  scalarTrace_couponBraidHom f hV w page label h h' h''

/-- **Links.**  Without coupons the trace is the invariant of the coloured closed braid. -/
theorem scalarTrace_link (t : Fin n → G) (d : Component w → G) (U : Component w → C)
    (hU : ∀ c, S.grading.component (d c) (U c)) (ht : wordRow d w (slotRow w t) = slotRow w t)
    (h h') : PivotalCategoryB.scalarTrace k (couponBraidHom hU (inputs := Fin.elim0)
      (outputs := Fin.elim0) (fun c : Fin 0 => c.elim0) w ((slotRow w t).map .inr)
        (fun a => (t a, Component.mk w a)) h h') = colouredBraidTrace S w t d U hU ht :=
  (scalarTrace_couponBraidHom _ hU w _ _ h h'
    (by rw [layerBottom_one, layerTop_one]; exact h'.trans h.symm)).trans
    (couponBraidTrace_strands S w t d U hU _ _ _ _ ht _)

end General

/-! ### Graphs coloured by lines -/

section Lines

attribute [local instance] chargePivotal

variable {ι : Type} (a : ι → S₃) (z : ι → ℤ) {m : ℕ} {inputs outputs : Fin m → List (S₃ × ι)}
  (f : ∀ c, rowObj lines (charged a z) (inputs c) ⟶ rowObj lines (charged a z) (outputs c))

/-- **The value of a braid with coupons** on strands with charges: each crossing of strands of the
charges `y` and `z` gives `2 ^ (y * z)` or its inverse, and each coupon its colour. -/
theorem val_couponBraidHom {n : ℕ} (w : List (Fin (n - 1) × Bool)) (page : List (Fin m ⊕ (S₃ × ι)))
    (label : Fin n → S₃ × ι) (h h') :
    (couponBraidHom (S := lines) (V := charged a z) (fun _ => rfl) f w page label h h').1 =
      2 ^ exponent a z w (pageLabels outputs page) *
        ((page.filterMap Sum.getLeft?).map fun c => (f c).1).prod := by
  have hr : pageRow outputs (fun _ => 1) page = pageLabels outputs page :=
    (layerBottom_eq outputs _ page).symm.trans (layerBottom_one page)
  have hn : (pageRow outputs (fun _ => 1) page).length = n := by
    rw [hr, ← length_wordRow _ w]
    exact (congrArg List.length h').trans List.length_ofFn
  obtain ⟨e, e', h⟩ := couponBraidHom_eq_eval (S := lines) (V := charged a z) (fun _ => rfl) f w
    page label h h'
  rw [h, PointedSkel.comp_val, PointedSkel.comp_val, PointedSkel.eqToHom_val,
    PointedSkel.eqToHom_val, one_mul, mul_one, ← hr]
  refine (PointedSkel.comp_val _ _).trans ?_
  rw [val_pageDiagram, val_wordDiagram a z _ hn, mul_comm]

/-- The drawing fits together, and its value is the number `v`. -/
def HasValue {n : ℕ} (w : List (Fin (n - 1) × Bool)) (page : List (Fin m ⊕ (S₃ × ι)))
    (label : Fin n → S₃ × ι) (v : ℚ) : Prop :=
  ∃ h h', (couponBraidHom (S := lines) (V := charged a z) (fun _ => rfl) f w page label h h').1 = v

/-- **A crossing** of two strands of charge `1`, and one of the other sign. -/
theorem val_crossing (e : Bool) : ∃ h h', (couponBraidHom (S := lines) (d := 1)
    (V := fun _ : Unit => ⟨(1, .ofAdd 1)⟩) (fun _ => rfl) (inputs := Fin.elim0)
    (outputs := Fin.elim0) (fun c : Fin 0 => c.elim0) (n := 2) [(0, e)]
    [.inr (1, ()), .inr (1, ())] (fun _ => (1, ())) h h').1 = bif e then 2 else 1 / 2 := by
  refine ⟨by decide, by revert e; decide,
    (val_couponBraidHom (1 : Unit → S₃) 1 _ _ _ _ _ _).trans ?_⟩
  cases e
  · change 2 ^ (-1 : ℤ) * 1 = (1 / 2 : ℚ)
    norm_num
  · change 2 ^ (1 : ℤ) * 1 = (2 : ℚ)
    norm_num

/-- **A coupon under a braid** on three strands, of the charges `1`, `0` and `1`, of which the first
winds round the last. -/
theorem val_three_strands (f : rowObj lines (charged 1 ![1, 0, 1]) [(1, 0), (1, 2), (1, 1)] ⟶
      rowObj lines (charged 1 ![1, 0, 1]) [(1, 0), (1, 1), (1, 2)]) :
    HasValue 1 ![1, 0, 1] (fun _ : Fin 1 => f) (n := 3) [(0, true), (0, true), (1, true)] [.inl 0]
      ![(1, 0), (1, 2), (1, 1)] (4 * f.1) := by
  refine ⟨by decide, by decide, (val_couponBraidHom _ _ _ _ _ _ _ _).trans ?_⟩
  change (2 : ℚ) ^ (2 : ℤ) * (f.1 * 1) = _
  norm_num

/-- **Two coupons beside each other**, listed from left to right, and a strand that passes between
them.  A crossing of the first two strands joins the ends of the first coupon. -/
theorem val_two_coupons (f : ∀ c : Fin 2,
      rowObj lines (charged 1 1) (![[(1, (1 : Fin 4)), (1, 0)], [(1, 3)]] c) ⟶
        rowObj lines (charged 1 1) (![[(1, 0), (1, 1)], [(1, 3)]] c)) :
    HasValue 1 1 f (n := 4) [(0, true)] [.inl 0, .inr (1, 2), .inl 1]
      ![(1, 1), (1, 0), (1, 2), (1, 3)] (2 * ((f 0).1 * (f 1).1)) := by
  refine ⟨by decide, by decide, (val_couponBraidHom _ _ _ _ _ _ _ _).trans ?_⟩
  change (2 : ℚ) ^ (1 : ℤ) * ((f 0).1 * ((f 1).1 * 1)) = _
  norm_num

/-- **A coupon on a trefoil** whose arcs have transpositions as degrees: a strand that passes under
another one is moved by the degree of that one. -/
theorem val_trefoil (f : rowObj lines (charged (fun _ => swap 0 1) 1) [(swap 0 1, ())] ⟶
      rowObj lines (charged (fun _ => swap 0 1) 1) [(1, ())]) :
    HasValue (fun _ => swap 0 1) 1 (fun _ : Fin 1 => f) (n := 2)
      [(0, true), (0, true), (0, true)] [.inl 0, .inr (swap 0 2, ())]
      ![(swap 0 1, ()), (swap 0 2, ())] (8 * f.1) := by
  refine ⟨by decide +kernel, by decide +kernel, (val_couponBraidHom _ _ _ _ _ _ _ _).trans ?_⟩
  change (2 : ℚ) ^ (3 : ℤ) * (f.1 * 1) = _
  norm_num

end Lines

end

end FurtherTheory.GraphHQFT.CouponBraidSanity
