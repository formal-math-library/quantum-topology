/-
Tests of the coloured G-graphs that are closed braids with coupons.
-/
import Canon.DefectTQFT.HQFT.SurgeryInvariant.Sanity
import Canon.FurtherTheory.GraphHQFT.ClosedBraid
import Canon.FurtherTheory.GraphHQFT.GraphDiagram.Sanity
import Canon.Lemmas.FurtherTheory.GraphHQFT.ClosedBraid
import Canon.Lemmas.FurtherTheory.GraphHQFT.Regauge
import Canon.FieldTheoryResults.SurgeryHQFT.CouponBraid.Sanity

/-!
# Tests for closed braids with coupons

* Any crossed category: the degree of a row of strands, and the number of coupons.
* The invariant in `k` of a closed braid with coupons is the trace of its braidings and of the moved
  colours of its coupons.  A coupon whose ends are joined gives the trace of its colour, a closed
  strand gives the dimension of its colour, and a closed braid without coupons gives the invariant
  of its coloured closure.
* The invariant does not depend on the chosen tracks, and only on the isomorphism classes of the
  objects.
* Graphs coloured by lines: the value of every closed braid of strands with charges.  An unknot with
  a curl, a trefoil with a coupon, two coupons beside each other, three strands of different
  charges, and strands that do not close up.
-/

namespace FurtherTheory.GraphHQFT.ClosedBraidSanity

open CategoryTheory MonoidalCategory TensorCat DefectTQFT CrossedRibbon GraphDiagramSanity
open DefectTQFT.SurgeryInvariantSanity (length_wordRow)
open Equiv (swap)
open ReshetikhinTuraev (Component)
open FieldTheoryResults.SurgeryHQFT (moveLabel couponBraidTrace)
open FieldTheoryResults.SurgeryHQFT.CouponBraidSanity (couponBraidTrace_single couponBraidTrace_strands
  layerHom_strands)

universe w w' v u

noncomputable section

/-! ### Any crossed category -/

section General

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C} {ι : Type}
  {d : ι → G} {V : ι → C} (hV : ∀ a, S.grading.component (d a) (V a))

/-- The degree of a row of strands is the product of the degrees of the strands. -/
theorem rowDegree_strandRow : ∀ r : List (G × ι),
    rowDegree (strandRow hV r) = (r.map (strandDegree d)).prod
  | [] => rfl
  | a :: r => (congrArg (strandDegree d a * ·) (rowDegree_strandRow r)).trans List.prod_cons.symm

variable [RightRigidCategory C]

/-- There are no coupons in a crossing of the first two strands. -/
theorem numCoupons_swapDiagram : ∀ (e : Bool) (r : List (G × ι)),
    (swapDiagram hV e r).numCoupons = 0
  | true, _ :: _ :: _ | false, _ :: _ :: _ | true, [] | true, [_] | false, [] | false, [_] => rfl

/-- There are no coupons in a crossing. -/
theorem numCoupons_crossDiagram (e : Bool) : ∀ (i : ℕ) (r : List (G × ι)),
    (crossDiagram hV i e r).numCoupons = 0
  | 0, r => numCoupons_swapDiagram hV e r
  | i + 1, _ :: r => (zero_add _).trans (numCoupons_crossDiagram e i r)
  | _ + 1, [] => rfl

/-- There are no coupons in the braid. -/
theorem numCoupons_wordDiagram {n : ℕ} (r : List (G × ι)) : ∀ w : List (Fin (n - 1) × Bool),
    (wordDiagram hV w r).numCoupons = 0
  | [] => rfl
  | x :: w => congrArg₂ (· + ·) (numCoupons_wordDiagram r w) (numCoupons_crossDiagram hV x.2 x.1 _)

variable {m : ℕ} {inputs outputs : Fin m → List (G × ι)}
  (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c)) (shift : Fin m → G)

/-- The number of coupons on the page. -/
theorem numCoupons_pageDiagram : ∀ page : List (Fin m ⊕ (G × ι)),
    (pageDiagram hV f shift page).numCoupons = (page.filterMap Sum.getLeft?).length
  | [] => rfl
  | .inl c :: r => by
    have h := numCoupons_pageDiagram r
    simp only [pageDiagram, GraphDiagram.numCoupons, GraphDiagram.numCoupons_conj, couponDiagram, h]
    simp [add_comm]
  | .inr a :: r => (zero_add _).trans (numCoupons_pageDiagram r)

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (page : List (Fin m ⊕ (G × ι)))
  (h : wordRow d w (pageRow outputs shift page) = pageRow inputs shift page)

/-- The coupons of the graph are those on the page. -/
theorem numCoupons_closedBraid :
    (closedBraid hV f shift w page h).numCoupons = (page.filterMap Sum.getLeft?).length := by
  simp [closedBraid, GraphDiagram.closure, GraphDiagram.numCoupons, numCoupons_wordDiagram,
    numCoupons_pageDiagram, GraphDiagram.id]

variable [PivotalCategoryB C]

/-- The invariant in `k` of a closed graph. -/
abbrev scalar (D : GraphDiagram S .unit .unit) : k :=
  endScalar k D.eval

/-- **The trace formula.**  The invariant of a closed braid with coupons is the trace of the
braidings, followed by the colours of the coupons, moved by the elements of their detours. -/
theorem scalar_closedBraid : scalar (closedBraid hV f shift w page h) =
    couponBraidTrace S V inputs outputs shift f d hV w page
      (by rw [layerBottom_eq, layerTop_eq, h]) :=
  endScalar_closedBraid hV f shift w page h

/-- A coupon whose ends are joined gives the trace of its colour, moved by the element of the detour
to its track. -/
theorem scalar_coupon (r : List (G × ι)) (g : G) (f : rowObj S V r ⟶ rowObj S V r) :
    scalar (closedBraid hV (fun _ : Fin 1 => f) (fun _ => g) (n := n) [] [.inl 0] rfl) =
      PivotalCategoryB.scalarTrace k ((S.action.F g).map f) :=
  (scalar_closedBraid hV _ _ _ _ _).trans
    (couponBraidTrace_single S V d hV r g f rfl)

/-- A closed strand gives the dimension of its colour. -/
theorem scalar_strand (g : G) (i : ι) :
    scalar (closedBraid hV (fun c : Fin 0 => c.elim0) Fin.elim0 (inputs := Fin.elim0)
      (outputs := Fin.elim0) (n := n) [] [.inr (g, i)] rfl) =
        PivotalCategoryB.scalarDim k ((S.action.F g).obj (V i)) :=
  (scalar_closedBraid hV _ _ _ _ _).trans <|
    (congrArg (PivotalCategoryB.scalarTrace k) ((Category.id_comp _).trans
      ((Category.id_comp _).trans
        (layerHom_strands S V Fin.elim0 Fin.elim0 Fin.elim0 (fun c => c.elim0) [(g, i)])))).trans <|
      (PivotalCategoryB.scalarDim_eq_scalarTrace_id k _).symm.trans
        (PivotalCategoryB.scalarDim_eq_of_iso k (ρ_ _))

/-- **Links.**  Without coupons it is the invariant of the coloured closed braid, with the colours
`U` of its components along the chosen tracks and detours `t` to the slots. -/
theorem scalar_link (t : Fin n → G) (d : Component w → G) (U : Component w → C)
    (hU : ∀ c, S.grading.component (d c) (U c)) (ht : wordRow d w (slotRow w t) = slotRow w t)
    (h : wordRow d w (pageRow Fin.elim0 Fin.elim0 ((slotRow w t).map .inr)) =
      pageRow Fin.elim0 Fin.elim0 ((slotRow w t).map .inr)) :
    scalar (closedBraid hU (fun c : Fin 0 => c.elim0) Fin.elim0 w ((slotRow w t).map .inr) h) =
      colouredBraidTrace S w t d U hU ht :=
  (scalar_closedBraid hU _ _ _ _ h).trans
    (couponBraidTrace_strands S w t d U hU _ _ _ _ ht _)

/-- **Other tracks.**  If the track of each arc `a` is replaced by one that differs by a detour of
element `b a`, if the colours are moved by these elements and replaced by isomorphic ones, and if
labels and coupons change accordingly, then the invariant stays the same. -/
theorem scalar_tracks {b : ι → G} {d' : ι → G} (hd : ∀ a, d' a = b a * d a * (b a)⁻¹) {V' : ι → C}
    (hV' : ∀ a, S.grading.component (d' a) (V' a)) (κ : ∀ a, V' a ≅ (S.action.F (b a)).obj (V a))
    {inputs' outputs' : Fin m → List (G × ι)} {shift' : Fin m → G}
    (hin : ∀ c, (inputs' c).map (moveLabel (shift' c)) =
      ((inputs c).map (moveLabel (shift c))).map (gaugeLabel b))
    (hout : ∀ c, (outputs' c).map (moveLabel (shift' c)) =
      ((outputs c).map (moveLabel (shift c))).map (gaugeLabel b))
    (f' : ∀ c, rowObj S V' (inputs' c) ⟶ rowObj S V' (outputs' c))
    (hf : ∀ c, movedHom S V' (shift' c) (f' c) ≫ (gaugeRowIsoOf S κ (hout c)).hom =
      (gaugeRowIsoOf S κ (hin c)).hom ≫ movedHom S V (shift c) (f c))
    (h' : wordRow d' w (pageRow outputs' shift' (page.map (Sum.map id (gaugeLabel b)))) =
      pageRow inputs' shift' (page.map (Sum.map id (gaugeLabel b)))) :
    scalar (closedBraid hV' f' shift' w (page.map (Sum.map id (gaugeLabel b))) h') =
      scalar (closedBraid hV f shift w page h) := by
  rw [scalar_closedBraid, scalar_closedBraid]
  exact couponBraidTrace_gauge S κ hd hV hV' hin hout f f' hf w page _ _

end General

/-! ### Graphs coloured by lines -/

section Lines

attribute [local instance] chargePivotal

/-- Parallel strands have the value `1`, whatever the bracketing of their ends. -/
theorem val_strands {X Y : Row lines} (s : X ⟶ Y) : ((rowFunctor lines).map s).1 = 1 := by
  induction s using FreeMonoidalCategory.Hom.inductionOn with
  | id X => rfl
  | α_hom X Y Z => rfl
  | α_inv X Y Z => rfl
  | l_hom X => rfl
  | l_inv X => rfl
  | ρ_hom X => rfl
  | ρ_inv X => rfl
  | comp s t hs ht => rw [Functor.map_comp, PointedSkel.comp_val, hs, ht, one_mul]
  | whiskerLeft X s hs =>
    exact (congrArg Subtype.val (rowFunctor_map_whiskerLeft X s)).trans
      ((PointedSkel.whiskerLeft_val _ _).trans hs)
  | whiskerRight s Z hs =>
    exact (congrArg Subtype.val (rowFunctor_map_whiskerRight s Z)).trans
      ((PointedSkel.whiskerRight_val _ _).trans hs)

variable {ι : Type} (a : ι → S₃) (z : ι → ℤ)

/-- Lines of given degrees and charges. -/
def charged (i : ι) : PointedSkel ℚ (S₃ × Multiplicative ℤ) :=
  ⟨(a i, .ofAdd (z i))⟩

/-- The exponent of a braid word on a row of strands: two strands of the charges `y` and `z` that
cross count `y * z`, or its negative. -/
def exponent {n : ℕ} (w : List (Fin (n - 1) × Bool)) (r : List (S₃ × ι)) : ℤ :=
  w.rec 0 fun x w s => s + (bif x.2 then 1 else -1) *
    ((((wordRow a w r).drop x.1).take 2).map fun p => z p.2).prod

/-- The value of a letter of a braid word. -/
theorem val_crossDiagram (e : Bool) : ∀ (i : ℕ) (r : List (S₃ × ι)), i + 1 < r.length →
    (crossDiagram (S := lines) (V := charged a z) (fun _ => rfl) i e r).eval.1 =
      2 ^ ((bif e then 1 else -1) * (((r.drop i).take 2).map fun p => z p.2).prod)
  | 0, p :: q :: r, _ => by
    cases e
    · have h := GraphDiagram.eval_crossingInv_val _ _ _ _ _ _ _ _ _ _ _
        (moveRow_strand (S := lines) (V := charged a z) (fun _ => rfl) p q)
      refine (congrArg (fun x : ℚ => 1 * (x * 1 * 1)) h).trans ?_
      change (1 : ℚ) * (((Units.mk0 (2 : ℚ) two_ne_zero ^ (z q.2 * z p.2))⁻¹ : ℚˣ) * 1 * 1 : ℚ) = _
      simp [mul_comm]
    · have h := GraphDiagram.eval_crossing_val _ _ _ _ _ _ _ _
        (strand (S := lines) (V := charged a z) (fun _ => rfl) p)
        (strand (S := lines) (V := charged a z) (fun _ => rfl) q) _ rfl
      refine (congrArg (fun x : ℚ => 1 * (x * 1 * 1)) h).trans ?_
      change (1 : ℚ) * ((Units.mk0 (2 : ℚ) two_ne_zero ^ (z p.2 * z q.2) : ℚˣ) * 1 * 1 : ℚ) = _
      simp
  | i + 1, p :: r, h => (one_mul _).trans (val_crossDiagram e i r (Nat.lt_of_succ_lt_succ h))

/-- The value of a braid word. -/
theorem val_wordDiagram (r : List (S₃ × ι)) {n : ℕ} (hr : r.length = n) :
    ∀ w : List (Fin (n - 1) × Bool),
      (wordDiagram (S := lines) (V := charged a z) (fun _ => rfl) w r).eval.1 = 2 ^ exponent a z w r
  | [] => rfl
  | x :: w => by
    have h := val_crossDiagram a z x.2 x.1 (wordRow a w r) (by
      rw [length_wordRow]
      omega)
    exact (congrArg₂ (· * ·) (val_wordDiagram r hr w) h).trans (zpow_add₀ two_ne_zero _ _).symm

variable {m : ℕ} {inputs outputs : Fin m → List (S₃ × ι)}
  (f : ∀ c, rowObj lines (charged a z) (inputs c) ⟶ rowObj lines (charged a z) (outputs c))
  (shift : Fin m → S₃)

/-- The value of the page. -/
theorem val_pageDiagram : ∀ page : List (Fin m ⊕ (S₃ × ι)),
    (pageDiagram (S := lines) (V := charged a z) (fun _ => rfl) f shift page).eval.1 =
      ((page.filterMap Sum.getLeft?).map fun c => (f c).1).prod
  | [] => rfl
  | .inl c :: r => by
    have h : ((couponDiagram (S := lines) (V := charged a z) (fun _ => rfl) f c).conj
        (shift c)).eval.1 = (f c).1 :=
      (val_conj (shift c) _).trans ((congrArg₂ (· * ·) (PointedSkel.eqToHom_val _)
        (congrArg ((f c).1 * ·) (PointedSkel.eqToHom_val _))).trans (by simp))
    exact (congrArg₂ (· * ·) (val_strands _) (congrArg₂ (· * ·) (congrArg₂ (· * ·) h
      (val_pageDiagram r)) (val_strands _))).trans (by simp)
  | .inr x :: r => (one_mul _).trans (val_pageDiagram r)

/-- The charge of a row of strands is the sum of their charges. -/
theorem charge_strandRow : ∀ r : List (S₃ × ι),
    ((rowFunctor lines).obj (strandRow (V := charged a z) (fun _ => rfl) r)).as.2 =
      .ofAdd (r.map fun p => z p.2).sum
  | [] => rfl
  | x :: r => (congrArg (Multiplicative.ofAdd (z x.2) * ·) (charge_strandRow r)).trans
    (congrArg Multiplicative.ofAdd List.sum_cons.symm)

/-- **The value of a closed braid** of strands with charges: each crossing of strands of the charges
`y` and `z` gives `2 ^ (y * z)` or its inverse, each closed strand `(-1) ^ z`, and each coupon its
colour. -/
theorem val_closedBraid {n : ℕ} (w : List (Fin (n - 1) × Bool)) (page : List (Fin m ⊕ (S₃ × ι)))
    (h : wordRow a w (pageRow outputs shift page) = pageRow inputs shift page)
    (hn : (pageRow outputs shift page).length = n) :
    (closedBraid (S := lines) (V := charged a z) (fun _ => rfl) f shift w page h).eval.1 =
      (-1) ^ ((pageRow outputs shift page).map fun p => z p.2).sum *
        (2 ^ exponent a z w (pageRow outputs shift page) *
          ((page.filterMap Sum.getLeft?).map fun c => (f c).1).prod) := by
  refine (val_closure _ (charge_strandRow a z _)).trans (congrArg₂ (· * ·) rfl ?_)
  refine congrArg₂ (· * ·) (val_wordDiagram a z _ hn w) ?_
  exact (congrArg₂ (· * ·) (val_strands _) (val_pageDiagram a z f shift page)).trans (one_mul _)

/-! #### Examples -/

/-- **An unknot with a positive curl**, drawn with two strands. -/
theorem val_unknot : ∃ h, (closedBraid (S := lines) (d := 1) (V := charged (1 : Unit → S₃) 1)
    (fun _ => rfl) (inputs := Fin.elim0) (outputs := Fin.elim0) (fun c : Fin 0 => c.elim0) Fin.elim0
    (n := 2) [(0, true)] [.inr (1, ()), .inr (1, ())] h).eval.1 = 2 := by
  refine ⟨by decide, (val_closedBraid _ _ _ _ _ _ _ rfl).trans ?_⟩
  change (-1 : ℚ) ^ (2 : ℤ) * (2 ^ (1 : ℤ) * 1) = _
  norm_num

/-- **A trefoil with a coupon** on its arc, drawn with two strands.  The coupon has a track from
which the one towards the viewer differs by a detour of element `(0 1)`. -/
theorem val_trefoil (f : rowObj lines (charged (fun _ => swap 0 1) 1) [(1, ())] ⟶
      rowObj lines (charged (fun _ => swap 0 1) 1) [(swap 0 1, ())]) :
    ∃ h, (closedBraid (S := lines) (d := fun _ => swap 0 1) (V := charged (fun _ => swap 0 1) 1)
      (fun _ => rfl) (fun _ : Fin 1 => f) (fun _ => swap 0 1) (n := 2)
      [(0, true), (0, true), (0, true)] [.inl 0, .inr (swap 0 2, ())] h).eval.1 = 8 * f.1 := by
  refine ⟨by decide +kernel, (val_closedBraid _ _ _ _ _ _ _ rfl).trans ?_⟩
  change (-1 : ℚ) ^ (2 : ℤ) * (2 ^ (3 : ℤ) * (f.1 * 1)) = _
  norm_num

/-- **Two coupons on an unknot** with a curl.  The detour for the first coupon has order `3`. -/
theorem val_curl (f : ∀ c : Fin 2,
      rowObj lines (charged (fun _ => swap 0 1) 1) (![[(cycle⁻¹ * swap 0 1, 1)], [(1, 0)]] c) ⟶
        rowObj lines (charged (fun _ => swap 0 1) 1) (![[(cycle⁻¹, (0 : Fin 2))], [(1, 1)]] c)) :
    ∃ h, (closedBraid (S := lines) (d := fun _ => swap 0 1) (V := charged (fun _ => swap 0 1) 1)
      (fun _ => rfl) f ![cycle, 1] (n := 2) [(0, true)] [.inl 0, .inl 1] h).eval.1 =
        2 * ((f 0).1 * (f 1).1) := by
  have h : wordRow (fun _ : Fin 2 => swap 0 1) (n := 2) [(0, true)]
      (pageRow ![[(cycle⁻¹, 0)], [(1, 1)]] ![cycle, 1] [.inl 0, .inl 1]) =
    pageRow ![[(cycle⁻¹ * swap 0 1, 1)], [(1, 0)]] ![cycle, 1] [.inl 0, .inl 1] := by
      decide +kernel
  refine ⟨h, (val_closedBraid _ _ _ _ _ _ h rfl).trans ?_⟩
  change (-1 : ℚ) ^ (2 : ℤ) * (2 ^ (1 : ℤ) * ((f 0).1 * ((f 1).1 * 1))) = _
  norm_num

/-- **Two coupons beside each other**, with two strands each: a crossing of the first two strands
joins the ends of the first coupon. -/
theorem val_two_coupons (f : ∀ c : Fin 2,
      rowObj lines (charged 1 1) (![[(1, (1 : Fin 4)), (1, 0)], [(1, 2), (1, 3)]] c) ⟶
        rowObj lines (charged 1 1) (![[(1, 0), (1, 1)], [(1, 2), (1, 3)]] c)) :
    ∃ h, (closedBraid (S := lines) (d := 1) (V := charged 1 1) (fun _ => rfl) f 1 (n := 4)
      [(0, true)] [.inl 0, .inl 1] h).eval.1 = 2 * ((f 0).1 * (f 1).1) := by
  refine ⟨by decide, (val_closedBraid _ _ _ _ _ _ _ rfl).trans ?_⟩
  change (-1 : ℚ) ^ (4 : ℤ) * (2 ^ (1 : ℤ) * ((f 0).1 * ((f 1).1 * 1))) = _
  norm_num

/-- **A coupon on three strands**, of the charges `1`, `0` and `1`, of which the first winds round
the last. -/
theorem val_three_strands (f : rowObj lines (charged 1 ![1, 0, 1]) [(1, 0), (1, 2), (1, 1)] ⟶
      rowObj lines (charged 1 ![1, 0, 1]) [(1, 0), (1, 1), (1, 2)]) :
    ∃ h, (closedBraid (S := lines) (d := 1) (V := charged 1 ![1, 0, 1]) (fun _ => rfl)
      (inputs := fun _ => [(1, 0), (1, 2), (1, 1)]) (outputs := fun _ => [(1, 0), (1, 1), (1, 2)])
      (fun _ : Fin 1 => f) 1 (n := 3) [(0, true), (0, true), (1, true)] [.inl 0] h).eval.1 =
        4 * f.1 := by
  refine ⟨by decide, (val_closedBraid _ _ _ _ _ _ _ rfl).trans ?_⟩
  change (-1 : ℚ) ^ (2 : ℤ) * (2 ^ (2 : ℤ) * (f.1 * 1)) = _
  norm_num

/-- Strands whose degrees do not commute do not close up after one winding. -/
theorem not_exists_hopf (f) : ¬ ∃ h D, D = closedBraid (S := lines) (d := ![swap 0 1, swap 1 2])
    (V := charged ![swap 0 1, swap 1 2] 1) (fun _ => rfl) (inputs := Fin.elim0)
    (outputs := Fin.elim0) f Fin.elim0 (n := 2) [(0, true), (0, true)]
    [.inr (1, 0), .inr (1, 1)] h :=
  fun ⟨h, _⟩ => absurd h (by decide)

end Lines

end

end FurtherTheory.GraphHQFT.ClosedBraidSanity
