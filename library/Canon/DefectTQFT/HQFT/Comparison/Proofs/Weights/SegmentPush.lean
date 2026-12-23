/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.SegsKernel
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CellPush

/-!
# A segment pushed to a private bottom vertex

Cell by cell, the vector of a segment with the object of the side `z` on the right, pushed through
all slits, is a combination of the vectors of segments at the new vertex, and conversely.

## Main definitions

* `FieldTheoryResults.CouponWeights.segPush`, `FieldTheoryResults.CouponWeights.segPull`: the coefficients.
* `FieldTheoryResults.CouponWeights.IsPushCovered`, `FieldTheoryResults.CouponWeights.IsPullCovered`: the degrees of
  the new sides are covered.

## Main results

* `FieldTheoryResults.CouponWeights.cellsVector_push`, `FieldTheoryResults.CouponWeights.cellsVector_pull`: the two
  relations.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat TensorNetwork
  TensorCat.Grading.GCentre StateSum FieldTheoryResults.CouponRows

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponWeights

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {G : Type w} [Group G] [DecidableEq G]
  {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)]
  {J : Type*} [Fintype J] [DecidableEq J] (S S' : J → C) (D : ∀ j, TraceDual tr (S j) (S' j))
  (deg : J → G) {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))

section Weights

variable (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

/-- **The coefficients of a segment pushed to the new vertex**: the products of those of its cells,
summed over the states between them, from the left sides `j` and `i`. -/
def segPush (z : J) : List (G × J × J) → J → J → I₀ → List (Cell J I₀) → List (Cell J I₀) → I₀ → k
  | [], _, _, a, [], [], a' => if a' = a then 1 else 0
  | t :: ts, i, j, a, y :: l, y' :: l', a' => ∑ m,
      cellPush S deg B B' hB z i j t.2.2 a y y' m * segPush z ts y'.side y.side m l l' a'
  | _, _, _, _, _, _, _ => 0

/-- **The coefficients of a segment pulled back to the bottom**, its right side `p`. -/
def segPull (z p : J) :
    List (G × J × J) → J → List (Cell J I₀) → I₀ → J → I₀ → List (Cell J I₀) → k
  | [], _, [], a', j, a, [] => if j = p ∧ a = a' then 1 else 0
  | t :: ts, i, y' :: l', a', j, a, y :: l => ∑ m,
      segPull z p ts y'.side l' a' y.side m l * cellPull S deg B B' hB z i y.side t.2.2 y' m j a y
  | _, _, _, _, _, _, _ => 0

end Weights

variable {S} in
variable (γ) in
/-- The degrees of the sides of the pushed cells are covered. -/
def IsPushCovered (z : J) (l : List (Cell J I₀)) : Prop :=
  ∀ y ∈ l, StateSum.Graded.Covers γ deg S (deg y.downLeft * deg z) ∧
    StateSum.Graded.Covers γ deg S (deg y.cut * deg z) ∧
    StateSum.Graded.Covers γ deg S (deg y.side * deg z)

variable {S} in
variable (γ) in
/-- The degrees of the sides of the pulled cells are covered. -/
def IsPullCovered (z : J) : List (G × J × J) → List (Cell J I₀) → Prop
  | t :: ts, y :: l => (StateSum.Graded.Covers γ deg S (deg z * (deg y.cut)⁻¹) ∧
      StateSum.Graded.Covers γ deg S ((deg t.2.2)⁻¹ * (deg y.cut * (deg z)⁻¹)) ∧
      StateSum.Graded.Covers γ deg S
        (deg y.upLeft * ((deg t.2.2)⁻¹ * (deg y.cut * (deg z)⁻¹)))) ∧ IsPullCovered z ts l
  | _, _ => True

variable {S S' deg B B'} (hS : ∀ j, γ.component (deg j) (S j))
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hL : StateSum.Graded.IsLabelFamily k γ deg S)
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

omit [MonoidalPreadditive C] [MonoidalLinear k C] [DecidableEq G] [PivotalCategoryB C] [Fintype J]
  [DecidableEq J] in
/-- The push through the first slit and the rest. -/
theorem cons_pushCuts (t : G × J × J) (ts : List (G × J × J)) (z : J) {V X : C} {q : J}
    (c : V ⟶ S q ⊗ cutObj S S' R t) (r : S q ⟶ slotsObj S S' R ts X) :
    (c ≫ r ▷ cutObj S S' R t) ▷ S z ≫ pushCuts S S' D hR hS z (t :: ts) X =
      c ▷ S z ≫ (α_ _ _ _).hom ≫ S q ◁ pushCut S S' D hR hS t z ≫ (α_ _ _ _).inv ≫
        (r ▷ S z ≫ pushCuts S S' D hR hS z ts X) ▷ cutObj S S' R (shiftSlit deg z t) := by
  have key : ∀ {V Q T T' Z O O' : C} (c : V ⟶ Q ⊗ T) (r : Q ⟶ O) (p : T ⊗ Z ⟶ Z ⊗ T')
      (P : O ⊗ Z ⟶ O'), (c ≫ r ▷ T) ▷ Z ≫ (α_ O T Z).hom ≫ O ◁ p ≫ (α_ O Z T').inv ≫ P ▷ T' =
        c ▷ Z ≫ (α_ Q T Z).hom ≫ Q ◁ p ≫ (α_ Q Z T').inv ≫ (r ▷ Z ≫ P) ▷ T' := fun c r p P => by
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc]
  exact key c r _ _

include hcyc hsep hL hB

omit [PivotalCategoryB C] in
/-- **A segment pushed to the new vertex.** -/
theorem cellsVector_push (z : J) {X : C} (e : ∀ u, S u ⟶ X) :
    ∀ (ts : List (G × J × J)) (i j : J) (a : I₀), ∀ l ∈ cellLists J I₀ ts.length,
    IsPushCovered γ deg (S := S) z l →
    vec012 S S' D B B' j i z a ≫ cellsVector S S' D B B' hR hS ts j l e ▷ S z ≫
        pushCuts S S' D hR hS z ts X =
      ∑ l' ∈ cellLists J I₀ ts.length, ∑ a', segPush S deg B B' hB z ts i j a l l' a' •
        cellsVector S S' D B B' hR hS (ts.map (shiftSlit deg z)) i l'
          (fun u => vec012 S S' D B B' (endSide j l) u z a' ≫ e (endSide j l) ▷ S z)
  | [], i, j, a, l, hl, _ => by
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (length_of_mem_cellLists hl)
    rw [show ([] : List (G × J × J)).length = 0 from rfl, sum_cellLists_zero,
      Finset.sum_eq_single a (fun b _ hb => by simp [segPush, hb]) (by simp)]
    simp only [cellsVector, pushCuts, segPush, endSide, if_true, one_smul]
    erw [Category.comp_id]
    rfl
  | t :: ts, i, j, a, [], hl, _ => absurd (length_of_mem_cellLists hl) (by simp)
  | t :: ts, i, j, a, y :: l, hl, hy => by
    have hl' : l ∈ cellLists J I₀ ts.length :=
      mem_cellLists_of_length (Nat.succ.inj (length_of_mem_cellLists hl))
    have ih := fun i m => cellsVector_push z e ts i y.side m l hl'
      (fun x hx => hy x (List.mem_cons_of_mem y hx))
    obtain ⟨h₁, h₂, h₃⟩ := hy y List.mem_cons_self
    have hcell := cellVector_push hR D hS hcyc hsep hL hB z i j a t y h₁ h₂ h₃
    have h₀ : vec012 S S' D B B' j i z a ≫
          cellsVector S S' D B B' hR hS (t :: ts) j (y :: l) e ▷ S z ≫
          pushCuts S S' D hR hS z (t :: ts) X =
        (vec012 S S' D B B' j i z a ≫ cellVector S S' D B B' hR hS t j y ▷ S z ≫
            (α_ _ _ _).hom ≫ S y.side ◁ pushCut S S' D hR hS t z ≫ (α_ _ _ _).inv) ≫
          (cellsVector S S' D B B' hR hS ts y.side l e ▷ S z ≫ pushCuts S S' D hR hS z ts X) ▷
            cutObj S S' R (shiftSlit deg z t) := by
      rw [cellsVector]
      exact (congrArg (_ ≫ ·) (cons_pushCuts hR D hS t ts z _ _)).trans
        (by simp only [Category.assoc]; rfl)
    refine h₀.trans ((show _ = ∑ y', ∑ m, ∑ l' ∈ cellLists J I₀ ts.length, ∑ a',
          (cellPush S deg B B' hB z i j t.2.2 a y y' m *
            segPush S deg B B' hB z ts y'.side y.side m l l' a') •
          (cellVector S S' D B B' hR hS (shiftSlit deg z t) i y' ≫
            cellsVector S S' D B B' hR hS (ts.map (shiftSlit deg z)) y'.side l'
              (fun u => vec012 S S' D B B' (endSide y.side l) u z a' ≫
                e (endSide y.side l) ▷ S z) ▷
              cutObj S S' R (shiftSlit deg z t)) by
          rw [hcell]
          simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, ← comp_whiskerRight,
            ih, CategoryTheory.sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
            Preadditive.comp_sum, Linear.comp_smul, Finset.smul_sum, smul_smul]).trans ?_)
    rw [show (t :: ts).length = ts.length + 1 from rfl, sum_cellLists_succ]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [segPush, Finset.sum_smul]
    rfl

variable (hinv : ∀ g, StateSum.Graded.Covers γ deg S (deg g)⁻¹)

include hinv

/-- **A segment pulled back to the bottom**, in front of a morphism at its right side `p`. -/
theorem cellsVector_pull (z p : J) {X : C} (e : ∀ u, S u ⟶ X) :
    ∀ (ts : List (G × J × J)) (i : J) (a' : I₀), ∀ l' ∈ cellLists J I₀ ts.length,
    IsPullCovered γ deg (S := S) z ts l' →
    cellsVector S S' D B B' hR hS (ts.map (shiftSlit deg z)) i l'
        (fun u => vec012 S S' D B B' p u z a' ≫ e p ▷ S z) =
      ∑ j, ∑ a, ∑ l ∈ cellLists J I₀ ts.length, segPull S deg B B' hB z p ts i l' a' j a l •
        (vec012 S S' D B B' j i z a ≫ cellsVector S S' D B B' hR hS ts j l e ▷ S z ≫
          pushCuts S S' D hR hS z ts X)
  | [], i, a', l', hl, _ => by
    obtain rfl : l' = [] := List.length_eq_zero_iff.1 (length_of_mem_cellLists hl)
    simp only [show ([] : List (G × J × J)).length = 0 from rfl, sum_cellLists_zero]
    rw [Finset.sum_eq_single p (fun j _ hj => by simp [segPull, hj]) (by simp),
      Finset.sum_eq_single a' (fun a _ ha => by simp [segPull, ha]) (by simp)]
    simp only [segPull, and_self, if_true, one_smul, cellsVector, pushCuts]
    erw [Category.comp_id]
    rfl
  | t :: ts, i, a', [], hl, _ => absurd (length_of_mem_cellLists hl) (by simp)
  | t :: ts, i, a', y' :: l', hl, ⟨⟨h₁, h₂, h₃⟩, hy⟩ => by
    have hl' : l' ∈ cellLists J I₀ ts.length :=
      mem_cellLists_of_length (Nat.succ.inj (length_of_mem_cellLists hl))
    have ih := cellsVector_pull z p e ts y'.side a' l' hl' hy
    change cellVector S S' D B B' hR hS (shiftSlit deg z t) i y' ≫
      cellsVector S S' D B B' hR hS (ts.map (shiftSlit deg z)) y'.side l'
        (fun u => vec012 S S' D B B' p u z a' ≫ e p ▷ S z) ▷
          cutObj S S' R (shiftSlit deg z t) = _
    rw [ih]
    simp only [CategoryTheory.sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.comp_sum, Linear.comp_smul]
    have hcell := fun (q : J) (b : I₀) (xs : List (Cell J I₀)) =>
      cellVector_pull hR D hS hcyc hsep hL hB hinv z i q b t y' h₁ h₂ h₃
        (fun u => cellsVector S S' D B B' hR hS ts u xs e ▷ S z ≫
          pushCuts S S' D hR hS z ts X)
    refine (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun xs _ => congrArg (_ • ·) (hcell q b xs)).trans ?_
    have hcons : ∀ (y : Cell J I₀) (xs : List (Cell J I₀)) (j : J) (a : I₀),
        vec012 S S' D B B' j i z a ≫ cellVector S S' D B B' hR hS t j y ▷ S z ≫
          (α_ _ _ _).hom ≫ S y.side ◁ pushCut S S' D hR hS t z ≫ (α_ _ _ _).inv ≫
            (cellsVector S S' D B B' hR hS ts y.side xs e ▷ S z ≫
              pushCuts S S' D hR hS z ts X) ▷ cutObj S S' R (shiftSlit deg z t) =
          vec012 S S' D B B' j i z a ≫
            cellsVector S S' D B B' hR hS (t :: ts) j (y :: xs) e ▷ S z ≫
              pushCuts S S' D hR hS z (t :: ts) X := fun y xs j a =>
      congrArg (_ ≫ ·) (cons_pushCuts hR D hS t ts z _ _).symm
    simp only [Finset.smul_sum, hcons]
    calc _ = ∑ j, ∑ a, ∑ y : Cell J I₀, ∑ xs ∈ cellLists J I₀ ts.length, ∑ q, ∑ b,
          (segPull S deg B B' hB z p ts y'.side l' a' q b xs *
            cellPull S deg B B' hB z i q t.2.2 y' b j a y) •
          (vec012 S S' D B B' j i z a ≫
            cellsVector S S' D B B' hR hS (t :: ts) j (y :: xs) e ▷ S z ≫
              pushCuts S S' D hR hS z (t :: ts) X) := by
          simp only [← Finset.sum_product']
          exact Finset.sum_nbij'
            (fun x => (x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2, x.2.2.1, x.1, x.2.1))
            (fun x => (x.2.2.2.2.1, x.2.2.2.2.2, x.2.2.2.1, x.1, x.2.1, x.2.2.1))
            (fun x hx => by simpa using hx) (fun x hx => by simpa using hx) (fun _ _ => rfl)
                (fun _ _ => rfl)
            fun _ _ => smul_smul _ _ _
      _ = _ := ?_
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    rw [show (t :: ts).length = ts.length + 1 from rfl, sum_cellLists_succ]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun xs _ => ?_
    rw [Finset.sum_eq_single y.side (fun q _ hq => by
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [cellPull, if_neg fun h => hq h.2.2.2.1.symm, mul_zero, zero_smul]) (by simp)]
    simp only [segPull, Finset.sum_smul]

end FieldTheoryResults.CouponWeights

end
