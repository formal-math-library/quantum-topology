/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.SegsKernel
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Weights.CellPushTop
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.LayerSegments

/-!
# A segment pushed to a private top vertex

Cell by cell, the object of the side `z` on the left of the vector of a segment, moved to its end,
gives a combination of the vectors of segments at the new top, and conversely.  The slits keep
their degrees.

## Main definitions

* `FieldTheoryResults.CouponWeights.frontSlots`: an object left of the slits, moved to their end.
* `FieldTheoryResults.CouponWeights.segPushTop`, `FieldTheoryResults.CouponWeights.segPullTop`: the coefficients.
* `FieldTheoryResults.CouponWeights.IsPushTopCovered`, `FieldTheoryResults.CouponWeights.IsPullTopCovered`: the degrees
  of the new sides are covered.

## Main results

* `FieldTheoryResults.CouponWeights.cellsVector_pushTop`, `FieldTheoryResults.CouponWeights.cellsVector_pullTop`: the
  two relations.
* `FieldTheoryResults.CouponWeights.frontSlots_slotsHom`: morphisms of the slits pass the moved object.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat TensorNetwork
  TensorCat.Grading.GCentre StateSum FieldTheoryResults.CouponRows FieldTheoryResults.SurgeryHQFT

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

section Front

variable (R) in
/-- An object on the left of the slits of a segment, moved to their end. -/
def frontSlots (Z : C) : ∀ (ts : List (G × J × J)) (X : C),
    Z ⊗ slotsObj S S' R ts X ⟶ slotsObj S S' R ts (Z ⊗ X)
  | [], X => 𝟙 (Z ⊗ X)
  | t :: ts, X => (α_ _ _ _).inv ≫ frontSlots Z ts X ▷ cutObj S S' R t

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [DecidableEq G] [Group G]
  [Fintype J] [DecidableEq J] in
/-- Moving to the end, beside the slits on the unit object. -/
theorem frontSlots_slotsObjIso (Z : C) : ∀ (ts : List (G × J × J)) (X : C),
    frontSlots R S S' Z ts X ≫ (slotsObjIso R S S' ts (Z ⊗ X)).hom =
      Z ◁ (slotsObjIso R S S' ts X).hom ≫ (α_ _ _ _).inv
  | [], X => by
    change 𝟙 (Z ⊗ X) ≫ (ρ_ _).inv = Z ◁ (ρ_ X).inv ≫ (α_ Z X (𝟙_ C)).inv
    simp
  | t :: ts, X => by
    have key : ∀ {O O' P T : C} (f : Z ⊗ O ⟶ O') (i : O ≅ X ⊗ P) (i' : O' ≅ (Z ⊗ X) ⊗ P),
        f ≫ i'.hom = Z ◁ i.hom ≫ (α_ _ _ _).inv →
          ((α_ Z O T).inv ≫ f ▷ T) ≫ (whiskerRightIso i' T ≪≫ α_ _ P T).hom =
            Z ◁ (whiskerRightIso i T ≪≫ α_ X P T).hom ≫ (α_ _ _ _).inv := by
      intro O O' P T f i i' h
      simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc, ← comp_whiskerRight_assoc, h]
      monoidal
    exact key _ _ _ (frontSlots_slotsObjIso Z ts X)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [DecidableEq G] [Group G]
  [Fintype J] [DecidableEq J] in
/-- Moving to the end is invertible. -/
theorem isIso_frontSlots (Z : C) (ts : List (G × J × J)) (X : C) :
    IsIso (frontSlots R S S' Z ts X) := by
  have h : frontSlots R S S' Z ts X =
      (whiskerLeftIso Z (slotsObjIso R S S' ts X) ≪≫ (α_ _ _ _).symm ≪≫
        (slotsObjIso R S S' ts (Z ⊗ X)).symm).hom := by
    simp [← reassoc_of% frontSlots_slotsObjIso S S' Z ts X]
  rw [h]
  infer_instance

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [DecidableEq G] [Group G]
  [Fintype J] [DecidableEq J] in
/-- **A morphism of the slits passes an object moved to their end.** -/
theorem frontSlots_slotsHom (Z : C) {ts us : List (G × J × J)}
    (m : slotsObj S S' R ts (𝟙_ C) ⟶ slotsObj S S' R us (𝟙_ C)) (X : C) :
    frontSlots R S S' Z ts X ≫ slotsHom R S S' m (Z ⊗ X) =
      Z ◁ slotsHom R S S' m X ≫ frontSlots R S S' Z us X := by
  have h := frontSlots_slotsObjIso (R := R) S S' Z us X
  rw [← cancel_mono (slotsObjIso R S S' us (Z ⊗ X)).hom]
  simp only [slotsHom, Category.assoc, Iso.inv_hom_id, Category.comp_id, h,
    reassoc_of% frontSlots_slotsObjIso (R := R) S S' Z ts X]
  simp

end Front

section Weights

variable (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

/-- **The coefficients of a segment pushed to the new top**: the products of those of its cells,
summed over the states between them, from the left sides `j` and `i`. -/
def segPushTop (z : J) :
    List (G × J × J) → J → J → I₀ → List (Cell J I₀) → List (Cell J I₀) → I₀ → k
  | [], _, _, a, [], [], a' => if a' = a then 1 else 0
  | t :: ts, i, j, a, y :: l, y' :: l', a' => ∑ m,
      cellPushTop S deg B B' hB z i j t.2.1 a y y' m * segPushTop z ts y'.side y.side m l l' a'
  | _, _, _, _, _, _, _ => 0

/-- **The coefficients of a segment pulled back to the top**, its right side `p`. -/
def segPullTop (z p : J) :
    List (G × J × J) → J → List (Cell J I₀) → I₀ → J → I₀ → List (Cell J I₀) → k
  | [], _, [], a', j, a, [] => if j = p ∧ a = a' then 1 else 0
  | t :: ts, i, y' :: l', a', j, a, y :: l =>
      if deg y'.side = deg z * deg y.side then ∑ m,
        segPullTop z p ts y'.side l' a' y.side m l *
          cellPullTop S deg B B' hB z i y.side t.2.1 y' m j a y
      else 0
  | _, _, _, _, _, _, _ => 0

end Weights

variable {S} in
variable (γ) in
/-- The degrees of the sides of the cells pushed to the new top are covered. -/
def IsPushTopCovered (z : J) (l : List (Cell J I₀)) : Prop :=
  ∀ y ∈ l, StateSum.Graded.Covers γ deg S (deg z * deg y.upLeft) ∧
    StateSum.Graded.Covers γ deg S (deg z * deg y.upRight) ∧
    StateSum.Graded.Covers γ deg S (deg z * deg y.side)

variable {S} in
variable (γ) in
/-- The degrees of the sides of the cells pulled back to the top are covered. -/
def IsPullTopCovered (z : J) : List (G × J × J) → List (Cell J I₀) → Prop
  | t :: ts, y :: l =>
    (StateSum.Graded.Covers γ deg S ((deg z)⁻¹ * deg y.side * (deg y.cut)⁻¹) ∧
      StateSum.Graded.Covers γ deg S ((deg z)⁻¹ * deg y.side * (deg y.cut)⁻¹ * deg t.2.1) ∧
      StateSum.Graded.Covers γ deg S
        ((deg z)⁻¹ * deg y.side * (deg y.cut)⁻¹ * deg t.2.1 * deg y.downLeft)) ∧
      IsPullTopCovered z ts l
  | _, _ => True

variable {S S' deg B B'} (hS : ∀ j, γ.component (deg j) (S j))
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')
  (hL : StateSum.Graded.IsLabelFamily k γ deg S)
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [DecidableEq G] [Group G]
  [Fintype J] [DecidableEq J] in
/-- An object moved past the first slit and the rest. -/
theorem cons_frontSlots (t : G × J × J) (ts : List (G × J × J)) (Z : C) {V X : C} {q : J}
    (c : V ⟶ S q ⊗ cutObj S S' R t) (r : S q ⟶ slotsObj S S' R ts X) :
    Z ◁ (c ≫ r ▷ cutObj S S' R t) ≫ frontSlots R S S' Z (t :: ts) X =
      Z ◁ c ≫ (α_ _ _ _).inv ≫ (Z ◁ r ≫ frontSlots R S S' Z ts X) ▷ cutObj S S' R t := by
  simp only [frontSlots, MonoidalCategory.whiskerLeft_comp, comp_whiskerRight]
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (associator_inv_naturality_middle_assoc _ _ _ _))

include hcyc hsep hL hB

omit [PivotalCategoryB C] in
/-- **A segment pushed to the new top.** -/
theorem cellsVector_pushTop (z : J) {X : C} (e : ∀ u, S u ⟶ X) :
    ∀ (ts : List (G × J × J)) (i j : J) (a : I₀), ∀ l ∈ cellLists J I₀ ts.length,
    IsPushTopCovered γ deg (S := S) z l →
    vec012 S S' D B B' z i j a ≫ S z ◁ cellsVector S S' D B B' hR hS ts j l e ≫
        frontSlots R S S' (S z) ts X =
      ∑ l' ∈ cellLists J I₀ ts.length, ∑ a', segPushTop S deg B B' hB z ts i j a l l' a' •
        cellsVector S S' D B B' hR hS ts i l'
          (fun u => vec012 S S' D B B' z u (endSide j l) a' ≫ S z ◁ e (endSide j l))
  | [], i, j, a, l, hl, _ => by
    obtain rfl : l = [] := List.length_eq_zero_iff.1 (length_of_mem_cellLists hl)
    rw [show ([] : List (G × J × J)).length = 0 from rfl, sum_cellLists_zero,
      Finset.sum_eq_single a (fun b _ hb => by simp [segPushTop, hb]) (by simp)]
    simp only [cellsVector, frontSlots, segPushTop, endSide, if_true]
    erw [Category.comp_id]
    exact (one_smul k _).symm
  | t :: ts, i, j, a, [], hl, _ => absurd (length_of_mem_cellLists hl) (by simp)
  | t :: ts, i, j, a, y :: l, hl, hy => by
    have hl' : l ∈ cellLists J I₀ ts.length :=
      mem_cellLists_of_length (Nat.succ.inj (length_of_mem_cellLists hl))
    have ih := fun i m => cellsVector_pushTop z e ts i y.side m l hl'
      (fun x hx => hy x (List.mem_cons_of_mem y hx))
    obtain ⟨h₁, h₂, h₃⟩ := hy y List.mem_cons_self
    have hcell := cellVector_pushTop hR D hS hcyc hsep hL hB z i j a t y h₁ h₂ h₃
    have h₀ : vec012 S S' D B B' z i j a ≫
          S z ◁ cellsVector S S' D B B' hR hS (t :: ts) j (y :: l) e ≫
          frontSlots R S S' (S z) (t :: ts) X =
        (vec012 S S' D B B' z i j a ≫ S z ◁ cellVector S S' D B B' hR hS t j y ≫
            (α_ _ _ _).inv) ≫
          (S z ◁ cellsVector S S' D B B' hR hS ts y.side l e ≫ frontSlots R S S' (S z) ts X) ▷
            cutObj S S' R t := by
      rw [cellsVector]
      exact (congrArg (_ ≫ ·) (cons_frontSlots t ts (S z) _ _)).trans
        (by simp only [Category.assoc]; rfl)
    refine h₀.trans ((show _ = ∑ y', ∑ m, ∑ l' ∈ cellLists J I₀ ts.length, ∑ a',
          (cellPushTop S deg B B' hB z i j t.2.1 a y y' m *
            segPushTop S deg B B' hB z ts y'.side y.side m l l' a') •
          (cellVector S S' D B B' hR hS t i y' ≫
            cellsVector S S' D B B' hR hS ts y'.side l'
              (fun u => vec012 S S' D B B' z u (endSide y.side l) a' ≫
                S z ◁ e (endSide y.side l)) ▷ cutObj S S' R t) by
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
    simp only [segPushTop, Finset.sum_smul]
    rfl

variable (hinv : ∀ g, StateSum.Graded.Covers γ deg S (deg g)⁻¹)

include hinv

/-- **A segment pulled back to the top**, in front of a morphism at its right side `p`. -/
theorem cellsVector_pullTop (z p : J) {X : C} (e : ∀ u, S u ⟶ X) :
    ∀ (ts : List (G × J × J)) (i : J) (a' : I₀), ∀ l' ∈ cellLists J I₀ ts.length,
    IsPullTopCovered γ deg (S := S) z ts l' →
    cellsVector S S' D B B' hR hS ts i l'
        (fun u => vec012 S S' D B B' z u p a' ≫ S z ◁ e p) =
      ∑ j, ∑ a, ∑ l ∈ cellLists J I₀ ts.length, segPullTop S deg B B' hB z p ts i l' a' j a l •
        (vec012 S S' D B B' z i j a ≫ S z ◁ cellsVector S S' D B B' hR hS ts j l e ≫
          frontSlots R S S' (S z) ts X)
  | [], i, a', l', hl, _ => by
    obtain rfl : l' = [] := List.length_eq_zero_iff.1 (length_of_mem_cellLists hl)
    simp only [show ([] : List (G × J × J)).length = 0 from rfl, sum_cellLists_zero]
    rw [Finset.sum_eq_single p (fun j _ hj => by simp [segPullTop, hj]) (by simp),
      Finset.sum_eq_single a' (fun a _ ha => by simp [segPullTop, ha]) (by simp)]
    simp only [segPullTop, and_self, if_true, one_smul, cellsVector, frontSlots]
    erw [Category.comp_id]
    rfl
  | t :: ts, i, a', [], hl, _ => absurd (length_of_mem_cellLists hl) (by simp)
  | t :: ts, i, a', y' :: l', hl, ⟨⟨h₁, h₂, h₃⟩, hy⟩ => by
    have hl' : l' ∈ cellLists J I₀ ts.length :=
      mem_cellLists_of_length (Nat.succ.inj (length_of_mem_cellLists hl))
    have ih := cellsVector_pullTop z p e ts y'.side a' l' hl' hy
    change cellVector S S' D B B' hR hS t i y' ≫
      cellsVector S S' D B B' hR hS ts y'.side l'
        (fun u => vec012 S S' D B B' z u p a' ≫ S z ◁ e p) ▷ cutObj S S' R t = _
    rw [ih]
    simp only [CategoryTheory.sum_whiskerRight, MonoidalLinear.smul_whiskerRight,
      Preadditive.comp_sum, Linear.comp_smul]
    set f := fun (xs : List (Cell J I₀)) (u : J) =>
      S z ◁ cellsVector S S' D B B' hR hS ts u xs e ≫ frontSlots R S S' (S z) ts X
    set c := fun (q : J) (b : I₀) (j : J) (a : I₀) (y : Cell J I₀) =>
      if deg y'.side = deg z * deg y.side then
        cellPullTop S deg B B' hB z i q t.2.1 y' b j a y else 0
    have hne : ∀ q b j a (y : Cell J I₀), y.side ≠ q → c q b j a y = 0 := fun q b j a y h => by
      simp only [c]
      split_ifs
      · exact if_neg fun h' => h h'.2.2.2.1
      · rfl
    have hcell : ∀ (q : J) (b : I₀) (xs : List (Cell J I₀)),
        cellVector S S' D B B' hR hS t i y' ≫
            (vec012 S S' D B B' z y'.side q b ≫ f xs q) ▷ cutObj S S' R t =
          ∑ j, ∑ a, ∑ y, c q b j a y •
            (vec012 S S' D B B' z i j a ≫ S z ◁ cellVector S S' D B B' hR hS t j y ≫
              (α_ _ _ _).inv ≫ f xs y.side ▷ cutObj S S' R t) := fun q b xs => by
      by_cases h : deg y'.side = deg z * deg q
      · have hq : deg q = (deg z)⁻¹ * deg y'.side := by rw [h, inv_mul_cancel_left]
        rw [cellVector_pullTop hR D hS hcyc hsep hL hB hinv z i q b t y' (by rwa [hq])
          (by rwa [hq]) (by rwa [hq]) (f xs)]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y.side = q
        · simp only [c, hy, if_pos h]
        · rw [hne _ _ _ _ _ hy, cellPullTop, if_neg fun h' => hy h'.2.2.2.1]
      · have h0 : vec012 S S' D B B' z y'.side q b = 0 :=
          γ.eq_zero_of_ne h (hL.mem _) (γ.tensor_mem (hL.mem z) (hL.mem q)) _
        rw [h0, zero_comp, MonoidalPreadditive.zero_whiskerRight, comp_zero]
        refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun a _ =>
          Finset.sum_eq_zero fun y _ => ?_).symm
        by_cases hy : y.side = q
        · simp [c, hy, h]
        · rw [hne _ _ _ _ _ hy, zero_smul]
    refine (Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun xs _ => congrArg (_ • ·) (hcell q b xs)).trans ?_
    have hcons : ∀ (y : Cell J I₀) (xs : List (Cell J I₀)) (j : J) (a : I₀),
        vec012 S S' D B B' z i j a ≫ S z ◁ cellVector S S' D B B' hR hS t j y ≫
          (α_ _ _ _).inv ≫ f xs y.side ▷ cutObj S S' R t =
          vec012 S S' D B B' z i j a ≫
            S z ◁ cellsVector S S' D B B' hR hS (t :: ts) j (y :: xs) e ≫
              frontSlots R S S' (S z) (t :: ts) X := fun y xs j a =>
      congrArg (_ ≫ ·) (cons_frontSlots t ts (S z) _ _).symm
    simp only [Finset.smul_sum, hcons]
    calc _ = ∑ j, ∑ a, ∑ y : Cell J I₀, ∑ xs ∈ cellLists J I₀ ts.length, ∑ q, ∑ b,
          (segPullTop S deg B B' hB z p ts y'.side l' a' q b xs * c q b j a y) •
          (vec012 S S' D B B' z i j a ≫
            S z ◁ cellsVector S S' D B B' hR hS (t :: ts) j (y :: xs) e ≫
              frontSlots R S S' (S z) (t :: ts) X) := by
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
        rw [hne _ _ _ _ _ (Ne.symm hq), mul_zero, zero_smul])
      (by simp)]
    simp only [c, segPullTop]
    split_ifs <;> simp [Finset.sum_smul]

end FieldTheoryResults.CouponWeights

end
