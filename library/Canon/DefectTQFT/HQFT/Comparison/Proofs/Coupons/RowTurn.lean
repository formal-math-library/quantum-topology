/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.GapTurn
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.RowGaps
import Canon.Lemmas.StateSum.RowFrame
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.RowsSetting

/-!
# A row with all its gaps turned

If the trees of one kind at the gaps of a row are combinations of those of another, the vector of
the row of the one kind is the combination of the rows of the other that agree with it away from
the gaps, with the products of the coefficients.  So the vector of a row is a combination of turned
rows, and a turned row one of rows, with the products of the weights of the turns.

## Main definitions

* `FieldTheoryResults.CouponRows.rowOf`: a row with trees of a given kind at its gaps.
* `FieldTheoryResults.CouponRows.turnedRow`: a row with all its gaps turned.
* `FieldTheoryResults.CouponRows.gapsKernel`: the coefficients.

## Main results

* `FieldTheoryResults.CouponRows.rowOf_eq_sum`: a change of the trees at the gaps.
* `FieldTheoryResults.CouponRows.rowVector_eq_sum_turnedRow`: a row in turned rows.
* `FieldTheoryResults.CouponRows.turnedRow_eq_sum_rowVector`: a turned row in rows.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum TensorNetwork

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponRows

section Gaps

variable {J I₀ : Type*}

/-- The label of the diagonal and the two states at a gap. -/
abbrev GapLabels (J I₀ : Type*) := J × I₀ × I₀

/-- A slot with other labels at its gap. -/
def setAcross (x : RowSlot J I₀) (z : GapLabels J I₀) : RowSlot J I₀ :=
  ⟨x.cut, x.upRight, z.1, x.nextUp, x.nextLow, ![x.state 0, x.state 1, z.2.1, z.2.2]⟩

/-- An index of a row with other labels at its gaps. -/
def setGaps {n : ℕ} (x : RowIndex J I₀ n) (p : GapLabels J I₀ × (Fin n → GapLabels J I₀)) :
    RowIndex J I₀ n :=
  (((x.1.1.1, p.1.1), x.1.2), ![p.1.2.1, p.1.2.2, x.2.1 2, x.2.1 3],
    fun i => setAcross (x.2.2 i) (p.2 i))

/-- The labels at the gaps of an index of a row. -/
def gapsOf {n : ℕ} (x : RowIndex J I₀ n) : GapLabels J I₀ × (Fin n → GapLabels J I₀) :=
  ((x.1.1.2, x.2.1 0, x.2.1 1),
    fun i => ((x.2.2 i).across, (x.2.2 i).state 2, (x.2.2 i).state 3))

theorem gapsOf_setGaps {n : ℕ} (x : RowIndex J I₀ n)
    (p : GapLabels J I₀ × (Fin n → GapLabels J I₀)) : gapsOf (setGaps x p) = p := rfl

variable {k : Type u} [CommSemiring k]

open scoped Classical in
/-- **The coefficient between two rows that agree away from their gaps**: the product of the
weights `w p across low up down i i'` at the gaps, each a function of the new labels. -/
def gapsKernel (w : J → J → J → J → J → I₀ → I₀ → GapLabels J I₀ → k) (r : RimLabels J) {n : ℕ}
    (x y : RowIndex J I₀ n) : k :=
  if setGaps x (gapsOf y) = y then
    w r.topLeft x.1.1.2 x.1.1.1 x.1.2.1 x.1.2.2 (x.2.1 0) (x.2.1 1) (gapsOf y).1 *
      ∏ i, w (x.2.2 i).upRight (x.2.2 i).across (x.2.2 i).cut (x.2.2 i).nextUp (x.2.2 i).nextLow
        ((x.2.2 i).state 2) ((x.2.2 i).state 3) ((gapsOf y).2 i)
  else 0

end Gaps

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] {G : Type w}
  [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j))

/-- A kind of trees at gaps. -/
abbrev GapTree :=
  ∀ (p _across low up down : J) (_ _ : I₀), S p ⟶ (S up ⊗ S down) ⊗ S' low

/-- **A row** with the trees `F` at its gaps. -/
def rowOf [DecidableEq J] (F : GapTree S S' (I₀ := I₀)) (r : RimLabels J) (ts : List (G × J × J))
    (x : RowLabels J I₀) :
    S r.topLeft ⟶
      slotsObj S S' R ts ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight) ⊗
        (S' r.bottomLeft ⊗ S' r.leftSide) :=
  rowWith S S' D B B' hR hS r ts x
    (F r.topLeft x.firstAcross x.firstLow x.firstUp x.firstDown (x.state 0) (x.state 1))
    fun i => F (x.slot i).upRight (x.slot i).across (x.slot i).cut (x.slot i).nextUp
      (x.slot i).nextLow ((x.slot i).state 2) ((x.slot i).state 3)

/-- **A row with all its gaps turned**: the side across a gap stands for that from the bottom to
the top, its two states for those beside the right and the left end. -/
def turnedRow [DecidableEq J] (r : RimLabels J) (ts : List (G × J × J)) (x : RowLabels J I₀) :
    S r.topLeft ⟶
      slotsObj S S' R ts ((S r.topRight ⊗ S r.rightSide) ⊗ S r.bottomRight) ⊗
        (S' r.bottomLeft ⊗ S' r.leftSide) :=
  rowOf S S' D B B' hR hS (turnedGap S S' D B B') r ts x

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The vector of a row is the row with the trees of gaps. -/
theorem rowVector_eq_rowOf [DecidableEq J] (r : RimLabels J) (ts : List (G × J × J))
    (x : RowLabels J I₀) :
    rowVector S S' D B B' hR hS r ts x = rowOf S S' D B B' hR hS (gapMap S S' D B B') r ts x :=
  rowVector_eq_rowWith S S' D B B' hR hS r ts x

/-- Two slots with the same sides and states away from the gap after them. -/
def SameSlit (a b : RowSlot J I₀) : Prop :=
  a.upRight = b.upRight ∧ a.cut = b.cut ∧ a.nextUp = b.nextUp ∧ a.nextLow = b.nextLow ∧
    a.state 0 = b.state 0 ∧ a.state 1 = b.state 1

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The parts of a row with given morphisms at the gaps depend on the slits up to its end only. -/
theorem slotsWith_congr : ∀ (ts : List (G × J × J)) (x x' : ℕ → RowSlot J I₀)
    (g : ∀ i : Fin ts.length, GapHom S S' (x i)) (g' : ∀ i : Fin ts.length, GapHom S S' (x' i)),
    (∀ i : Fin ts.length, SameSlit (x i) (x' i)) → (∀ i, HEq (g i) (g' i)) → ∀ {X : C}
    (e : ∀ u d, S u ⊗ S d ⟶ X) (up down : J),
    slotsWith S S' D B B' hR hS ts x g e up down = slotsWith S S' D B B' hR hS ts x' g' e up down
  | [], _, _, _, _, _, _, _, _, _, _ => rfl
  | t :: ts, x, x', g, g', hx, hg, _, e, up, down => by
    have key : ∀ (z z' : RowSlot J I₀) (a : GapHom S S' z) (a' : GapHom S S' z') {Y : C}
        (f : ∀ u d, S u ⊗ S d ⟶ Y), SameSlit z z' → HEq a a' →
        slotWith S S' D B B' t.2.1 t.2.2 up down z a ≫
            (f z.nextUp z.nextLow ⊗ₘ cutIota S S' D hR hS t z.cut) =
          slotWith S S' D B B' t.2.1 t.2.2 up down z' a' ≫
            (f z'.nextUp z'.nextLow ⊗ₘ cutIota S S' D hR hS t z'.cut) := by
      rintro ⟨c, u, a, nu, nl, σ⟩ ⟨c', u', a', nu', nl', σ'⟩ q q' Y f ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ h
      dsimp only at h₁ h₂ h₃ h₄ h₅ h₆
      subst h₁ h₂ h₃ h₄
      obtain rfl := eq_of_heq h
      simp only [slotWith, h₅, h₆]
    simp only [slotsWith]
    rw [slotsWith_congr ts (fun i => x (i + 1)) (fun i => x' (i + 1)) (fun i => g i.succ)
      (fun i => g' i.succ) (fun i => hx i.succ) (fun i => hg i.succ) e]
    exact key (x 0) (x' 0) _ _ (fun u d => slotsWith S S' D B B' hR hS ts (fun i => x' (i + 1))
      (fun i => g' i.succ) e u d) (hx ⟨0, ts.length.succ_pos⟩) (hg ⟨0, ts.length.succ_pos⟩)

variable [DecidableEq J] [Fintype J] [Fintype I₀]

/-- **A change of the trees at the gaps of a row.** -/
theorem rowOf_eq_sum (F H : GapTree S S' (I₀ := I₀))
    (w : J → J → J → J → J → I₀ → I₀ → GapLabels J I₀ → k) (r : RimLabels J)
    (ts : List (G × J × J)) (x₀ : RowSlot J I₀) (x : RowIndex J I₀ ts.length)
    (h₀ : F r.topLeft x.1.1.2 x.1.1.1 x.1.2.1 x.1.2.2 (x.2.1 0) (x.2.1 1) =
      ∑ z, w r.topLeft x.1.1.2 x.1.1.1 x.1.2.1 x.1.2.2 (x.2.1 0) (x.2.1 1) z •
        H r.topLeft z.1 x.1.1.1 x.1.2.1 x.1.2.2 z.2.1 z.2.2)
    (h : ∀ i, F (x.2.2 i).upRight (x.2.2 i).across (x.2.2 i).cut (x.2.2 i).nextUp
        (x.2.2 i).nextLow ((x.2.2 i).state 2) ((x.2.2 i).state 3) =
      ∑ z, w (x.2.2 i).upRight (x.2.2 i).across (x.2.2 i).cut (x.2.2 i).nextUp (x.2.2 i).nextLow
        ((x.2.2 i).state 2) ((x.2.2 i).state 3) z •
          H (x.2.2 i).upRight z.1 (x.2.2 i).cut (x.2.2 i).nextUp (x.2.2 i).nextLow z.2.1 z.2.2) :
    rowOf S S' D B B' hR hS F r ts (x.labels x₀) =
      ∑ y, gapsKernel w r x y • rowOf S S' D B B' hR hS H r ts (y.labels x₀) := by
  classical
  -- the slots of an index at its slits
  have hslot : ∀ (y : RowIndex J I₀ ts.length) (i : Fin ts.length),
      (y.labels x₀).slot i = y.2.2 i := fun y i => dif_pos i.isLt
  let x' : RowLabels J I₀ :=
    ⟨x.1.1.1, x.1.1.2, x.1.2.1, x.1.2.2,
      fun i => if h : i < ts.length then x.2.2 ⟨i, h⟩ else x₀, x.2.1⟩
  have expand := rowWith_sum S S' D B B' hR hS r ts x' Finset.univ
    (fun z => w r.topLeft x.1.1.2 x.1.1.1 x.1.2.1 x.1.2.2 (x.2.1 0) (x.2.1 1) z)
    (fun z => H r.topLeft z.1 x.1.1.1 x.1.2.1 x.1.2.2 z.2.1 z.2.2) (fun _ => Finset.univ)
    (fun i z => w (x'.slot i).upRight (x'.slot i).across (x'.slot i).cut (x'.slot i).nextUp
      (x'.slot i).nextLow ((x'.slot i).state 2) ((x'.slot i).state 3) z)
    (fun i z => H (x'.slot i).upRight z.1 (x'.slot i).cut (x'.slot i).nextUp (x'.slot i).nextLow
      z.2.1 z.2.2)
  have hsum : ∀ (i : Fin ts.length) (a : RowSlot J I₀), a = x.2.2 i →
      F a.upRight a.across a.cut a.nextUp a.nextLow (a.state 2) (a.state 3) =
        ∑ z, w a.upRight a.across a.cut a.nextUp a.nextLow (a.state 2) (a.state 3) z •
          H a.upRight z.1 a.cut a.nextUp a.nextLow z.2.1 z.2.2 := by
    rintro i _ rfl
    exact h i
  have hL : rowOf S S' D B B' hR hS F r ts x' =
      rowWith S S' D B B' hR hS r ts x' (∑ z, w r.topLeft x.1.1.2 x.1.1.1 x.1.2.1 x.1.2.2
        (x.2.1 0) (x.2.1 1) z • H r.topLeft z.1 x.1.1.1 x.1.2.1 x.1.2.2 z.2.1 z.2.2)
        fun i => ∑ z, w (x'.slot i).upRight (x'.slot i).across (x'.slot i).cut (x'.slot i).nextUp
          (x'.slot i).nextLow ((x'.slot i).state 2) ((x'.slot i).state 3) z •
            H (x'.slot i).upRight z.1 (x'.slot i).cut (x'.slot i).nextUp (x'.slot i).nextLow
              z.2.1 z.2.2 :=
    congrArg₂ (rowWith S S' D B B' hR hS r ts x' · ·) h₀
      (funext fun i => hsum i _ (dif_pos i.isLt))
  refine (hL.trans expand).trans ?_
  rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.filter fun y : RowIndex J I₀ ts.length => setGaps x (gapsOf y) = y))
    fun y _ hy => by
      rw [gapsKernel, if_neg (by simpa using hy)]
      exact zero_smul k _]
  refine Finset.sum_bij (fun p _ => setGaps x p) (fun p _ => by simp [gapsOf_setGaps])
    (fun p _ p' _ e => by simpa [gapsOf_setGaps] using congrArg gapsOf e)
    (fun y hy => ⟨gapsOf y, by simp, (Finset.mem_filter.1 hy).2⟩) fun p _ => ?_
  rw [gapsKernel, if_pos (by rw [gapsOf_setGaps]), gapsOf_setGaps]
  refine congrArg₂ (· • ·) (congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)) ?_
  · have e : x'.slot i = x.2.2 i := dif_pos i.isLt
    rw [e]
  refine congrArg (H r.topLeft p.1.1 x.1.1.1 x.1.2.1 x.1.2.2 p.1.2.1 p.1.2.2 ≫ ·) ?_
  refine congrArg (· ⊗ₘ _) (slotsWith_congr S S' D B B' hR hS ts x'.slot
    ((setGaps x p).labels x₀).slot _ _ (fun i => ?_) (fun i => ?_) _ _ _)
  · rw [show x'.slot i = x.2.2 i from dif_pos i.isLt, hslot]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have key : ∀ (a b : RowSlot J I₀), a = x.2.2 i → b = setAcross (x.2.2 i) (p.2 i) →
        HEq (H a.upRight (p.2 i).1 a.cut a.nextUp a.nextLow (p.2 i).2.1 (p.2 i).2.2)
          (H b.upRight b.across b.cut b.nextUp b.nextLow (b.state 2) (b.state 3)) := by
      rintro _ _ rfl rfl
      rfl
    exact key _ _ (dif_pos i.isLt) (hslot _ i)

section Turns

variable (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

variable (deg) in
/-- The weights of the turn of a gap, for a new side of the degree that the corners give. -/
def turnAt (p across low up down : J) (i i' : I₀) (z : GapLabels J I₀) : k :=
  if deg z.1 = deg up * deg down then
    turnWeight S B B' hB p across low up down z.1 i i' z.2.1 z.2.2
  else 0

variable (deg) in
/-- The weights of the turn back of a gap, for a new side of the degree that the corners give. -/
def turnBackAt (p side low up down : J) (l l' : I₀) (z : GapLabels J I₀) : k :=
  if deg z.1 = deg low * (deg down)⁻¹ then
    turnBackWeight S B B' hB p side low up down z.1 l l' z.2.1 z.2.2
  else 0

omit [RightRigidCategory C] [Fintype I₀] [Group G] [DecidableEq G] in
/-- A sum over all labels at a gap of those with a side in a set. -/
theorem sum_gapLabels {M : Type*} [AddCommMonoid M] [Fintype I₀] (A : Finset J)
    (f : J → I₀ → I₀ → M) :
    ∑ z : GapLabels J I₀, (if z.1 ∈ A then f z.1 z.2.1 z.2.2 else 0) =
      ∑ j ∈ A, ∑ l, ∑ l', f j l l' := by
  rw [Fintype.sum_prod_type, ← Finset.sum_subset (Finset.subset_univ A) fun j _ hj => by simp [hj]]
  exact Finset.sum_congr rfl fun j hj => by simp [hj, Fintype.sum_prod_type]

variable (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')

include hcyc hsep

omit [RightRigidCategory C] in
/-- A gap in turned gaps, summed over all labels. -/
theorem gapMap_eq_sum_turnAt (hL : Graded.IsLabelFamily k γ deg S)
    (p across low up down : J) (i i' : I₀)
    (hcov : Graded.Covers γ deg S (deg up * deg down)) :
    gapMap S S' D B B' p across low up down i i' =
      ∑ z, turnAt S B B' deg hB p across low up down i i' z •
        turnedGap S S' D B B' p z.1 low up down z.2.1 z.2.2 := by
  rw [gapMap_eq_sum_turnedGap S S' D B B' hB hcyc hsep p across low up down i i' _
    (hL.sum_covec012_comp_vec012 D hcyc hB up down hcov), ← sum_gapLabels]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, turnAt]
  split <;> simp

/-- A turned gap in gaps, summed over all labels. -/
theorem turnedGap_eq_sum_turnBackAt [PivotalCategoryB C] (hL : Graded.IsLabelFamily k γ deg S)
    (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹) (p side low up down : J) (l l' : I₀)
    (hcov : Graded.Covers γ deg S (deg down * (deg low)⁻¹)) :
    turnedGap S S' D B B' p side low up down l l' =
      ∑ z, turnBackAt S B B' deg hB p side low up down l l' z •
        gapMap S S' D B B' p z.1 low up down z.2.1 z.2.2 := by
  rw [turnedGap_eq_sum_gapMap S S' D B B' hB hcyc hsep p side low up down l l' _
    (hL.sum_covec201_comp_vec201 D hcyc hB hinv low down hcov), ← sum_gapLabels]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, turnBackAt]
  split <;> simp

/-- **A row in turned rows.** -/
theorem rowVector_eq_sum_turnedRow (hL : Graded.IsLabelFamily k γ deg S)
    (r : RimLabels J) (ts : List (G × J × J)) (x₀ : RowSlot J I₀)
    (x : RowIndex J I₀ ts.length)
    (hc₀ : Graded.Covers γ deg S (deg x.1.2.1 * deg x.1.2.2))
    (hc : ∀ i, Graded.Covers γ deg S (deg (x.2.2 i).nextUp * deg (x.2.2 i).nextLow)) :
    rowVector S S' D B B' hR hS r ts (x.labels x₀) =
      ∑ y, gapsKernel (turnAt S B B' deg hB) r x y •
        turnedRow S S' D B B' hR hS r ts (y.labels x₀) := by
  rw [rowVector_eq_rowOf]
  exact rowOf_eq_sum S S' D B B' hR hS _ _ (turnAt S B B' deg hB) r ts x₀ x
    (gapMap_eq_sum_turnAt S S' D B B' hB hcyc hsep hL _ _ _ _ _ _ _ hc₀)
    fun i => gapMap_eq_sum_turnAt S S' D B B' hB hcyc hsep hL _ _ _ _ _ _ _ (hc i)

/-- **A turned row in rows.** -/
theorem turnedRow_eq_sum_rowVector [PivotalCategoryB C] (hL : Graded.IsLabelFamily k γ deg S)
    (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹) (r : RimLabels J) (ts : List (G × J × J))
    (x₀ : RowSlot J I₀) (x : RowIndex J I₀ ts.length)
    (hc₀ : Graded.Covers γ deg S (deg x.1.2.2 * (deg x.1.1.1)⁻¹))
    (hc : ∀ i, Graded.Covers γ deg S (deg (x.2.2 i).nextLow * (deg (x.2.2 i).cut)⁻¹)) :
    turnedRow S S' D B B' hR hS r ts (x.labels x₀) =
      ∑ y, gapsKernel (turnBackAt S B B' deg hB) r x y •
        rowVector S S' D B B' hR hS r ts (y.labels x₀) := by
  simp only [rowVector_eq_rowOf]
  exact rowOf_eq_sum S S' D B B' hR hS _ _ (turnBackAt S B B' deg hB) r ts x₀ x
    (turnedGap_eq_sum_turnBackAt S S' D B B' hB hcyc hsep hL hinv _ _ _ _ _ _ _ hc₀)
    fun i => turnedGap_eq_sum_turnBackAt S S' D B B' hB hcyc hsep hL hinv _ _ _ _ _ _ _ (hc i)

end Turns

end FieldTheoryResults.CouponRows

end
