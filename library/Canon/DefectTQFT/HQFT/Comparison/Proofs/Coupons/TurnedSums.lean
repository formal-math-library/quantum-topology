/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.RowsValue
import Canon.Lemmas.StateSum.Graded.Moves

/-!
# Runs between turned rows

The weights of turns vanish unless the four triangles have states, so in the trace of a word
followed by coupons only turned rows with states at all their triangles occur, and the trace is a
sum over these rows above and below the coupons of the weight of the level times the runs between
the turn back and the turn.

## Main definitions

* `FieldTheoryResults.CouponRows.turnedSet`: the turned rows with states.

## Main results

* `FieldTheoryResults.CouponRows.turnAt_eq`, `FieldTheoryResults.CouponRows.turnBackAt_eq`: the weights of turns.
* `FieldTheoryResults.CouponRows.sum_stepSum_couponKernel`: the sum over turned rows.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum TensorNetwork

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponRows

section Labels

variable {J I₀ : Type*} {G : Type w} (deg : J → G) (st : J → J → J → Finset I₀) (r : RimLabels J)

/-- The triangles at the slits and at the right end of a part of a row have states, and the cuts
the degrees of their slits. -/
def IsSlitsLabels : List (G × J × J) → (ℕ → RowSlot J I₀) → J → J → I₀ → Prop
  | [], _, up, down, i => down = r.bottomRight ∧ i ∈ st r.topRight up r.rightSide
  | t :: ts, x, up, down, i =>
    (deg (x 0).cut = t.1 ∧ (x 0).state 0 ∈ st (x 0).upRight up t.2.1 ∧
      (x 0).state 1 ∈ st t.2.2 (x 0).cut down) ∧
    IsSlitsLabels ts (fun j => x (j + 1)) (x 0).nextUp (x 0).nextLow i

variable {deg st r}

theorem isSlitsLabels_of_isSlotsLabels : ∀ (ts : List (G × J × J)) (x : ℕ → RowSlot J I₀)
    (up down : J) (i : I₀), IsSlotsLabels deg st r ts x up down i →
      IsSlitsLabels deg st r ts x up down i
  | [], _, _, _, _, h => h
  | _ :: ts, _, _, _, _, ⟨⟨h, h₀, h₁, _⟩, h'⟩ =>
    ⟨⟨h, h₀, h₁⟩, isSlitsLabels_of_isSlotsLabels ts _ _ _ _ h'⟩

theorem isSlitsLabels_congr : ∀ (ts : List (G × J × J)) (x x' : ℕ → RowSlot J I₀)
    (_ : ∀ l : Fin ts.length, SameSlit (x l) (x' l)) (up down : J) (i : I₀),
    IsSlitsLabels deg st r ts x up down i ↔ IsSlitsLabels deg st r ts x' up down i
  | [], _, _, _, _, _, _ => Iff.rfl
  | t :: ts, x, x', h, up, down, i => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h ⟨0, ts.length.succ_pos⟩
    simp only [IsSlitsLabels, h₁, h₂, h₃, h₄, h₅, h₆,
      isSlitsLabels_congr ts (fun j => x (j + 1)) (fun j => x' (j + 1)) fun l => h l.succ]

variable (deg st r) in
/-- The triangles of a turned row have states and the cuts the degrees of their slits. -/
def IsTurnedLabels (ts : List (G × J × J)) (x : RowLabels J I₀) : Prop :=
  x.state 0 ∈ st r.topLeft x.firstAcross x.firstLow ∧
    x.state 1 ∈ st x.firstUp x.firstAcross x.firstDown ∧
    x.state 2 ∈ st r.leftSide x.firstLow r.bottomLeft ∧
    IsSlitsLabels deg st r ts x.slot x.firstUp x.firstDown (x.state 3) ∧
    ∀ l : Fin ts.length,
      (x.slot l).state 2 ∈ st (x.slot l).upRight (x.slot l).across (x.slot l).cut ∧
      (x.slot l).state 3 ∈ st (x.slot l).nextUp (x.slot l).across (x.slot l).nextLow

variable (deg st r) in
/-- **The turned rows with states.** -/
def turnedSet [Fintype J] [Fintype I₀] (ts : List (G × J × J))
    (x₀ : RowSlot J I₀) : Finset (RowIndex J I₀ ts.length) :=
  @Finset.filter _ (fun x => IsTurnedLabels deg st r ts (x.labels x₀)) (Classical.decPred _)
    Finset.univ

theorem mem_turnedSet [Fintype J] [Fintype I₀]
    (ts : List (G × J × J)) (x₀ : RowSlot J I₀) (x : RowIndex J I₀ ts.length) :
    x ∈ turnedSet deg st r ts x₀ ↔ IsTurnedLabels deg st r ts (x.labels x₀) := by
  simp [turnedSet]

variable {k : Type u} [Field k]

/-- A coefficient between two rows that is not zero. -/
theorem of_gapsKernel_ne_zero (w : J → J → J → J → J → I₀ → I₀ → GapLabels J I₀ → k) {n : ℕ}
    {x y : RowIndex J I₀ n} (h : gapsKernel w r x y ≠ 0) :
    setGaps x (gapsOf y) = y ∧
      w r.topLeft x.1.1.2 x.1.1.1 x.1.2.1 x.1.2.2 (x.2.1 0) (x.2.1 1) (gapsOf y).1 ≠ 0 ∧
      ∀ i, w (x.2.2 i).upRight (x.2.2 i).across (x.2.2 i).cut (x.2.2 i).nextUp (x.2.2 i).nextLow
        ((x.2.2 i).state 2) ((x.2.2 i).state 3) ((gapsOf y).2 i) ≠ 0 := by
  by_cases e : setGaps x (gapsOf y) = y
  · rw [gapsKernel, if_pos e] at h
    exact ⟨e, left_ne_zero_of_mul h,
      fun i => Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) i (Finset.mem_univ i)⟩
  · exact absurd (by rw [gapsKernel, if_neg e]) h

/-- The slits of a row and of one that agrees with it away from the gaps. -/
theorem isSlitsLabels_setGaps (ts : List (G × J × J)) (x₀ : RowSlot J I₀)
    (x : RowIndex J I₀ ts.length) (p : GapLabels J I₀ × (Fin ts.length → GapLabels J I₀))
    (up down : J) (i : I₀) : IsSlitsLabels deg st r ts ((setGaps x p).labels x₀).slot up down i ↔
      IsSlitsLabels deg st r ts (x.labels x₀).slot up down i :=
  isSlitsLabels_congr ts _ _ (fun l => by
    simp [RowIndex.labels, slotsOfFin, setGaps, setAcross, SameSlit]) up down i

end Labels

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} (S : J → C)
  {I₀ : Type*} [Fintype I₀]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C] [MonoidalLinear k C]
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  {st : J → J → J → Finset I₀} (hzero : ∀ a b c i, i ∉ st a b c → B a b c i = 0 ∧ B' a b c i = 0)

include hzero in
/-- A turn weight that is not zero has states at the new triangles. -/
theorem mem_of_turnWeight_ne_zero {p across low up down side : J} {i i' l l' : I₀}
    (h : turnWeight S B B' hB p across low up down side i i' l l' ≠ 0) :
    l ∈ st p side low ∧ l' ∈ st up side down := by
  refine ⟨by_contra fun hl => h ?_, by_contra fun hl => h ?_⟩ <;>
    obtain ⟨h₁, h₂⟩ := hzero _ _ _ _ hl <;>
    show _ * posWeight tr (S down) (S low) (S across) (S p) (S up) (S side) (B p side low l)
      (B across low down i') (B' p up across i) (B' up side down l') = 0 <;>
    simp [posWeight, h₁, h₂]

include hzero in
/-- A weight of a turn back that is not zero has states at the turned triangles. -/
theorem mem_of_turnBackWeight_ne_zero {p side low up down across : J} {l l' i i' : I₀}
    (h : turnBackWeight S B B' hB p side low up down across l l' i i' ≠ 0) :
    l ∈ st p side low ∧ l' ∈ st up side down := by
  refine ⟨by_contra fun hl => h ?_, by_contra fun hl => h ?_⟩ <;>
    obtain ⟨h₁, h₂⟩ := hzero _ _ _ _ hl <;>
    show _ * negWeight tr (S down) (S low) (S across) (S p) (S up) (S side) (B p up across i)
      (B up side down l') (B' p side low l) (B' across low down i') = 0 <;>
    simp [negWeight, h₁, h₂]

variable {G : Type w} [Group G] [DecidableEq G] {γ : Grading G C} {deg : J → G}
  (hL : Graded.IsLabelFamily k γ deg S)

include hL in
/-- **The weight of a turn** vanishes by itself at other degrees. -/
theorem turnAt_eq (p across low up down : J) (i i' : I₀) (z : GapLabels J I₀) :
    turnAt S B B' deg hB p across low up down i i' z =
      turnWeight S B B' hB p across low up down z.1 i i' z.2.1 z.2.2 := by
  rw [turnAt]
  split_ifs with h
  · rfl
  · rw [turnWeight, Graded.gp_eq_zero hL B B' tr hB fun e => h e.2.2.1, mul_zero]

include hL in
/-- **The weight of a turn back** vanishes by itself at other degrees. -/
theorem turnBackAt_eq (p side low up down : J) (l l' : I₀) (z : GapLabels J I₀) :
    turnBackAt S B B' deg hB p side low up down l l' z =
      turnBackWeight S B B' hB p side low up down z.1 l l' z.2.1 z.2.2 := by
  rw [turnBackAt]
  split_ifs with h
  · rfl
  · rw [turnBackWeight,
      Graded.gn_eq_zero hL B B' tr hB fun e => h (eq_mul_inv_iff_mul_eq.2 e.2.2.2.symm),
      mul_zero]

variable [Fintype J] [DecidableEq J] [DecidableEq I₀] {r : RimLabels J}
  {ts ts' : List (G × J × J)} {x₀ : RowSlot J I₀}

include hL hzero in
/-- The turns of a row with states are turned rows with states. -/
theorem mem_turnedSet_of_turn_ne_zero {y q : RowIndex J I₀ ts.length}
    (hy : y ∈ rowSet deg st r ts x₀) (h : gapsKernel (turnAt S B B' deg hB) r y q ≠ 0) :
    q ∈ turnedSet deg st r ts x₀ := by
  obtain ⟨e, h₀, h₁⟩ := of_gapsKernel_ne_zero _ h
  simp only [turnAt_eq S B B' hB hL] at h₀ h₁
  obtain ⟨-, -, h₂, hs⟩ := (mem_rowSet deg st r ts x₀ y).1 hy
  have g₀ := mem_of_turnWeight_ne_zero S B B' hB hzero h₀
  refine (mem_turnedSet ts x₀ q).2 ?_
  rw [← e]
  refine ⟨g₀.1, g₀.2, h₂, (isSlitsLabels_setGaps ts x₀ y _ _ _ _).2
    (isSlitsLabels_of_isSlotsLabels ts _ _ _ _ hs), fun i => ?_⟩
  simpa [RowIndex.labels, slotsOfFin, setGaps, setAcross] using
    mem_of_turnWeight_ne_zero S B B' hB hzero (h₁ i)

include hL hzero in
/-- Turned rows that turn back to rows with states have states. -/
theorem mem_turnedSet_of_turnBack_ne_zero {q x : RowIndex J I₀ ts.length}
    (hx : x ∈ rowSet deg st r ts x₀) (h : gapsKernel (turnBackAt S B B' deg hB) r q x ≠ 0) :
    q ∈ turnedSet deg st r ts x₀ := by
  obtain ⟨e, h₀, h₁⟩ := of_gapsKernel_ne_zero _ h
  simp only [turnBackAt_eq S B B' hB hL] at h₀ h₁
  rw [← e] at hx
  obtain ⟨-, -, h₂, hs⟩ := (mem_rowSet deg st r ts x₀ _).1 hx
  have g₀ := mem_of_turnBackWeight_ne_zero S B B' hB hzero h₀
  refine (mem_turnedSet ts x₀ q).2 ⟨g₀.1, g₀.2, h₂, (isSlitsLabels_setGaps ts x₀ q _ _ _ _).1
    (isSlitsLabels_of_isSlotsLabels ts _ _ _ _ hs), fun i => ?_⟩
  simpa [RowIndex.labels, slotsOfFin] using
    mem_of_turnBackWeight_ne_zero S B B' hB hzero (h₁ i)

variable {ι : Type} {M : ℕ} (inputs outputs : Fin M → List (G × ι))
  (W : Fin M → J → J → List (Cell J I₀) → List (Cell J I₀) → k)
  (segs : List (Fin M ⊕ (G × ι)))

include hL hzero in
/-- **Runs between turned rows**: the sum over the rows above a level of coupons and the rows at
the end of a run of the weights of the run and of the coupons is a sum over the turned rows with
states above and below the coupons. -/
theorem sum_stepSum_couponKernel {X : Type*} (A : Finset X) (index : X → RowIndex J I₀ ts'.length)
    (hindex : ∀ y ∈ A, index y ∈ rowSet deg st r ts' x₀)
    (Φ : RowIndex J I₀ ts.length → X → k) :
    ∑ x ∈ rowSet deg st r ts x₀, ∑ y ∈ A,
        Φ x y * couponKernel S B B' deg hB inputs outputs W segs r (index y) x =
      ∑ σ ∈ turnedSet deg st r ts x₀, ∑ τ ∈ turnedSet deg st r ts' x₀,
        levelKernel (segsKernel inputs outputs W segs) τ σ *
          ∑ x ∈ rowSet deg st r ts x₀, ∑ y ∈ A,
            gapsKernel (fun p side low up down l l' z =>
                turnBackWeight S B B' hB p side low up down z.1 l l' z.2.1 z.2.2) r σ x *
              Φ x y *
              gapsKernel (fun p across low up down i i' z =>
                turnWeight S B B' hB p across low up down z.1 i i' z.2.1 z.2.2) r (index y) τ := by
  rw [show (fun p across low up down i i' (z : GapLabels J I₀) =>
      turnWeight S B B' hB p across low up down z.1 i i' z.2.1 z.2.2) = turnAt S B B' deg hB from
      funext fun p => funext fun a => funext fun b => funext fun c => funext fun d =>
        funext fun e => funext fun f => funext fun z =>
          (turnAt_eq S B B' hB hL p a b c d e f z).symm,
    show (fun p side low up down l l' (z : GapLabels J I₀) =>
      turnBackWeight S B B' hB p side low up down z.1 l l' z.2.1 z.2.2) =
        turnBackAt S B B' deg hB from
      funext fun p => funext fun a => funext fun b => funext fun c => funext fun d =>
        funext fun e => funext fun f => funext fun z =>
          (turnBackAt_eq S B B' hB hL p a b c d e f z).symm]
  simp only [Finset.mul_sum]
  conv_rhs =>
    enter [2, σ]
    rw [Finset.sum_comm]
    enter [2, x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (s := turnedSet deg st r ts x₀)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_comm (s := turnedSet deg st r ts x₀)]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [couponKernel, Finset.sum_comm (s := turnedSet deg st r ts x₀), Finset.mul_sum]
  refine (Finset.sum_subset (Finset.subset_univ _) fun τ _ hτ => ?_).symm.trans
    (Finset.sum_congr rfl fun τ _ => ?_)
  · have : gapsKernel (turnAt S B B' deg hB) r (index y) τ = 0 := by_contra fun h =>
      hτ (mem_turnedSet_of_turn_ne_zero S B B' hB hzero hL (hindex y hy) h)
    simp [this]
  rw [Finset.mul_sum]
  refine (Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ => ?_).symm.trans
    (Finset.sum_congr rfl fun σ _ => by ring)
  have : gapsKernel (turnBackAt S B B' deg hB) r σ x = 0 := by_contra fun h =>
    hσ (mem_turnedSet_of_turnBack_ne_zero S B B' hB hzero hL hx h)
  simp [this]

end FieldTheoryResults.CouponRows

end
