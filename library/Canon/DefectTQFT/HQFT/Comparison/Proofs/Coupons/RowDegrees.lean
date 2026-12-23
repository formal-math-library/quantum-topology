/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.RowTurn
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Coupons.CellDegrees

/-!
# The degrees of a row with any morphisms at its gaps

The slits and the rim fix the degrees of the two sides at every gap of a row that is not zero,
whatever is at its gaps.  So only finitely many degrees have to be covered to turn all gaps and to
turn them back.

## Main definitions

* `FieldTheoryResults.CouponRows.IsRowFit`: the sides at the gaps have these degrees.

## Main results

* `FieldTheoryResults.CouponRows.rowWith_eq_zero`: other rows are zero.
* `FieldTheoryResults.CouponRows.rowVector_eq_sum_turnedRow_of_covered`,
  `FieldTheoryResults.CouponRows.turnedRow_eq_sum_rowVector_of_covered`: the two turns.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CenterInduction TensorCat
  TensorCat.Grading.GCentre StateSum TensorNetwork

universe u u₁ v₁ w

noncomputable section

namespace FieldTheoryResults.CouponRows

variable {J I₀ : Type*} {G : Type w} [Group G] (deg : J → G)

/-- The sides at the gaps of a row have the degrees that its slits and its rim give, and the cuts
those of their slits. -/
def IsRowFit (r : RimLabels J) (ts : List (G × J × J)) (x : RowLabels J I₀) : Prop :=
  (deg x.firstLow)⁻¹ = (deg r.bottomLeft)⁻¹ * (deg r.leftSide)⁻¹ ∧
    (deg x.firstUp, deg x.firstDown) = slotsDegrees deg r ts ∧
    ∀ i : Fin ts.length, deg (x.slot i).cut = ts[i].1 ∧
      (deg (x.slot i).nextUp, deg (x.slot i).nextLow) = slotsDegrees deg r (ts.drop (i + 1))

/-- The two sides at a gap multiply to the side after the slits before it. -/
theorem slotsDegrees_mul (r : RimLabels J) : ∀ ts : List (G × J × J),
    (slotsDegrees deg r ts).1 * (slotsDegrees deg r ts).2 =
      cellsDegree deg ts (deg r.topRight * deg r.rightSide * deg r.bottomRight)
  | [] => rfl
  | t :: ts => by
    rw [slotsDegrees, cellsDegree, ← slotsDegrees_mul r ts]
    simp [mul_assoc]

theorem isRowFit_setGaps (r : RimLabels J) (ts : List (G × J × J)) (x₀ : RowSlot J I₀)
    (x : RowIndex J I₀ ts.length) (p : GapLabels J I₀ × (Fin ts.length → GapLabels J I₀)) :
    IsRowFit deg r ts ((setGaps x p).labels x₀) ↔ IsRowFit deg r ts (x.labels x₀) := by
  simp [IsRowFit, setGaps, setAcross, RowIndex.labels, slotsOfFin]

variable {deg}

/-- The degrees that the inner sides of a covered row cover between a side and a cut. -/
theorem covers_slotsDegrees {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] {γ : Grading G C} {S : J → C}
    (r : RimLabels J) : ∀ (ts : List (G × J × J)), IsSlotsCovered deg r γ S ts →
      ∀ i : Fin ts.length,
        Graded.Covers γ deg S ((slotsDegrees deg r (ts.drop (i + 1))).2 * ts[i].1⁻¹)
  | [], _, i => i.elim0
  | _ :: _, h, ⟨0, _⟩ => h.1.2.1
  | _ :: ts, h, ⟨i + 1, hi⟩ => covers_slotsDegrees (k := k) r ts h.2 ⟨i, Nat.lt_of_succ_lt_succ hi⟩

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} (S S' : J → C)
  (D : ∀ j, TraceDual tr (S j) (S' j))
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)]
  (hS : ∀ j, γ.component (deg j) (S j)) (hL : Graded.IsLabelFamily k γ deg S)
  (hinv : ∀ j, Graded.Covers γ deg S (deg j)⁻¹)

include hL hinv in
/-- A slit in front of a morphism at the gap after it that is not zero fixes the degrees of the
sides before it. -/
theorem deg_eq_of_slotWith_ne_zero (hi lo up down : J) (x : RowSlot J I₀) (g : GapHom S S' x)
    (h : slotWith S S' D B B' hi lo up down x g ≠ 0) :
    deg up = deg x.nextUp * deg x.nextLow * (deg x.cut)⁻¹ * deg hi ∧
      deg down = (deg lo)⁻¹ * deg x.cut := by
  have hS' := hL.dual S' D hinv
  by_cases h₁ : deg up = deg x.upRight * deg hi
  swap
  · have := γ.eq_zero_of_ne h₁ (hL.mem up) (γ.tensor_mem (hL.mem x.upRight) (hL.mem hi))
      (vec012 S S' D B B' x.upRight up hi (x.state 0))
    exact absurd (by simp [slotWith, node, this, monoidalComp]) h
  by_cases h₂ : deg down = (deg lo)⁻¹ * deg x.cut
  swap
  · have := γ.eq_zero_of_ne h₂ (hL.mem down) (γ.tensor_mem (hS'.mem lo) (hL.mem x.cut))
      (vec021 S S' D B B' lo x.cut down (x.state 1))
    exact absurd (by simp [slotWith, this, monoidalComp]) h
  by_cases h₃ : deg x.upRight = deg x.nextUp * deg x.nextLow * (deg x.cut)⁻¹
  swap
  · have := γ.eq_zero_of_ne h₃ (hL.mem x.upRight)
      (γ.tensor_mem (γ.tensor_mem (hL.mem x.nextUp) (hL.mem x.nextLow)) (hS'.mem x.cut)) g
    exact absurd (by simp [slotWith, node, this, monoidalComp]) h
  exact ⟨by rw [h₁, h₃], h₂⟩

include hL hinv in
/-- A part of a row that is not zero fixes the degrees at its gaps. -/
theorem deg_eq_of_slotsWith_ne_zero (r : RimLabels J) {X : C} (e : ∀ u d, S u ⊗ S d ⟶ X)
    (he : ∀ u d, (deg u, deg d) ≠ slotsDegrees deg r [] → e u d = 0) :
    ∀ (ts : List (G × J × J)) (x : ℕ → RowSlot J I₀) (g : ∀ i : Fin ts.length, GapHom S S' (x i))
      (up down : J), slotsWith S S' D B B' hR hS ts x g e up down ≠ 0 →
      (deg up, deg down) = slotsDegrees deg r ts ∧ ∀ i : Fin ts.length, deg (x i).cut = ts[i].1 ∧
        (deg (x i).nextUp, deg (x i).nextLow) = slotsDegrees deg r (ts.drop (i + 1))
  | [], _, _, up, down, h => ⟨by_contra fun h' => h (he up down h'), fun i => i.elim0⟩
  | t :: ts, x, g, up, down, h => by
    simp only [slotsWith] at h
    have hc : deg (x 0).cut = t.1 := by_contra fun hc =>
      h (by simp [cutIota, hc]; exact comp_zero)
    have hs : slotsWith S S' D B B' hR hS ts (fun i => x (i + 1)) (fun i => g i.succ) e
        (x 0).nextUp (x 0).nextLow ≠ 0 := fun hs => h (by simp [hs]; exact comp_zero)
    obtain ⟨e₁, e₂⟩ := deg_eq_of_slotsWith_ne_zero r e he ts _ _ _ _ hs
    obtain ⟨hu, hd⟩ := deg_eq_of_slotWith_ne_zero S S' D B B' hL hinv _ _ up down (x 0) _
      fun h0 => h (by rw [h0]; exact zero_comp)
    refine ⟨?_, Fin.cases ⟨hc, e₁⟩ e₂⟩
    simp only [slotsDegrees, ← e₁, hu, hd, hc, mul_assoc]

variable [DecidableEq J]

include hL hinv in
/-- **A row with any morphisms at its gaps is zero unless the degrees fit.** -/
theorem rowWith_eq_zero (r : RimLabels J) (ts : List (G × J × J)) (x : RowLabels J I₀)
    (g₀ : S r.topLeft ⟶ (S x.firstUp ⊗ S x.firstDown) ⊗ S' x.firstLow)
    (g : ∀ i : Fin ts.length, GapHom S S' (x.slot i)) (h : ¬ IsRowFit deg r ts x) :
    rowWith S S' D B B' hR hS r ts x g₀ g = 0 := by
  have hS' := hL.dual S' D hinv
  unfold rowWith
  by_cases hl : (deg x.firstLow)⁻¹ = (deg r.bottomLeft)⁻¹ * (deg r.leftSide)⁻¹
  swap
  · have := γ.eq_zero_of_ne hl (hS'.mem x.firstLow)
      (γ.tensor_mem (hS'.mem r.bottomLeft) (hS'.mem r.leftSide))
      (vec210 S S' D B B' r.leftSide x.firstLow r.bottomLeft (x.state 2))
    rw [this]
    simp
  by_contra hne
  refine h ⟨hl, deg_eq_of_slotsWith_ne_zero S S' D B B' hR hS hL hinv r
    (rowEnd S S' D B B' r (x.state 3)) (fun u d hud => ?_) ts x.slot g x.firstUp x.firstDown
    fun h0 => hne (by rw [h0]; simp)⟩
  simp only [rowEnd]
  split
  · next hd =>
    have := γ.eq_zero_of_ne (fun e => hud (Prod.ext e (congrArg deg hd)))
      (hL.mem u) (γ.tensor_mem (hL.mem r.topRight) (hL.mem r.rightSide))
      (vec012 S S' D B B' r.topRight u r.rightSide (x.state 3))
    rw [this]
    simp
  · rfl

variable [Fintype J] [Fintype I₀]

include hL hinv in
/-- A change of the gaps of a row that does not fit is a sum of zeros. -/
theorem rowOf_eq_sum_of_not_isRowFit (F H : GapTree S S' (I₀ := I₀))
    (w : J → J → J → J → J → I₀ → I₀ → GapLabels J I₀ → k) (r : RimLabels J)
    (ts : List (G × J × J)) (x₀ : RowSlot J I₀) (x : RowIndex J I₀ ts.length)
    (h : ¬ IsRowFit deg r ts (x.labels x₀)) :
    rowOf S S' D B B' hR hS F r ts (x.labels x₀) =
      ∑ y, gapsKernel w r x y • rowOf S S' D B B' hR hS H r ts (y.labels x₀) := by
  rw [rowOf, rowWith_eq_zero S S' D B B' hR hS hL hinv r ts _ _ _ h]
  refine (Finset.sum_eq_zero fun y _ => ?_).symm
  by_cases hy : setGaps x (gapsOf y) = y
  · rw [rowOf, rowWith_eq_zero S S' D B B' hR hS hL hinv r ts _ _ _
      (fun h' => h ((isRowFit_setGaps deg r ts x₀ x (gapsOf y)).1 (by rwa [hy])))]
    exact smul_zero _
  · rw [gapsKernel, if_neg hy]
    exact zero_smul k _

variable (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hsep : ∀ {X Y : C} (y y' : Y ⟶ X),
    (∀ g : X ⟶ Y, tr X (g ≫ y) = tr X (g ≫ y')) → y = y')

include hL hinv hcyc hsep

/-- **A row in turned rows**, when the sides from the bottom to the top have covered degrees. -/
theorem rowVector_eq_sum_turnedRow_of_covered (r : RimLabels J) (ts : List (G × J × J))
    (hc : ∀ ts', ts' <:+ ts → Graded.Covers γ deg S
      (cellsDegree deg ts' (deg r.topRight * deg r.rightSide * deg r.bottomRight)))
    (x₀ : RowSlot J I₀) (x : RowIndex J I₀ ts.length) :
    rowVector S S' D B B' hR hS r ts (x.labels x₀) =
      ∑ y, gapsKernel (turnAt S B B' deg hB) r x y •
        turnedRow S S' D B B' hR hS r ts (y.labels x₀) := by
  by_cases h : IsRowFit deg r ts (x.labels x₀)
  · obtain ⟨-, h₀, h₁⟩ := h
    have key : ∀ ts' : List (G × J × J), ts' <:+ ts → ∀ u d : J,
        (deg u, deg d) = slotsDegrees deg r ts' → Graded.Covers γ deg S (deg u * deg d) := by
      intro ts' ht u d e
      obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
      simp only at e₁ e₂
      rw [e₁, e₂, slotsDegrees_mul]
      exact hc ts' ht
    refine rowVector_eq_sum_turnedRow S S' D B B' hR hS hB hcyc hsep hL r ts x₀ x
      (key ts (List.suffix_refl ts) _ _ h₀) fun i => ?_
    have := (h₁ i).2
    simp only [RowIndex.labels, slotsOfFin, dif_pos i.isLt] at this
    exact key _ (List.drop_suffix _ _) _ _ this
  · rw [rowVector_eq_rowOf]
    exact rowOf_eq_sum_of_not_isRowFit S S' D B B' hR hS hL hinv _ _ _ r ts x₀ x h

/-- **A turned row in rows**, when the row is covered. -/
theorem turnedRow_eq_sum_rowVector_of_covered (r : RimLabels J) (ts : List (G × J × J))
    (hc : IsRowCovered deg r γ S ts) (x₀ : RowSlot J I₀) (x : RowIndex J I₀ ts.length) :
    turnedRow S S' D B B' hR hS r ts (x.labels x₀) =
      ∑ y, gapsKernel (turnBackAt S B B' deg hB) r x y •
        rowVector S S' D B B' hR hS r ts (y.labels x₀) := by
  by_cases h : IsRowFit deg r ts (x.labels x₀)
  · obtain ⟨hl, h₀, h₁⟩ := h
    obtain ⟨-, hc₁, -, hc₂⟩ := hc
    obtain ⟨-, e₂⟩ := Prod.ext_iff.1 h₀
    simp only [RowIndex.labels] at e₂ hl
    refine turnedRow_eq_sum_rowVector S S' D B B' hR hS hB hcyc hsep hL hinv r ts x₀ x
      (by rw [e₂, hl]; exact hc₁) fun i => ?_
    obtain ⟨hcut, hnext⟩ := h₁ i
    obtain ⟨-, e₂'⟩ := Prod.ext_iff.1 hnext
    simp only [RowIndex.labels, slotsOfFin, dif_pos i.isLt] at hcut e₂'
    rw [e₂', hcut]
    exact covers_slotsDegrees (k := k) r ts hc₂ i
  · simp only [rowVector_eq_rowOf]
    exact rowOf_eq_sum_of_not_isRowFit S S' D B B' hR hS hL hinv _ _ _ r ts x₀ x h

end FieldTheoryResults.CouponRows

end
