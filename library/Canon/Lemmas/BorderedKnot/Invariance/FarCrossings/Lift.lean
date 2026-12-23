/-
The operations of a crossing below and above a far one.
-/
import Canon.Lemmas.BorderedKnot.Invariance.FarCrossings.Passing

/-!
# Operations lifted past a far crossing

The operations of a crossing on inputs without weight at a far crossing are the same whether the
inputs pass the far crossing first or the outputs pass it afterwards.  The rules see only the
counts at the two positions of the crossing, which the far one does not change.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.CrossingLocal.lift_nil`, `BorderedKnot.CrossingLocal.lift_one`,
  `BorderedKnot.CrossingLocal.lift_two`: no input, one input and two inputs.
-/

namespace BorderedKnot.CrossingLocal

open SliceState SliceAlgebra

attribute [local instance] Classical.propDecidable

variable {m k i j : ℕ} {S : Finset ℕ} {W W' : ℕ → ℕ} {E : Finset ℕ}
variable {A A' A₁ A₁' : CrossingState m k j} {B B' B₀ B₀' : CrossingState m k i}

/-- The count at a position of a crossing is not changed by a far one. -/
theorem countFrom_middle (hf : IsFar i j) (h : IsSquare A B B₀ A₁) {t : ℕ}
    (ht : t = i ∨ t = i + 1) : countFrom B.upper.1 t = countFrom B₀.upper.1 t := by
  rw [h.middle, h.top]
  refine OutOK.countFrom_lower A ?_ ?_ <;> rcases hf with e | e <;> omega

/-- The gaps at a crossing are not changed by a far one. -/
theorem gaps_middle (hf : IsFar i j) (h : IsSquare A B B₀ A₁) (h' : IsSquare A' B' B₀' A₁') :
    gapI (windowAt i B.upper.1) (windowAt i B'.upper.1) =
        gapI (windowAt i B₀.upper.1) (windowAt i B₀'.upper.1) ∧
      gapJ (windowAt i B.upper.1) (windowAt i B'.upper.1) =
        gapJ (windowAt i B₀.upper.1) (windowAt i B₀'.upper.1) := by
  simp only [gapI, gapJ, atMid_windowAt,
    show ∀ v, (windowAt i v).above = countFrom v (i + 1) from fun _ => rfl,
    countFrom_middle hf h (Or.inl rfl), countFrom_middle hf h' (Or.inl rfl),
    countFrom_middle hf h (Or.inr rfl), countFrom_middle hf h' (Or.inr rfl)]
  exact ⟨trivial, trivial⟩

/-- The rule with one input is the same before and after a far crossing. -/
theorem hasOne_iff (hf : IsFar i j) (h : IsSquare A B B₀ A₁) (h' : IsSquare A' B' B₀' A₁') :
    HasOne B B' W ↔ HasOne B₀ B₀' W := by
  have h1 := fitsWindow_upper B'
  have h2 := fitsWindow_upper B₀'
  rw [h'.corner] at h2
  obtain ⟨e1, e2⟩ := gaps_middle hf h h'
  simp only [HasOne, OneInput, e1, e2, h1, h2, true_and, h.corner, h'.corner]

/-- The rule that removes a generator is the same before and after a far crossing. -/
theorem hasRemoving_iff (hf : IsFar i j) (b : Bool) (h : IsSquare A B B₀ A₁)
    (h' : IsSquare A' B' B₀' A₁') :
    HasRemoving b B B' W ↔ HasRemoving b B₀ B₀' W := by
  have h1 := fitsWindow_upper B'
  have h2 := fitsWindow_upper B₀'
  obtain ⟨e1, e2⟩ := gaps_middle hf h h'
  rw [h'.corner] at h2
  simp only [HasRemoving, Removing, h.corner, h'.corner, h1, h2, true_and]
  rw [and_congr_right_iff]
  intro _
  cases b <;> cases B'.corner <;> simp only [e1, e2]

/-- The rule with two inputs is the same before and after a far crossing. -/
theorem hasTwo_iff (hf : IsFar i j) (h : IsSquare A B B₀ A₁) (h' : IsSquare A' B' B₀' A₁')
    (Z : CrossingState m k j) :
    HasTwo B Z.lower B' W W' ↔ HasTwo B₀ Z.upper B₀' W W' := by
  have h1 := fitsWindow_upper B'
  have h2 := fitsWindow_upper B₀'
  rw [h'.corner] at h2
  have hZ : ∀ t, t = i ∨ t = i + 1 → countFrom Z.lower.1 t = countFrom Z.upper.1 t :=
    fun t ht => OutOK.countFrom_lower Z (by rcases hf with e | e <;> omega)
      (by rcases hf with e | e <;> omega)
  simp only [HasTwo, TwoInput, gapI, gapJ, atMid_windowAt,
    show ∀ v, (windowAt i v).above = countFrom v (i + 1) from fun _ => rfl,
    countFrom_middle hf h (Or.inl rfl), countFrom_middle hf h' (Or.inl rfl),
    countFrom_middle hf h (Or.inr rfl), countFrom_middle hf h' (Or.inr rfl),
    hZ i (Or.inl rfl), hZ (i + 1) (Or.inr rfl), h1, h2, h.corner, h'.corner, true_and]

/-- A weight without values at a far crossing stays one below a crossing. -/
theorem isClear_out (hf : IsFar i j) (hc : IsClear j W E) :
    IsClear j (outWeight i B B' W) (E.image (Equiv.swap i (i + 1))) := by
  have hne : j ≠ i ∧ j ≠ i + 1 ∧ j + 1 ≠ i ∧ j + 1 ≠ i + 1 := by rcases hf with e | e <;> omega
  refine ⟨by simp [outWeight, hne, hc.left_weight], ?_, fun e => ?_, fun e => ?_⟩
  · simp only [outWeight, if_neg hne.2.2.1, if_neg hne.2.2.2, hc.right_weight]
  all_goals obtain ⟨t, ht, e⟩ := Finset.mem_image.1 e
  all_goals rw [← Equiv.eq_symm_apply, Equiv.symm_swap] at e
  · rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2.1] at e
    exact hc.left_gens (e ▸ ht)
  · rw [Equiv.swap_apply_of_ne_of_ne hne.2.2.1 hne.2.2.2] at e
    exact hc.right_gens (e ▸ ht)

/-- Raising at a position of a crossing keeps a weight without values at a far one. -/
theorem isClear_raise (hf : IsFar i j) (b : Bool) (hc : IsClear j W E) :
    IsClear j (SlicePure.raise (side i b) W) (E.erase (side i b)) := by
  have hne : j ≠ side i b ∧ j + 1 ≠ side i b := by
    rcases hf with e | e <;> cases b <;> simp [side] <;> omega
  exact ⟨by simp [SlicePure.raise, hne.1, hc.left_weight],
    by simp [SlicePure.raise, hne.2, hc.right_weight],
    fun e => hc.left_gens (Finset.mem_of_mem_erase e),
    fun e => hc.right_gens (Finset.mem_of_mem_erase e)⟩

/-- An output passes a far crossing between equal corners and to no other. -/
theorem extend_pass_termOut (hf : IsFar i j) (q : Bool) (h : IsSquare A B B₀ A₁)
    (h' : IsSquare A' B' B₀' A₁') (hok : OutOK B₀ B₀' W) (hE : E ⊆ S ∩ Finset.Icc 1 m)
    (hc : IsClear j W E) :
    extend (fun u => kindOp q _ A₁ [u] A₁') (termOut S i B₀ B₀' W E) =
      if A.corner = A'.corner then
        renamePoints (image_swap_comm hf S) (termOut _ i B B' W E) else 0 := by
  have hP : Possible m A₁.upper.1 A₁'.upper.1 (outWeight i B₀ B₀' W) := by
    rw [h.middle', h'.middle']
    exact hok.possible
  rw [termOut, ← h.middle', ← h'.middle',
    extend_kindOp_pass q A₁ A₁' hP (image_swap_subset B₀.2.1 hE) (isClear_out hf hc),
    h.corner', h'.corner']
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  rw [termOut, renamePoints_dataElem, h.bottom hf, h'.bottom hf]
  have hW : outWeight i B₀ B₀' W = outWeight i B B' W := by
    funext t
    simp only [outWeight, h.corner, h'.corner]
  rw [hW]

/-- The points of the upward set passed by a far exchange. -/
theorem subset_image_swap (hE : E ⊆ S ∩ Finset.Icc 1 m) (hc : IsClear j W E) :
    E ⊆ S.image (Equiv.swap j (j + 1)) ∩ Finset.Icc 1 m := fun t ht => by
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 (hE ht)
  exact Finset.mem_inter.2 ⟨Finset.mem_image.2 ⟨t, h1, Equiv.swap_apply_of_ne_of_ne
    (fun e => hc.left_gens (e ▸ ht)) fun e => hc.right_gens (e ▸ ht)⟩, h2⟩

/-- One input of a positive crossing, lifted past a far crossing. -/
theorem lift_one_positive (hf : IsFar i j) (q : Bool) (h : IsSquare A B B₀ A₁)
    (h' : IsSquare A' B' B₀' A₁') (hP : Possible m A.upper.1 A'.upper.1 W)
    (hE : E ⊆ S ∩ Finset.Icc 1 m) (hc : IsClear j W E) :
    renamePoints (image_swap_comm hf S) (extend (fun u => kindOp true _ B [u] B')
        (extend (fun u => kindOp q S A [u] A') (dataElem S A.upper A'.upper W E))) =
      extend (fun u => kindOp q _ A₁ [u] A₁')
        (extend (fun u => kindOp true S B₀ [u] B₀') (dataElem S A.upper A'.upper W E)) := by
  simp only [kindOp_true]
  rw [extend_kindOp_pass q A A' hP hE hc]
  have hP0 : Possible m B₀.upper.1 B₀'.upper.1 W := by
    rw [h.top, h'.top]
    exact hP
  rw [extend_op_single hP hE B₀ B₀', if_pos (And.intro h.top.symm h'.top.symm)]
  simp only [oneTerms, map_add, map_sum, apply_ite (extend _), map_zero]
  have hone : (if HasOne B₀ B₀' W then extend (fun u => kindOp q _ A₁ [u] A₁')
      (termOut S i B₀ B₀' W E) else 0) = if A.corner = A'.corner then
        (if HasOne B B' W then renamePoints (image_swap_comm hf S) (termOut _ i B B' W E) else 0)
      else 0 := by
    by_cases h1 : HasOne B₀ B₀' W
    · rw [if_pos h1, extend_pass_termOut hf q h h' (outOK_oneInput hP0 h1) hE hc]
      simp only [(hasOne_iff hf h h').2 h1, if_true]
    · simp only [h1, mt (hasOne_iff hf h h').1 h1, if_false, ite_self]
  have hrem : ∀ b, (if side i b ∈ E ∧ HasRemoving b B₀ B₀' W then
      extend (fun u => kindOp q _ A₁ [u] A₁')
        (termOut S i B₀ B₀' (SlicePure.raise (side i b) W) (E.erase (side i b))) else 0) =
      if A.corner = A'.corner then (if side i b ∈ E ∧ HasRemoving b B B' W then
        renamePoints (image_swap_comm hf S)
          (termOut _ i B B' (SlicePure.raise (side i b) W) (E.erase (side i b))) else 0)
      else 0 := fun b => by
    by_cases h1 : side i b ∈ E ∧ HasRemoving b B₀ B₀' W
    · simp only [h1, and_self, if_true, (hasRemoving_iff hf b h h').2 h1.2,
        extend_pass_termOut hf q h h' (outOK_removing h1.2.1 hP0 h1.2.2)
          ((Finset.erase_subset _ _).trans hE) (isClear_raise hf b hc)]
    · simp only [h1, show ¬ (side i b ∈ E ∧ HasRemoving b B B' W) from
        fun e => h1 ⟨e.1, (hasRemoving_iff hf b h h').1 e.2⟩, if_false, ite_self]
  simp only [hone, hrem]
  by_cases hA : A.corner = A'.corner
  · simp only [hA, if_true]
    rw [← h.middle, ← h'.middle,
      extend_op_single ?_ (subset_image_swap hE hc) B B', if_pos (And.intro rfl rfl), oneTerms]
    · simp only [map_add, map_sum, apply_ite (renamePoints (image_swap_comm hf S)), map_zero]
    · rw [h.middle, h'.middle]
      exact possible_lower hA hP
  · simp only [hA, if_false, map_zero, Finset.sum_const_zero, add_zero]

/-- One input, lifted past a far crossing. -/
theorem lift_one (hf : IsFar i j) (p q : Bool) (h : IsSquare A B B₀ A₁)
    (h' : IsSquare A' B' B₀' A₁') (hP : Possible m A.upper.1 A'.upper.1 W)
    (hE : E ⊆ S ∩ Finset.Icc 1 m) (hc : IsClear j W E) :
    renamePoints (image_swap_comm hf S) (extend (fun u => kindOp p _ B [u] B')
        (extend (fun u => kindOp q S A [u] A') (dataElem S A.upper A'.upper W E))) =
      extend (fun u => kindOp q _ A₁ [u] A₁')
        (extend (fun u => kindOp p S B₀ [u] B₀') (dataElem S A.upper A'.upper W E)) := by
  cases p
  swap
  · exact lift_one_positive hf q h h' hP hE hc
  have hP' : Possible m A'.upper.1 A.upper.1 W :=
    ⟨fun t => by rw [abs_sub_comm]; exact hP.min_le t, fun t => by
      have e := hP.parity t
      rw [Int.even_iff] at e ⊢
      omega, hP.support⟩
  have e := congrArg opposite (lift_one_positive hf (!q) h' h hP' hE hc)
  rw [← renamePoints_opposite, ← extend_kindOp_not, ← extend_kindOp_not, ← extend_kindOp_not,
    ← extend_kindOp_not, opposite_dataElem, Bool.not_not] at e
  exact e

/-- No input of a positive crossing, lifted past a far crossing. -/
theorem lift_nil_positive (hf : IsFar i j) (q : Bool) (h : IsSquare A B B₀ A₁)
    (h' : IsSquare A' B' B₀' A₁') :
    renamePoints (image_swap_comm hf S) (if A = A' then kindOp true _ B [] B' else 0) =
      extend (fun u => kindOp q _ A₁ [u] A₁') (kindOp true S B₀ [] B₀') := by
  simp only [kindOp_true, op_nil, h.corner, h'.corner]
  by_cases hA : A = A'
  · subst hA
    rw [if_pos rfl, show B.upper = B'.upper from h.middle.trans h'.middle.symm,
      show B₀.upper = B₀'.upper from h.top.trans h'.top.symm]
    by_cases hn : NoInput B.corner ∧ B'.corner = .south
    · rw [if_pos ⟨hn.1, hn.2, rfl⟩, if_pos ⟨hn.1, hn.2, rfl⟩]
      have hok : OutOK B₀ B₀' fun _ => 0 := outOK_noInput (h.corner ▸ hn.1)
        (h'.corner.trans hn.2) (h.top.trans h'.top.symm)
      have e := extend_pass_termOut hf q h h' hok (S := S) (Finset.empty_subset _)
        ⟨rfl, rfl, Finset.notMem_empty _, Finset.notMem_empty _⟩
      rw [if_pos rfl] at e
      exact e.symm
    · rw [if_neg fun e => hn ⟨e.1, e.2.1⟩, if_neg fun e => hn ⟨e.1, e.2.1⟩, map_zero, map_zero]
  · rw [if_neg hA, map_zero]
    split_ifs with hn
    swap
    · rw [map_zero]
    have hc : ¬ A.corner = A'.corner := fun e => hA (Subtype.ext (Prod.ext e
      (h.top.symm.trans (hn.2.2.trans h'.top))))
    have hok : OutOK B₀ B₀' fun _ => 0 := outOK_noInput (h.corner ▸ hn.1)
      (h'.corner.trans hn.2.1) hn.2.2
    have e := extend_pass_termOut hf q h h' hok (S := S) (Finset.empty_subset _)
      ⟨rfl, rfl, Finset.notMem_empty _, Finset.notMem_empty _⟩
    rw [if_neg hc] at e
    exact e.symm

/-- No input, lifted past a far crossing. -/
theorem lift_nil (hf : IsFar i j) (p q : Bool) (h : IsSquare A B B₀ A₁)
    (h' : IsSquare A' B' B₀' A₁') :
    renamePoints (image_swap_comm hf S) (if A = A' then kindOp p _ B [] B' else 0) =
      extend (fun u => kindOp q _ A₁ [u] A₁') (kindOp p S B₀ [] B₀') := by
  cases p
  swap
  · exact lift_nil_positive hf q h h'
  have e := congrArg opposite (lift_nil_positive (S := S) hf (!q) h' h)
  rw [← renamePoints_opposite, apply_ite opposite, map_zero, ← extend_kindOp_not,
    ← kindOp_not, ← kindOp_not, Bool.not_not] at e
  simpa [eq_comm (a := A)] using e

/-- The weights of an input are at one point. -/
def IsPointWeight (W : ℕ → ℕ) : Prop :=
  ∃ t, ∀ u, u ≠ t → W u = 0

/-- Two inputs with weights on the same side of a crossing give nothing. -/
theorem kindOp_two_eq_zero (X Y : CrossingState m k i) (a b : PureElement m k S)
    (h : a.weight i = 0 ∧ b.weight i = 0 ∨ a.weight (i + 1) = 0 ∧ b.weight (i + 1) = 0) :
    kindOp true S X [a, b] Y = 0 := by
  simp only [kindOp_true, positiveCrossing]
  split_ifs
  swap
  · rfl
  simp only [crossingTwo]
  rw [if_neg]
  rintro ⟨-, -, -, h1, h2⟩
  simp only [ne_eq, compare_eq_iff_eq] at h1
  rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    simp only [e1, e2, add_zero, compare_eq_iff_eq, compare_lt_iff_lt,
      compare_gt_iff_gt] at h1 h2 <;>
    rcases h2 with ⟨h2, h3⟩ | ⟨h2, -⟩
  all_goals first
    | omega
    | (apply h3; rw [compare_lt_iff_lt.2 (by omega), compare_lt_iff_lt.2 (by omega)])
    | (apply h3; rw [compare_gt_iff_gt.2 (by omega), compare_gt_iff_gt.2 (by omega)])

/-- A corner that fits at both ends of two point inputs, and not between them, leaves no
operation with two inputs. -/
theorem kindOp_two_eq_zero_of_not_fits (a b : PureElement m k S)
    (ha : IsPointWeight a.weight) (hb : IsPointWeight b.weight)
    (hca : IsClear j a.weight a.gens) (hcb : IsClear j b.weight b.gens)
    (hl : a.left = A.upper) (hab : b.left = a.right) (hr : b.right = A'.upper)
    (hA : A.corner = A'.corner) (hn : ¬ A.corner.Fits j a.right.1)
    (X Y : CrossingState m k i) : kindOp true S X [a, b] Y = 0 := by
  have hfit : A.corner.Fits j a.left.1 := hl ▸ A.2.2
  have hfit' : A.corner.Fits j b.right.1 := by
    rw [hA, hr]
    exact A'.2.2
  have hPa := possible_weight a
  have hPb := possible_weight b
  obtain ⟨e1, e2⟩ := countFrom_of_clear hPa hca
  rw [hab] at hPb
  obtain ⟨e3, e4⟩ := countFrom_of_clear hPb hcb
  have s1 := fun v : Finset ℕ => countFrom_eq_succ_add_ind v j
  have s2 := fun v : Finset ℕ => countFrom_eq_succ_add_ind v (j + 1)
  have s0 := fun v : Finset ℕ => countFrom_eq_succ_add_ind v (j - 1)
  rw [Nat.sub_add_cancel A.2.1.1] at s0
  have hind : ∀ (v : Finset ℕ) (t : ℕ), t ∈ v ↔ ind v t = 1 := fun v t => by
    simp only [ind]
    split_ifs <;> simp_all
  have hind' : ∀ (v : Finset ℕ) (t : ℕ), ind v t = 0 ∨ ind v t = 1 := fun v t => by
    simp only [ind]
    split_ifs <;> simp
  have hmid : j ∈ a.left.1 ↔ j ∈ a.right.1 := by
    rw [hind, hind]
    have := s1 a.left.1
    have := s1 a.right.1
    omega
  obtain ⟨t, ht⟩ := ha
  obtain ⟨t', ht'⟩ := hb
  have hwa := hPa.min_le
  have hwb := hPb.min_le
  have key : a.weight (j - 1) ≠ 0 ∧ b.weight (j - 1) ≠ 0 ∨
      a.weight (j + 2) ≠ 0 ∧ b.weight (j + 2) ≠ 0 := by
    cases hq : A.corner <;> rw [hq] at hfit hfit' hn <;>
      simp only [Corner.Fits] at hfit hfit' hn
    · exact absurd (hmid.1 hfit) hn
    · exact absurd (fun e => hfit (hmid.2 e)) hn
    · refine Or.inl ⟨fun e => ?_, fun e => ?_⟩
      · have h0 := hwa (j - 1)
        rw [e, Nat.cast_zero, abs_nonpos_iff] at h0
        refine hn ⟨fun e' => hfit.1 (hmid.2 e'), ?_⟩
        simp only [hind] at hfit ⊢
        have := s0 a.left.1
        have := s0 a.right.1
        have := hind' a.right.1 (j - 1)
        omega
      · have h0 := hwb (j - 1)
        rw [e, Nat.cast_zero, abs_nonpos_iff] at h0
        refine hn ⟨fun e' => hfit.1 (hmid.2 e'), ?_⟩
        simp only [hind] at hfit' ⊢
        have := s0 b.right.1
        have := s0 a.right.1
        omega
    · refine Or.inr ⟨fun e => ?_, fun e => ?_⟩
      · have h0 := hwa (j + 2)
        rw [e, Nat.cast_zero, abs_nonpos_iff] at h0
        refine hn ⟨fun e' => hfit.1 (hmid.2 e'), ?_⟩
        simp only [hind] at hfit ⊢
        have := s2 a.left.1
        have := s2 a.right.1
        simp only [Nat.add_assoc, Nat.reduceAdd] at *
        omega
      · have h0 := hwb (j + 2)
        rw [e, Nat.cast_zero, abs_nonpos_iff] at h0
        refine hn ⟨fun e' => hfit.1 (hmid.2 e'), ?_⟩
        simp only [hind] at hfit' ⊢
        have := s2 b.right.1
        have := s2 a.right.1
        simp only [Nat.add_assoc, Nat.reduceAdd] at *
        omega
  refine kindOp_two_eq_zero X Y a b ?_
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain rfl : j - 1 = t := by_contra fun e => h1 (ht _ e)
    obtain rfl : j - 1 = t' := by_contra fun e => h2 (ht' _ e)
    by_cases e : i = j - 1
    · exact Or.inr ⟨ht _ (by omega), ht' _ (by omega)⟩
    · exact Or.inl ⟨ht _ e, ht' _ e⟩
  · obtain rfl : j + 2 = t := by_contra fun e => h1 (ht _ e)
    obtain rfl : j + 2 = t' := by_contra fun e => h2 (ht' _ e)
    by_cases e : i = j + 2
    · exact Or.inr ⟨ht _ (by omega), ht' _ (by omega)⟩
    · exact Or.inl ⟨ht _ e, ht' _ e⟩

/-- Two inputs given by data of a positive crossing. -/
theorem extend_op_two {x z y : IdemState m k} {E' : Finset ℕ} (hP : Possible m x.1 z.1 W)
    (hP' : Possible m z.1 y.1 W') (hE : E ⊆ S ∩ Finset.Icc 1 m)
    (hE' : E' ⊆ S ∩ Finset.Icc 1 m) (X Y : CrossingState m k i) (hx : x = X.upper)
    (hy : y = Y.upper) :
    extend (fun u => extend (fun v => (positiveCrossing m k S i).op X [u, v] Y)
        (dataElem S z y W' E')) (dataElem S x z W E) = twoTerms S X z Y W W' E E' := by
  rcases ofData_cases (S := S) hP' hE' with ⟨hv, e⟩ | ⟨p, e, h1, h2, h3, h4⟩
  · simp only [dataElem, e, ofOption, map_zero]
    rw [show (extend fun _ : PureElement m k S =>
        (0 : SliceAlgebra m k (S.image (Equiv.swap i (i + 1))))) = 0 from
      ext_basisElem fun u => by simp, LinearMap.zero_apply]
    subst hx hy
    exact (twoTerms_eq_zero hP hP' (Or.inr hv)).symm
  · rw [dataElem, dataElem, e, show ofOption (some p) = basisElem p from rfl]
    simp only [extend_basisElem]
    rw [extend_op_first hP hE p X Y, if_pos ⟨hx, h1, h2.trans hy⟩, h3, h4]

/-- The linear extension in two inputs at an element, as a bilinear map. -/
theorem extend_extend_apply {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {T : Finset ℕ}
    (f : PureElement m k T → PureElement m k T → V) (u v : SliceAlgebra m k T) :
    extend (fun a => extend (f a) v) u = extend (fun a => extend (f a)) u v :=
  (LinearMap.congr_fun (f := (extend fun a => extend (f a)).flip v)
    (g := extend fun a => extend (f a) v) (ext_basisElem fun a => by simp) u).symm

/-- The linear extension in two inputs turned round. -/
theorem extend_two_opposite (p : Bool) (X Y : CrossingState m k i) (u v : SliceAlgebra m k S) :
    extend (fun a => extend (fun b => kindOp (!p) S Y [a, b] X) (opposite u)) (opposite v) =
      opposite (extend (fun a => extend (fun b => kindOp p S X [a, b] Y) v) u) := by
  rw [extend_extend_apply, extend_extend_apply]
  induction u using SliceAlgebra.induction_linear with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']
  | single a r =>
    induction v using SliceAlgebra.induction_linear with
    | zero => simp
    | add v v' hv hv' => simp only [map_add, LinearMap.add_apply, hv, hv']
    | single b s =>
      simp only [map_smul, LinearMap.smul_apply, SliceAlgebra.opposite, extend_basisElem]
      rw [show kindOp (!p) S Y [b.opposite, a.opposite] X = _ from kindOp_not p X Y [a, b],
        smul_comm]
      rfl

/-- Two inputs of a positive crossing, lifted past a far crossing. -/
theorem lift_two_positive (hf : IsFar i j) (q : Bool) (h : IsSquare A B B₀ A₁)
    (h' : IsSquare A' B' B₀' A₁') (a b : PureElement m k S)
    (ha : IsPointWeight a.weight) (hb : IsPointWeight b.weight)
    (hca : IsClear j a.weight a.gens) (hcb : IsClear j b.weight b.gens)
    (hl : a.left = A.upper) (hab : b.left = a.right) (hr : b.right = A'.upper) :
    renamePoints (image_swap_comm hf S) (∑ Z : CrossingState m k j,
        extend (fun u => extend (fun v => kindOp true _ B [u, v] B') (kindOp q S Z [b] A'))
          (kindOp q S A [a] Z)) =
      extend (fun u => kindOp q _ A₁ [u] A₁') (kindOp true S B₀ [a, b] B₀') := by
  have hzero : ∀ Z : CrossingState m k j, ¬ (Z.upper = a.right ∧ Z.corner = A.corner ∧
      A.corner = A'.corner) →
      extend (fun u => extend (fun v => kindOp true _ B [u, v] B') (kindOp q S Z [b] A'))
        (kindOp q S A [a] Z) = 0 := fun Z hZ => by
    by_cases hz : Z.upper = a.right
    · rw [kindOp_pass q A Z a hl hz.symm hca]
      by_cases hz' : A.corner = Z.corner
      · rw [if_pos hz', kindOp_pass q Z A' b (hab.trans hz.symm) hr hcb,
          if_neg fun e => hZ ⟨hz, hz'.symm, hz'.trans e⟩]
        simp only [map_zero]
        exact LinearMap.congr_fun (g := 0) (ext_basisElem fun _ => by simp) _
      · rw [if_neg hz', map_zero]
    · rw [show kindOp q S A [a] Z = 0 from ?_, map_zero]
      cases q <;> simp only [kindOp, if_true, Bool.false_eq_true, if_false, positiveCrossing]
      · rw [if_neg fun e => hz (e.1.symm.trans (by rfl)), map_zero]
      · rw [if_neg fun e => hz e.2.symm]
  have hR : kindOp true S B₀ [a, b] B₀' =
      if HasTwo B₀ a.right B₀' a.weight b.weight ∧ Disjoint a.gens b.gens then
        termOut S i B₀ B₀' (fun t => a.weight t + b.weight t) (a.gens ∪ b.gens) else 0 := by
    rw [kindOp_true, op_pair, if_pos ⟨hl.trans h.top.symm, hab, hr.trans h'.top.symm⟩]
    rfl
  have hP := possible_weight a
  rw [hl, ← h.top] at hP
  have hP' := possible_weight b
  rw [hab, hr, ← h'.top] at hP'
  have hcab : IsClear j (fun t => a.weight t + b.weight t) (a.gens ∪ b.gens) :=
    ⟨by simp [hca.left_weight, hcb.left_weight], by simp [hca.right_weight, hcb.right_weight],
      by simp [hca.left_gens, hcb.left_gens], by simp [hca.right_gens, hcb.right_gens]⟩
  have hsub := Finset.union_subset a.gens_subset b.gens_subset
  by_cases hA : A.corner = A'.corner
  swap
  · rw [Finset.sum_eq_zero fun Z _ => hzero Z fun e => hA e.2.2, map_zero, hR]
    split_ifs with h2
    · rw [extend_pass_termOut hf q h h' (outOK_twoInput hP hP' h2.1) hsub hcab, if_neg hA]
    · rw [map_zero]
  by_cases hz : A.corner.Fits j a.right.1
  swap
  · rw [Finset.sum_eq_zero fun Z _ => hzero Z fun e => hz (e.2.1 ▸ e.1 ▸ Z.2.2), map_zero,
      kindOp_two_eq_zero_of_not_fits a b ha hb hca hcb hl hab hr hA hz, map_zero]
  let Z : CrossingState m k j := ⟨(A.corner, a.right), A.2.1, hz⟩
  rw [Finset.sum_eq_single Z (fun Z' _ hne => hzero Z' fun e => hne (Subtype.ext (Prod.ext e.2.1
    e.1))) (by simp), kindOp_pass q A Z a hl rfl hca, if_pos (show A.corner = Z.corner from rfl),
    kindOp_pass q Z A' b hab hr hcb, if_pos (show Z.corner = A'.corner from hA), hR]
  simp only [kindOp_true]
  have hPl : Possible m A.lower.1 Z.lower.1 a.weight := by
    refine possible_lower (show A.corner = Z.corner from rfl) ?_
    exact h.top ▸ hP
  have hPl' : Possible m Z.lower.1 A'.lower.1 b.weight := by
    refine possible_lower (show Z.corner = A'.corner from hA) ?_
    exact h'.top ▸ hP'
  rw [extend_op_two hPl hPl' (subset_image_swap a.gens_subset hca)
    (subset_image_swap b.gens_subset hcb) B B' h.middle.symm h'.middle.symm, twoTerms]
  by_cases h2 : HasTwo B₀ a.right B₀' a.weight b.weight ∧ Disjoint a.gens b.gens
  · rw [if_pos h2, if_pos ⟨(hasTwo_iff hf h h' Z).2 h2.1, h2.2⟩]
    have e := extend_pass_termOut hf q h h' (outOK_twoInput hP hP' h2.1) hsub hcab
    rw [if_pos hA] at e
    exact e.symm
  · rw [if_neg h2, if_neg fun e => h2 ⟨(hasTwo_iff hf h h' Z).1 e.1, e.2⟩, map_zero, map_zero]

/-- Two inputs, lifted past a far crossing. -/
theorem lift_two (hf : IsFar i j) (p q : Bool) (h : IsSquare A B B₀ A₁)
    (h' : IsSquare A' B' B₀' A₁') (a b : PureElement m k S)
    (ha : IsPointWeight a.weight) (hb : IsPointWeight b.weight)
    (hca : IsClear j a.weight a.gens) (hcb : IsClear j b.weight b.gens)
    (hl : a.left = A.upper) (hab : b.left = a.right) (hr : b.right = A'.upper) :
    renamePoints (image_swap_comm hf S) (∑ Z : CrossingState m k j,
        extend (fun u => extend (fun v => kindOp p _ B [u, v] B') (kindOp q S Z [b] A'))
          (kindOp q S A [a] Z)) =
      extend (fun u => kindOp q _ A₁ [u] A₁') (kindOp p S B₀ [a, b] B₀') := by
  cases p
  swap
  · exact lift_two_positive hf q h h' a b ha hb hca hcb hl hab hr
  have e := congrArg opposite (lift_two_positive hf (!q) h' h b.opposite a.opposite hb ha hcb hca
    hr hab.symm hl)
  rw [← renamePoints_opposite, map_sum, ← extend_kindOp_not] at e
  simp only [← extend_two_opposite] at e
  have k1 : ∀ (r : Bool) {n : ℕ} (X Y : CrossingState m k n) (u : PureElement m k S),
      opposite (kindOp (!r) S Y [u.opposite] X) = kindOp r S X [u] Y := fun r n X Y u => by
    rw [show kindOp (!r) S Y [u.opposite] X = _ from kindOp_not r X Y [u],
      SliceAlgebra.opposite_opposite]
  have k2 : opposite (kindOp true S B₀' [b.opposite, a.opposite] B₀) =
      kindOp false S B₀ [a, b] B₀' := by
    rw [show kindOp true S B₀' [b.opposite, a.opposite] B₀ = _ from kindOp_not false B₀ B₀' [a, b],
      SliceAlgebra.opposite_opposite]
  simp only [k1, k2, Bool.not_not, Bool.not_true] at e
  exact e

end BorderedKnot.CrossingLocal
