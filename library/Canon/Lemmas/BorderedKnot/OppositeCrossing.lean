/-
The negative crossing as the opposite of the positive one, and some of its actions.
-/
import Canon.Lemmas.BorderedKnot.CrossingNegative
import Canon.Lemmas.BorderedKnot.SliceAlgebraGenerators

/-!
# The negative crossing as an opposite bimodule

Turning every operation of the positive crossing round gives the operations of the negative one,
over the same two algebras.  The smallest actions of the negative crossing follow.

## Main results

* `BorderedKnot.negativeCrossing_op_turn`: an operation of the negative crossing on turned inputs.
* `BorderedKnot.negativeCrossing_south_west`, `BorderedKnot.negativeCrossing_south_east`: south
  maps to west by the right shift and to east by the left shift.
* `BorderedKnot.negativeCrossing_east_north`, `BorderedKnot.negativeCrossing_west_south`: an
  action with one input and one with two.
-/

namespace BorderedKnot

open SliceState

variable {m k : ℕ} {S : Finset ℕ}

namespace SliceAlgebra

attribute [local instance] Classical.propDecidable

/-- Turning round exchanges the two states of an element given by its total weights. -/
theorem opposite_pureOf (x y : IdemState m k) (T : ℕ → ℤ) (J : Finset ℕ) :
    opposite (pureOf x y T J : SliceAlgebra m k S) = pureOf y x T J := by
  unfold pureOf
  split
  · rw [opposite_ofOption, ← PureElement.ofData_opposite]
  · exact map_zero _

/-- The idempotent of a state times a pure element keeps those that start at that state. -/
theorem idempotent_mul_pureOf (z x y : IdemState m k) (T : ℕ → ℤ) (J : Finset ℕ) :
    (idempotent z : SliceAlgebra m k S) * pureOf x y T J =
      if z = x then pureOf x y T J else 0 := by
  unfold pureOf
  split
  · cases h : PureElement.ofData (S := S) x y
      (fun t => (T t - if t ∈ J then 2 else 0).toNat) J with
    | none => simp [ofOption]
    | some u =>
      obtain ⟨hl, -, -⟩ := PureElement.states_of_ofData h
      show mulHom (basisElem (PureElement.idem z)) (basisElem u) = _
      rw [mulHom_basisElem, idem_mul, hl]
      split <;> rfl
  · simp

/-- A pure element times the idempotent of a state keeps those that end at that state. -/
theorem pureOf_mul_idempotent (z x y : IdemState m k) (T : ℕ → ℤ) (J : Finset ℕ) :
    pureOf x y T J * (idempotent z : SliceAlgebra m k S) =
      if y = z then pureOf x y T J else 0 := by
  unfold pureOf
  split
  · cases h : PureElement.ofData (S := S) x y
      (fun t => (T t - if t ∈ J then 2 else 0).toNat) J with
    | none => simp [ofOption]
    | some u =>
      obtain ⟨-, hr, -⟩ := PureElement.states_of_ofData h
      show mulHom (basisElem u) (basisElem (PureElement.idem z)) = _
      rw [mulHom_basisElem, mul_idem, hr]
      split <;> rfl
  · simp

/-- The right shift between two given states. -/
theorem idempotent_rightShift_idempotent {i : ℕ} (z w : IdemState m k) (hi : 1 ≤ i)
    (h1 : i - 1 ∈ z.1) (h2 : i ∉ z.1) (h3 : w.1 = insert i (z.1.erase (i - 1))) :
    (idempotent z : SliceAlgebra m k S) * rightShift i * idempotent w =
      pureOf z w (Pi.single i 1) ∅ := by
  rw [rightShift, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single z, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_eq_single w]
  · rw [if_pos ⟨hi, h1, h2, h3⟩, idempotent_mul_pureOf, if_pos rfl, pureOf_mul_idempotent,
      if_pos rfl]
  · intro y _ hy
    split
    · rw [idempotent_mul_pureOf, if_pos rfl, pureOf_mul_idempotent, if_neg hy]
    · simp
  · simp
  · intro x _ hx
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun y _ => ?_
    split
    · rw [idempotent_mul_pureOf, if_neg (Ne.symm hx), zero_mul]
    · simp
  · simp

/-- The left shift between two given states. -/
theorem idempotent_leftShift_idempotent {i : ℕ} (z w : IdemState m k) (hi : 1 ≤ i)
    (h1 : i - 1 ∈ w.1) (h2 : i ∉ w.1) (h3 : z.1 = insert i (w.1.erase (i - 1))) :
    (idempotent z : SliceAlgebra m k S) * leftShift i * idempotent w =
      pureOf z w (Pi.single i 1) ∅ := by
  rw [leftShift, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single z, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_eq_single w]
  · rw [if_pos ⟨hi, h1, h2, h3⟩, idempotent_mul_pureOf, if_pos rfl, pureOf_mul_idempotent,
      if_pos rfl]
  · intro y _ hy
    split
    · rw [idempotent_mul_pureOf, if_pos rfl, pureOf_mul_idempotent, if_neg hy]
    · simp
  · simp
  · intro x _ hx
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun y _ => ?_
    split
    · rw [idempotent_mul_pureOf, if_neg (Ne.symm hx), zero_mul]
    · simp
  · simp

end SliceAlgebra

open SliceAlgebra DAOperations

variable {i : ℕ}

/-- An operation of the negative crossing on turned inputs is the operation of the positive one,
turned round: inputs from the incoming algebra, outputs in the outgoing one, ends exchanged. -/
theorem negativeCrossing_op_turn (X Y : CrossingState m k i) (as : List (PureElement m k S)) :
    (negativeCrossing m k S i).op Y (as.reverse.map PureElement.opposite) X =
      opposite ((positiveCrossing m k S i).op X as Y) := by
  show opposite ((positiveCrossing m k S i).op X
    ((as.reverse.map PureElement.opposite).reverse.map PureElement.opposite) Y) = _
  congr 2
  simp [List.map_map, List.map_reverse, Function.comp_def, PureElement.opposite_opposite]

/-- South maps to west by the right shift of the left strand. -/
theorem negativeCrossing_south_west {X Y : CrossingState m k i} (hX : X.corner = .south)
    (hY : Y.corner = .west) (h : Y.upper = X.upper) :
    (negativeCrossing m k S i).op X [] Y =
      idempotent X.lower * rightShift i * idempotent Y.lower := by
  obtain ⟨⟨hi, him⟩, hfX⟩ := X.2
  obtain ⟨-, hfY⟩ := Y.2
  change X.1.1.Fits i X.upper.1 at hfX
  rw [show X.1.1 = Corner.south from hX] at hfX
  rw [show Y.1.1 = Corner.west from hY] at hfY
  have hl : X.lower.1 = X.upper.1 := by
    show Corner.lowerState i X.1.2.1 X.1.1 = _
    rw [show X.1.1 = Corner.south from hX]
    rfl
  have hlY : Y.lower.1 = insert i (X.upper.1.erase (i - 1)) := by
    show Corner.lowerState i Y.1.2.1 Y.1.1 = _
    rw [show Y.1.1 = Corner.west from hY, show Y.1.2 = X.upper from h]
    rfl
  rw [idempotent_rightShift_idempotent _ _ hi (by rw [hl, ← h]; exact hfY.2)
    (by rw [hl]; exact hfX) (by rw [hlY, hl])]
  show opposite ((positiveCrossing m k S i).op Y [] X) = _
  simp only [positiveCrossing]
  rw [if_pos (show Composable Y.upper [] X.upper from h), if_pos ⟨Or.inl hY, hX⟩, crossingOutput,
    opposite_pureOf]
  refine congrArg₂ (pureOf X.lower Y.lower) (funext fun t => ?_) (by simp)
  by_cases h1 : t = i
  · subst h1
    simp [hX, hY, Corner.grading]
  · by_cases h2 : t = i + 1 <;> simp [h1, h2, hX, hY, Corner.grading]

/-- South maps to east by the left shift of the right strand. -/
theorem negativeCrossing_south_east {X Y : CrossingState m k i} (hX : X.corner = .south)
    (hY : Y.corner = .east) (h : Y.upper = X.upper) :
    (negativeCrossing m k S i).op X [] Y =
      idempotent X.lower * leftShift (i + 1) * idempotent Y.lower := by
  obtain ⟨⟨hi, him⟩, hfX⟩ := X.2
  obtain ⟨-, hfY⟩ := Y.2
  change X.1.1.Fits i X.upper.1 at hfX
  rw [show X.1.1 = Corner.south from hX] at hfX
  rw [show Y.1.1 = Corner.east from hY] at hfY
  have hl : X.lower.1 = X.upper.1 := by
    show Corner.lowerState i X.1.2.1 X.1.1 = _
    rw [show X.1.1 = Corner.south from hX]
    rfl
  have hlY : Y.lower.1 = insert i (X.upper.1.erase (i + 1)) := by
    show Corner.lowerState i Y.1.2.1 Y.1.1 = _
    rw [show Y.1.1 = Corner.east from hY, show Y.1.2 = X.upper from h]
    rfl
  have hmem : i + 1 ∈ X.upper.1 := h ▸ hfY.2
  rw [idempotent_leftShift_idempotent _ _ (by omega) (by simp [hlY]) (by simp [hlY]) (by
    rw [hl, hlY, Nat.add_sub_cancel, Finset.erase_insert (fun e => hfX (Finset.mem_of_mem_erase e)),
      Finset.insert_erase hmem])]
  show opposite ((positiveCrossing m k S i).op Y [] X) = _
  simp only [positiveCrossing]
  rw [if_pos (show Composable Y.upper [] X.upper from h), if_pos ⟨Or.inr hY, hX⟩, crossingOutput,
    opposite_pureOf]
  refine congrArg₂ (pureOf X.lower Y.lower) (funext fun t => ?_) (by simp)
  by_cases h1 : t = i
  · subst h1
    simp [hX, hY, Corner.grading]
  · by_cases h2 : t = i + 1 <;> simp [h1, h2, hX, hY, Corner.grading]

/-- East goes to north along the input `R_i`, with the weights of `R_{i+1} R_i`. -/
theorem negativeCrossing_east_north {X Y : CrossingState m k i} (hX : X.corner = .east)
    (hY : Y.corner = .north) (a : PureElement m k S) (hl : a.left = X.upper)
    (hr : a.right = Y.upper) (hg : a.gens = ∅) (hw : a.weight = Pi.single i 1) :
    (negativeCrossing m k S i).op X [a] Y =
      pureOf X.lower Y.lower (Pi.single i 1 + Pi.single (i + 1) 1) ∅ := by
  show opposite ((positiveCrossing m k S i).op Y [a.opposite] X) = _
  simp only [positiveCrossing]
  rw [if_pos (show Composable Y.upper [a.opposite] X.upper from ⟨hr, hl⟩)]
  simp only [crossingOne]
  rw [if_neg (by simp [hY]), if_pos (by simp [hX, hY, crossingMoves]), crossingOutput,
    opposite_pureOf]
  refine congrArg₂ (pureOf X.lower Y.lower) (funext fun t => ?_)
    (by simp [PureElement.opposite, hg])
  by_cases h1 : t = i
  · subst h1
    simp [hX, hY, Corner.grading, PureElement.totalWeight, PureElement.opposite, hg, hw,
      Equiv.swap_apply_left]
  · by_cases h2 : t = i + 1
    · subst h2
      simp [hX, hY, Corner.grading, PureElement.totalWeight, PureElement.opposite, hg, hw,
        Equiv.swap_apply_right]
    · simp [h1, h2, PureElement.totalWeight, PureElement.opposite, hg, hw,
        Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- West goes to south along the inputs `R_i U_i^n` and `R_{i+1}`, with the weights of
`R_{i+1} U_{i+1}^n`. -/
theorem negativeCrossing_west_south {X Y : CrossingState m k i} (hX : X.corner = .west)
    (hY : Y.corner = .south) (n : ℕ) (a b : PureElement m k S) (hl : a.left = X.upper)
    (hab : b.left = a.right) (hr : b.right = Y.upper) (hga : a.gens = ∅) (hgb : b.gens = ∅)
    (hwa : a.weight = Pi.single i (2 * n + 1)) (hwb : b.weight = Pi.single (i + 1) 1) :
    (negativeCrossing m k S i).op X [a, b] Y =
      pureOf X.lower Y.lower (Pi.single (i + 1) (2 * n + 1)) ∅ := by
  show opposite ((positiveCrossing m k S i).op Y [b.opposite, a.opposite] X) = _
  simp only [positiveCrossing]
  rw [if_pos (show Composable Y.upper [b.opposite, a.opposite] X.upper from ⟨hr, hab.symm, hl⟩)]
  simp only [crossingTwo]
  rw [if_pos ⟨hY, by simp [hX], by simp [PureElement.opposite, hga], by
    simp [PureElement.opposite, hwb], by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine Or.inr ⟨by simp [PureElement.opposite, hwa, hwb], Or.inr ⟨?_, hX⟩⟩
      simp [PureElement.opposite, hwb, compare_lt_iff_lt]
    · have e : compare (2 * n + 1) 1 = Ordering.gt := compare_gt_iff_gt.2 (by omega)
      left
      simp [PureElement.opposite, hwa, hwb, e, compare_lt_iff_lt.2 Nat.one_pos]⟩, crossingOutput,
    opposite_pureOf]
  refine congrArg₂ (pureOf X.lower Y.lower) (funext fun t => ?_)
    (by simp [PureElement.opposite, hga, hgb])
  by_cases h1 : t = i
  · subst h1
    simp [hX, hY, Corner.grading, PureElement.totalWeight, PureElement.opposite, hga, hgb, hwa,
      hwb, Equiv.swap_apply_left]
  · by_cases h2 : t = i + 1
    · subst h2
      simp [hX, hY, Corner.grading, PureElement.totalWeight, PureElement.opposite, hga, hgb, hwa,
        hwb, Equiv.swap_apply_right]
    · simp [h1, h2, PureElement.totalWeight, PureElement.opposite, hga, hgb, hwa, hwb,
        Equiv.swap_apply_of_ne_of_ne h1 h2]

end BorderedKnot
