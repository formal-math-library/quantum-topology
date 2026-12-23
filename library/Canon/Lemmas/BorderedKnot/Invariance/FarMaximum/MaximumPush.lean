/-
Pushing data forward through a maximum.
-/
import Canon.Lemmas.BorderedKnot.CrossingNegative
import Canon.Lemmas.BorderedKnot.CrossingOutput
import Canon.Lemmas.BorderedKnot.Invariance.Equivalence
import Canon.Lemmas.BorderedKnot.MaximumBimodule
import Canon.Lemmas.BorderedKnot.RowPairing

/-!
# Pushing data through a maximum

A maximum spreads what data give, whether or not they give a pure element, and commutes with
turning round.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.pushTo`: the operation with one input of a maximum, as a linear map.

## Main results

* `BorderedKnot.pushTo_ofData`: the spread of data.
* `BorderedKnot.maximum_turnedRound`: a maximum turned round is itself.
-/

namespace BorderedKnot

open SliceState SliceAlgebra

attribute [local instance] Classical.propDecidable

variable {m k c : ℕ} {S : Finset ℕ} {up : Bool}

/-- A point from above is upward below exactly when it is above. -/
theorem shiftUp_mem_maximumPoints_iff (t : ℕ) : shiftUp c t ∈ maximumPoints c up S ↔ t ∈ S := by
  obtain ⟨h1, h2⟩ := shiftUp_ne c t
  simp only [maximumPoints, Finset.mem_insert, (shiftUp_injective c).mem_finset_image]
  cases up <;> simp [h1, h2]

/-- Each point below is an end or comes from above. -/
theorem eq_shiftUp_or (c t : ℕ) : t = c ∨ t = c + 1 ∨ ∃ s, shiftUp c s = t := by
  by_cases h : t = c ∨ t = c + 1
  · rcases h with h | h <;> simp [h]
  · exact Or.inr (Or.inr ⟨if t < c then t else t - 2, by unfold shiftUp; split_ifs <;> omega⟩)

namespace SliceState

/-- A spread weight at a point from above. -/
theorem spreadAt_shiftUp (c : ℕ) (W : ℕ → ℕ) (t : ℕ) : spreadAt c W (shiftUp c t) = W t := by
  unfold spreadAt shiftUp; split_ifs <;> first | rfl | omega

/-- A spread weight at the two ends. -/
theorem spreadAt_end (c : ℕ) (W : ℕ → ℕ) {t : ℕ} (h : t = c ∨ t = c + 1) :
    spreadAt c W t = 0 := by
  unfold spreadAt; split_ifs <;> omega

variable {x y x' x'' y' : Finset ℕ}

/-- The state below determines the state above. -/
theorem MaxPair.upper_ext (h : MaxPair c x x') (h' : MaxPair c x x'') : x' = x'' := by
  ext a
  rcases (by omega : a + 1 < c ∨ a = c - 1 ∨ c ≤ a) with ha | rfl | ha
  · exact (h.low a ha).trans (h'.low a ha).symm
  · exact h.mid.trans h'.mid.symm
  · exact (h.high a ha).trans (h'.high a ha).symm

/-- The count at a point from above. -/
theorem MaxPair.countFrom_shiftUp (h : MaxPair c x x') (t : ℕ) :
    countFrom x (shiftUp c t) = countFrom x' t + if t < c then 1 else 0 := by
  unfold shiftUp
  split_ifs with ht
  · exact h.countFrom_low ht
  · rw [h.countFrom_high (not_lt.1 ht), add_zero]

/-- Differences of counts at points from above are those above. -/
theorem MaxPair.countFrom_sub_shiftUp (h : MaxPair c x x') (k : MaxPair c y y') (t : ℕ) :
    countFrom x (shiftUp c t) - countFrom y (shiftUp c t) = countFrom x' t - countFrom y' t := by
  rw [h.countFrom_shiftUp, k.countFrom_shiftUp]
  omega

/-- A spread weight is possible between states with one count at the maximum. -/
theorem MaxPair.possible_spreadAt (hc : 1 ≤ c) (hcm : c ≤ m + 1) (h : MaxPair c x x')
    (k : MaxPair c y y') (e : countFrom x c = countFrom y c) {W : ℕ → ℕ}
    (hP : CrossingLocal.Possible m x' y' W) :
    CrossingLocal.Possible (m + 2) x y (spreadAt c W) where
  min_le := h.abs_le_spreadAt k e hP.min_le
  parity t := by
    rcases eq_shiftUp_or c t with rfl | rfl | ⟨s, rfl⟩
    · simp [spreadAt_end _ W (Or.inl rfl), e]
    · simp [spreadAt_end c W (Or.inr rfl), h.countFrom_succ_eq k e]
    · rw [spreadAt_shiftUp, h.countFrom_sub_shiftUp k]
      exact hP.parity s
  support t ht := by
    unfold spreadAt
    split_ifs <;> first | rfl | exact hP.support _ (by omega)

/-- Only allowed data spread to allowed ones. -/
theorem MaxPair.isAllowed_of_spread (hc : 1 ≤ c) (hcm : c ≤ m + 1) (h : MaxPair c x x')
    (k : MaxPair c y y') (e : countFrom x c = countFrom y c) {W : ℕ → ℕ} {J : Finset ℕ}
    (ha : PureElement.IsAllowed (m + 2) (maximumPoints c up S) x y (spreadAt c W)
      (J.image (shiftUp c))) : PureElement.IsAllowed m S x' y' W J := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  refine ⟨fun t => ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_,
    fun v => h5 (h.vanishes hc hcm k e v)⟩
  · have := h1 (shiftUp c t)
    rwa [spreadAt_shiftUp, h.countFrom_sub_shiftUp k] at this
  · have := h2 (shiftUp c t)
    rwa [spreadAt_shiftUp, h.countFrom_sub_shiftUp k] at this
  · rw [← spreadAt_shiftUp c W t]
    exact h3 _ (by unfold shiftUp; split_ifs <;> omega)
  · obtain ⟨hm, hI⟩ := Finset.mem_inter.1 (h4 (Finset.mem_image_of_mem _ ht))
    refine Finset.mem_inter.2 ⟨(shiftUp_mem_maximumPoints_iff t).1 hm, ?_⟩
    rw [Finset.mem_Icc] at hI ⊢
    unfold shiftUp at hI
    split_ifs at hI <;> omega

end SliceState

/-- The operation with one input of a maximum between two generators, as a linear map. -/
noncomputable def pushTo (up : Bool) (y z : MaxGen m k c) :
    SliceAlgebra m k S →ₗ[ZMod 2] SliceAlgebra (m + 2) (k + 1) (maximumPoints c up S) :=
  extend fun b => ofOption (pushed up y b z)

/-- The operation with one input, linearly. -/
theorem extend_maximum_op (y z : MaxGen m k c) (a : SliceAlgebra m k S) :
    extend (fun b => (maximum m k S c up).op y [b] z) a = pushTo up y z a := by
  simp only [maximum_op_single, pushTo]

/-- Data are spread to data. -/
theorem pushTo_ofData (y z : MaxGen m k c) (x x' : IdemState m k) (W : ℕ → ℕ) (J : Finset ℕ) :
    pushTo (S := S) up y z (ofOption (PureElement.ofData x x' W J)) =
      if countFrom y.1.1 c = countFrom z.1.1 c ∧ x = aboveMaximum y.1 y.2 ∧
          x' = aboveMaximum z.1 z.2 then
        ofOption (PureElement.ofData y.1 z.1 (spreadAt c W) (J.image (shiftUp c))) else 0 := by
  by_cases ha : PureElement.IsAllowed m S x.1 x'.1 W J
  · rw [PureElement.ofData, dif_pos ha, ofOption, pushTo, extend_basisElem, pushed]
    split_ifs with h
    · rfl
    · rfl
  · rw [PureElement.ofData, dif_neg ha, ofOption, map_zero]
    split_ifs with h
    · obtain ⟨e, rfl, rfl⟩ := h
      rw [PureElement.ofData, dif_neg fun hb => ha
        ((maxPair_aboveMaximum y.1 y.2).isAllowed_of_spread
        y.2.1.1 y.2.1.2 (maxPair_aboveMaximum z.1 z.2) e hb)]
      rfl
    · rfl

/-- A spread element turned round. -/
theorem pushed_opposite (y z : MaxGen m k c) (a : PureElement m k S) :
    pushed up z a.opposite y = (pushed up y a z).map PureElement.opposite := by
  unfold pushed
  by_cases h : countFrom y.1.1 c = countFrom z.1.1 c ∧ a.left = aboveMaximum y.1 y.2 ∧
      a.right = aboveMaximum z.1 z.2
  · rw [if_pos h, if_pos (show _ ∧ a.opposite.left = _ ∧ a.opposite.right = _ from
      ⟨h.1.symm, h.2.2, h.2.1⟩)]
    exact PureElement.ofData_opposite _ _ _ _
  · rw [if_neg h, if_neg fun e => h ⟨e.1.symm, e.2.2, e.2.1⟩]
    rfl

/-- The differential turned round. -/
theorem turned_opposite (y z : MaxGen m k c) :
    turned S up z y = (turned S up y z).map PureElement.opposite := by
  unfold turned
  by_cases h : y = z
  · rw [if_pos h, if_pos h.symm]
    exact PureElement.ofData_opposite _ _ _ _
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases h' : aboveMaximum y.1 y.2 = aboveMaximum z.1 z.2
    · rw [if_pos h', if_pos h'.symm]
      exact PureElement.ofData_opposite _ _ _ _
    · rw [if_neg h', if_neg (Ne.symm h')]
      rfl

/-- A maximum turned round is itself. -/
theorem maximum_turnedRound :
    (maximum m k S c up).turnedRound.IsRelabelledTo (maximum m k S c up) := by
  refine ⟨Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => neg_zero.symm,
    fun _ => neg_zero.symm, fun z as y => ?_⟩
  show (maximum m k S c up).op z as y =
    opposite ((maximum m k S c up).op y (as.reverse.map PureElement.opposite) z)
  rcases as with _ | ⟨a, _ | ⟨b, r⟩⟩
  · exact (maximum_op_nil z y).trans ((congrArg ofOption (turned_opposite y z)).trans
      ((opposite_ofOption _).symm.trans (congrArg opposite (maximum_op_nil y z).symm)))
  · exact (maximum_op_single z a y).trans
      ((congrArg ofOption (pushed_opposite y z a.opposite)).trans ((opposite_ofOption _).symm.trans
        (congrArg opposite (maximum_op_single y a.opposite z).symm)))
  · exact (maximum_op_long z y _ (by simp)).trans
      ((congrArg opposite (maximum_op_long y z _ (by simp))).trans (map_zero _)).symm

/-- The loop gives possible data. -/
theorem possible_loop (hc : 1 ≤ c) (hcm : c ≤ m + 1) (y : MaxGen m k c) :
    CrossingLocal.Possible (m + 2) y.1.1 y.1.1
      (SlicePure.raise (maxEnds c up).2 fun _ => 0) :=
  CrossingLocal.Possible.raise ⟨fun t => by simp, fun t => by simp, fun _ _ => rfl⟩
    (by cases up <;> simp [maxEnds] <;> omega)

/-- The switch gives possible data. -/
theorem possible_switch {y z : MaxGen m k c} (hne : y ≠ z)
    (he : aboveMaximum y.1 y.2 = aboveMaximum z.1 z.2) :
    CrossingLocal.Possible (m + 2) y.1.1 z.1.1 (fun t => if t = c ∨ t = c + 1 then 1 else 0) := by
  have hy := maxPair_aboveMaximum y.1 y.2
  have hz := maxPair_aboveMaximum z.1 z.2
  rw [← he] at hz
  obtain ⟨hc, hcm⟩ := y.2.1
  have hd : countFrom y.1.1 c - countFrom z.1.1 c = 1 ∨
      countFrom y.1.1 c - countFrom z.1.1 c = -1 := by
    have e : countFrom y.1.1 c ≠ countFrom z.1.1 c := fun e => hne (maxGen_ext he e)
    have := count_mem_range y
    have h2 := count_mem_range z
    rw [← he] at h2
    have hs := countFrom_eq_succ_add_ind (aboveMaximum y.1 y.2).1 (c - 1)
    rw [show c - 1 + 1 = c by omega] at hs
    have : 0 ≤ ind (aboveMaximum y.1 y.2).1 (c - 1) ∧
        ind (aboveMaximum y.1 y.2).1 (c - 1) ≤ 1 := by
      unfold ind; split <;> norm_num
    omega
  have hd' : countFrom y.1.1 (c + 1) - countFrom z.1.1 (c + 1) =
      countFrom y.1.1 c - countFrom z.1.1 c := by
    rw [hy.countFrom_c, hz.countFrom_c, hy.countFrom_succ, hz.countFrom_succ]
    ring
  refine ⟨fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · rcases eq_shiftUp_or c t with rfl | rfl | ⟨s, rfl⟩
    · simp only [true_or, if_true, Nat.cast_one, abs_le]; omega
    · simp only [or_true, if_true, Nat.cast_one, abs_le]; omega
    · simp [hy.countFrom_sub_shiftUp hz, shiftUp_ne c s]
  · rcases eq_shiftUp_or c t with rfl | rfl | ⟨s, rfl⟩
    · simp only [true_or, if_true, Nat.cast_one, Int.even_iff]; omega
    · simp only [or_true, if_true, Nat.cast_one, Int.even_iff]; omega
    · simp [hy.countFrom_sub_shiftUp hz, shiftUp_ne c s]
  · rw [if_neg]; omega

end BorderedKnot
