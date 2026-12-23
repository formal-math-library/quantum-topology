/-
The outputs of the terms of the bimodule of a positive crossing.
-/
import Canon.Lemmas.BorderedKnot.CrossingLocal
import Canon.Lemmas.BorderedKnot.PureOption

/-!
# Outputs at a crossing

Every term of the bimodule of a positive crossing puts out the element fixed by its two
generators, the monomial weight of its inputs and the exterior generators that remain.  This file
computes windows and counts of the states below a crossing, and shows that such elements multiply
and differentiate as their data do.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.CrossingLocal.windowAt_lowerState`: the window below a crossing.
* `BorderedKnot.CrossingLocal.crossingOutput_eq`: the outputs through their monomial weight.
* `BorderedKnot.CrossingLocal.termOut_mul`, `BorderedKnot.CrossingLocal.differential_termOut`:
  products and differentials.
-/

namespace BorderedKnot.CrossingLocal

open SliceState SliceAlgebra

/-- A window of a state has memberships `0` and `1`. -/
theorem bits_windowAt (i : ℕ) (x : Finset ℕ) : Bits (windowAt i x) := by
  simp only [Bits, windowAt, ind]
  split_ifs <;> omega

/-- Fitting is seen in the window. -/
theorem fitsWindow_windowAt {i : ℕ} {x : Finset ℕ} {q : Corner} :
    FitsWindow q (windowAt i x) ↔ q.Fits i x := by
  cases q <;> simp only [FitsWindow, Corner.Fits, windowAt, ind] <;> split_ifs <;> simp_all

/-- The counts after inserting an element. -/
theorem countFrom_insert {x : Finset ℕ} {a : ℕ} (ha : a ∉ x) (t : ℕ) :
    countFrom (insert a x) t = countFrom x t + if t ≤ a then 1 else 0 := by
  unfold countFrom
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [ha])]; push_cast; ring
  · simp

/-- The counts after removing an element. -/
theorem countFrom_erase {x : Finset ℕ} {a : ℕ} (ha : a ∈ x) (t : ℕ) :
    countFrom (x.erase a) t = countFrom x t - if t ≤ a then 1 else 0 := by
  have h := countFrom_insert (Finset.notMem_erase a x) t
  rw [Finset.insert_erase ha] at h
  omega

/-- The counts below a crossing differ from those above only at its two positions. -/
theorem countFrom_lowerState {i : ℕ} (hi : 1 ≤ i) {y : Finset ℕ} {q : Corner}
    (h : q.Fits i y) (t : ℕ) :
    countFrom (q.lowerState i y) t =
      countFrom y t + (if t = i then (if q = .west then 1 else 0)
        else if t = i + 1 then (if q = .east then -1 else 0) else 0) := by
  cases q with
  | north => simp [Corner.lowerState]
  | south => simp [Corner.lowerState]
  | west =>
    simp only [Corner.lowerState]
    rw [countFrom_insert (by simp [h.1]), countFrom_erase h.2]
    simp only [reduceCtorEq, if_true, if_false]
    split_ifs <;> omega
  | east =>
    simp only [Corner.lowerState]
    rw [countFrom_insert (by simp [h.1]), countFrom_erase h.2]
    simp only [reduceCtorEq, if_true, if_false]
    split_ifs <;> omega

/-- The window below a crossing. -/
theorem windowAt_lowerState {i : ℕ} (hi : 1 ≤ i) {y : Finset ℕ} {q : Corner}
    (h : q.Fits i y) : windowAt i (q.lowerState i y) = leftWindow q (windowAt i y) := by
  cases q with
  | north => rfl
  | south => rfl
  | west =>
    have h1 : i - 1 ≠ i := by omega
    have h2 : i + 1 ≠ i - 1 := by omega
    simp only [windowAt, leftWindow, Corner.lowerState, Window.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [ind, h1]
    · simp [ind]
    · simp [ind, h2]
    · have e := countFrom_lowerState hi h (i + 1)
      simp only [Corner.lowerState, reduceCtorEq, Nat.succ_ne_self, if_false, if_true,
        add_zero] at e
      exact e
  | east =>
    have h1 : i - 1 ≠ i := by omega
    have h2 : i - 1 ≠ i + 1 := by omega
    simp only [windowAt, leftWindow, Corner.lowerState, Window.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [ind, h1, h2]
    · simp [ind]
    · simp [ind]
    · have e := countFrom_lowerState hi h (i + 1)
      simp only [Corner.lowerState, reduceCtorEq, Nat.succ_ne_self, if_false, if_true] at e
      rw [e, ← sub_eq_add_neg]

/-- The doubled weight `W` can be that of a monomial from `x` to `y`. -/
structure Possible (m : ℕ) (x y : Finset ℕ) (W : ℕ → ℕ) : Prop where
  min_le : ∀ t, |countFrom x t - countFrom y t| ≤ W t
  parity : ∀ t, Even ((W t : ℤ) - (countFrom x t - countFrom y t))
  support : ∀ t, t = 0 ∨ m < t → W t = 0

/-- The monomial weight of a pure element is possible. -/
theorem possible_weight {m k : ℕ} {S : Finset ℕ} (p : PureElement m k S) :
    Possible m p.left.1 p.right.1 p.weight :=
  ⟨p.min_le, p.parity, p.support⟩

/-- Possible weights add up. -/
theorem Possible.add {m : ℕ} {x y z : Finset ℕ} {W W' : ℕ → ℕ} (h : Possible m x y W)
    (h' : Possible m y z W') : Possible m x z fun t => W t + W' t where
  min_le t := (abs_sub_le _ (countFrom y t) _).trans (by
    push_cast; exact add_le_add (h.min_le t) (h'.min_le t))
  parity t := by
    have e := (h.parity t).add (h'.parity t)
    rw [Int.even_iff] at e ⊢
    push_cast
    omega
  support t ht := by simp [h.support t ht, h'.support t ht]

/-- Possible weights may be raised at a point of the slice. -/
theorem Possible.raise {m : ℕ} {x y : Finset ℕ} {W : ℕ → ℕ} (h : Possible m x y W) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 m) : Possible m x y (SlicePure.raise j W) where
  min_le t := (h.min_le t).trans (by simp only [SlicePure.raise]; split <;> omega)
  parity t := by
    have e := h.parity t
    rw [Int.even_iff] at e ⊢
    simp only [SlicePure.raise]
    split <;> push_cast <;> omega
  support t ht := by
    rw [Finset.mem_Icc] at hj
    have : t ≠ j := by omega
    simp [SlicePure.raise, this, h.support t ht]

/-- In the window a possible weight is balanced. -/
theorem Possible.balanced {m : ℕ} {x y : Finset ℕ} {W : ℕ → ℕ} (h : Possible m x y W) (i : ℕ) :
    Balanced (windowAt i x) (windowAt i y) (W i) (W (i + 1)) := by
  have h1 := abs_le.1 (h.min_le i)
  have h2 := abs_le.1 (h.min_le (i + 1))
  have h3 := Int.even_iff.1 (h.parity i)
  have h4 := Int.even_iff.1 (h.parity (i + 1))
  simp only [Balanced, gapI, gapJ, atMid_windowAt,
    show ∀ z, (windowAt i z).above = countFrom z (i + 1) from
    fun _ => rfl]
  omega

variable {m k i : ℕ}

/-- The monomial weight of an output between `X` and `Y` with inputs of monomial weight `W`. -/
def outWeight (i : ℕ) (X Y : CrossingState m k i) (W : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t = i then (outI X.corner Y.corner (W (i + 1))).toNat
  else if t = i + 1 then (outJ X.corner Y.corner (W i)).toNat else W t

/-- The element put out between `X` and `Y` by inputs with monomial weight `W` and remaining
exterior generators `E`. -/
noncomputable def termOut (S : Finset ℕ) (i : ℕ) (X Y : CrossingState m k i) (W : ℕ → ℕ)
    (E : Finset ℕ) : SliceAlgebra m k (S.image (Equiv.swap i (i + 1))) :=
  ofOption (PureElement.ofData X.lower Y.lower (outWeight i X Y W)
    (E.image (Equiv.swap i (i + 1))))

/-- The inputs of weight `W` between the upper states of `X` and `Y` give a possible output. -/
def OutOK (X Y : CrossingState m k i) (W : ℕ → ℕ) : Prop :=
  Possible m X.upper.1 Y.upper.1 W ∧
    Balanced (leftWindow X.corner (windowAt i X.upper.1))
      (leftWindow Y.corner (windowAt i Y.upper.1)) (outI X.corner Y.corner (W (i + 1)))
      (outJ X.corner Y.corner (W i))

namespace OutOK

variable {X Y Z : CrossingState m k i} {W W' : ℕ → ℕ}

/-- The lower states of a crossing inside the slice. -/
theorem window_lower (X : CrossingState m k i) :
    windowAt i X.lower.1 = leftWindow X.corner (windowAt i X.upper.1) :=
  windowAt_lowerState X.2.1.1 X.2.2

/-- Away from the crossing the counts below are those above. -/
theorem countFrom_lower (X : CrossingState m k i) {t : ℕ} (h : t ≠ i) (h' : t ≠ i + 1) :
    countFrom X.lower.1 t = countFrom X.upper.1 t := by
  have e := countFrom_lowerState X.2.1.1 X.2.2 t
  rw [if_neg h, if_neg h', add_zero] at e
  exact e

/-- The output weight is a possible one between the lower states. -/
theorem possible (h : OutOK X Y W) : Possible m X.lower.1 Y.lower.1 (outWeight i X Y W) := by
  obtain ⟨hP, hI, hJ⟩ := h
  have e1 : ∀ Z : CrossingState m k i, countFrom Z.lower.1 i =
      (leftWindow Z.corner (windowAt i Z.upper.1)).atMid := fun Z => by
    rw [← window_lower, atMid_windowAt]
  have e2 : ∀ Z : CrossingState m k i, countFrom Z.lower.1 (i + 1) =
      (leftWindow Z.corner (windowAt i Z.upper.1)).above := fun Z => by
    rw [← window_lower]; rfl
  simp only [gapI, gapJ, ← e1, ← e2] at hI hJ
  refine ⟨fun t => ?_, fun t => ?_, fun t ht => ?_⟩
  · simp only [outWeight]
    split_ifs with h h'
    · subst h; rw [abs_le]; omega
    · subst h'; rw [abs_le]; omega
    · rw [countFrom_lower X h h', countFrom_lower Y h h']
      exact hP.min_le t
  · simp only [outWeight]
    split_ifs with h h'
    · subst h; rw [Int.even_iff]; omega
    · subst h'; rw [Int.even_iff]; omega
    · rw [countFrom_lower X h h', countFrom_lower Y h h']
      exact hP.parity t
  · have := X.2.1
    rw [outWeight, if_neg (by omega), if_neg (by omega)]
    exact hP.support t ht

/-- Outputs compose. -/
theorem add (h : OutOK X Z W) (h' : OutOK Z Y W') :
    OutOK X Y fun t => W t + W' t := by
  obtain ⟨hP, hI, hJ⟩ := h
  obtain ⟨hP', hI', hJ'⟩ := h'
  refine ⟨hP.add hP', ?_, ?_⟩
  · simp only [gapI, outI, Nat.cast_add] at hI hI' ⊢; omega
  · simp only [gapJ, outJ, Nat.cast_add] at hJ hJ' ⊢; omega

/-- The weight may be raised. -/
theorem raise (h : OutOK X Y W) {j : ℕ} (hj : j ∈ Finset.Icc 1 m) :
    OutOK X Y (SlicePure.raise j W) := by
  obtain ⟨hP, hI, hJ⟩ := h
  refine ⟨hP.raise hj, ?_, ?_⟩
  · simp only [SlicePure.raise, outI] at hI ⊢
    split_ifs <;> push_cast <;> omega
  · simp only [SlicePure.raise, outJ] at hJ ⊢
    split_ifs <;> push_cast <;> omega

end OutOK

/-- The output weight of a sum. -/
theorem outWeight_add {X Y Z : CrossingState m k i} {W W' : ℕ → ℕ} (h : OutOK X Z W)
    (h' : OutOK Z Y W') :
    outWeight i X Y (fun t => W t + W' t) =
      fun t => outWeight i X Z W t + outWeight i Z Y W' t := by
  obtain ⟨-, hI, hJ⟩ := h
  obtain ⟨-, hI', hJ'⟩ := h'
  funext t
  simp only [outI, outJ] at hI hI' hJ hJ'
  simp only [outWeight, outI, outJ]
  split_ifs <;> push_cast <;> omega

/-- The output weight of a raised weight. -/
theorem outWeight_raise {X Y : CrossingState m k i} {W : ℕ → ℕ} (h : OutOK X Y W) (j : ℕ) :
    outWeight i X Y (SlicePure.raise j W) =
      SlicePure.raise (Equiv.swap i (i + 1) j) (outWeight i X Y W) := by
  obtain ⟨-, hI, hJ⟩ := h
  funext t
  simp only [outI, outJ] at hI hJ
  simp only [outWeight, SlicePure.raise, outI, outJ, Equiv.swap_apply_def]
  split_ifs <;> push_cast <;> omega

/-- The exterior generators of an output lie where they may. -/
theorem image_swap_subset {S E : Finset ℕ} (h : 1 ≤ i ∧ i + 1 ≤ m)
    (hE : E ⊆ S ∩ Finset.Icc 1 m) :
    E.image (Equiv.swap i (i + 1)) ⊆
      S.image (Equiv.swap i (i + 1)) ∩ Finset.Icc 1 m := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 (hE hb)
  refine Finset.mem_inter.2 ⟨Finset.mem_image_of_mem _ h1, ?_⟩
  rw [Finset.mem_Icc] at h2 ⊢
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- The outputs of the rules through their monomial weight. -/
theorem crossingOutput_eq {S : Finset ℕ} {X Y : CrossingState m k i} {W T : ℕ → ℕ}
    {J drop : Finset ℕ} (h : OutOK X Y W)
    (hT : ∀ t, T t = W t + if t ∈ J \ drop then 2 else 0) :
    crossingOutput (S := S) i X Y T J drop = termOut S i X Y W (J \ drop) := by
  obtain ⟨-, hI, hJ⟩ := h
  refine pureOf_eq _ _ _ _ _ fun t => ?_
  have hmem : (t ∈ (J \ drop).image (Equiv.swap i (i + 1))) ↔
      Equiv.swap i (i + 1) t ∈ J \ drop := by
    conv_lhs => rw [← Equiv.swap_apply_self i (i + 1) t]
    exact (Equiv.injective _).mem_finset_image
  rw [hT]
  simp only [hmem]
  have hg := shift_eq_grading X.corner
  have hg' := shift_eq_grading Y.corner
  simp only [outI, outJ] at hI hJ
  simp only [outWeight, outI, outJ]
  by_cases ht : t = i
  · subst ht
    simp only [Equiv.swap_apply_left, if_true, Nat.cast_add, apply_ite Nat.cast, Nat.cast_zero,
      Nat.cast_ofNat]
    rw [hg.1, hg'.1]
    omega
  · by_cases ht' : t = i + 1
    · subst ht'
      simp only [Equiv.swap_apply_right, ht, if_true, if_false, Nat.cast_add, apply_ite Nat.cast,
        Nat.cast_zero, Nat.cast_ofNat]
      rw [hg.2, hg'.2]
      omega
    · simp only [Equiv.swap_apply_of_ne_of_ne ht ht', ht, ht', if_false, add_zero, Nat.cast_add,
        apply_ite Nat.cast, Nat.cast_zero, Nat.cast_ofNat]

variable {S : Finset ℕ} {X Y Z : CrossingState m k i} {W W' : ℕ → ℕ} {E E' : Finset ℕ}

/-- A vanishing output is zero. -/
theorem termOut_eq_zero (h : Vanishes m X.lower.1 Y.lower.1 (outWeight i X Y W)) :
    termOut S i X Y W E = 0 := by
  rw [termOut, PureElement.ofData, dif_neg fun a => a.2.2.2.2 h]
  rfl

/-- The data of an output. -/
theorem map_termOut_option (h : OutOK X Y W) (hE : E ⊆ S ∩ Finset.Icc 1 m) :
    (PureElement.ofData (S := S.image (Equiv.swap i (i + 1))) X.lower Y.lower (outWeight i X Y W)
      (E.image (Equiv.swap i (i + 1)))).map PureElement.toPure =
      SlicePure.keep m
        ⟨X.lower.1, Y.lower.1, outWeight i X Y W, E.image (Equiv.swap i (i + 1))⟩ :=
  PureElement.map_ofData _ _ _ _ h.possible.min_le h.possible.parity h.possible.support
    (image_swap_subset X.2.1 hE)

/-- Outputs multiply as their data do. -/
theorem termOut_mul (h : OutOK X Z W) (h' : OutOK Z Y W') (hE : E ⊆ S ∩ Finset.Icc 1 m)
    (hE' : E' ⊆ S ∩ Finset.Icc 1 m) :
    termOut S i X Z W E * termOut S i Z Y W' E' =
      if Disjoint E E' then termOut S i X Y (fun t => W t + W' t) (E ∪ E') else 0 := by
  classical
  have e3 := map_termOut_option (h.add h') (Finset.union_subset hE hE')
  rw [termOut, termOut, ofOption_mul_ofOption]
  have hd : Disjoint (E.image (Equiv.swap i (i + 1))) (E'.image (Equiv.swap i (i + 1))) ↔
      Disjoint E E' := Finset.disjoint_image (Equiv.injective _)
  have v1 := fun v : Vanishes m X.lower.1 Z.lower.1 (outWeight i X Z W) =>
    v.add_right X.lower.le Z.lower.le (X.lower.card.trans Z.lower.card.symm) h.possible.min_le
      h'.possible.min_le
  have v2 := fun v : Vanishes m Z.lower.1 Y.lower.1 (outWeight i Z Y W') =>
    v.add_left Z.lower.le Y.lower.le (Z.lower.card.trans Y.lower.card.symm) h.possible.min_le
      h'.possible.min_le
  rw [← outWeight_add h h'] at v1 v2
  have key : ((PureElement.ofData (S := S.image (Equiv.swap i (i + 1))) X.lower Z.lower
      (outWeight i X Z W) (E.image (Equiv.swap i (i + 1)))).bind fun u =>
      (PureElement.ofData (S := S.image (Equiv.swap i (i + 1))) Z.lower Y.lower
        (outWeight i Z Y W') (E'.image (Equiv.swap i (i + 1)))).bind fun v =>
        PureElement.mul u v) =
      if Disjoint E E' then PureElement.ofData X.lower Y.lower
        (outWeight i X Y fun t => W t + W' t) ((E ∪ E').image (Equiv.swap i (i + 1)))
      else none := by
    refine PureElement.option_ext ?_
    rw [PureElement.map_bind_mul, map_termOut_option h hE, map_termOut_option h' hE']
    by_cases d : Disjoint E E'
    · rw [if_pos d, e3, Finset.image_union]
      by_cases n1 : Vanishes m X.lower.1 Z.lower.1 (outWeight i X Z W) <;>
        by_cases n2 : Vanishes m Z.lower.1 Y.lower.1 (outWeight i Z Y W') <;>
        by_cases n : Vanishes m X.lower.1 Y.lower.1 (outWeight i X Y fun t => W t + W' t) <;>
        simp_all [SlicePure.keep, SlicePure.mul, outWeight_add h h']
    · rw [if_neg d]
      by_cases n1 : Vanishes m X.lower.1 Z.lower.1 (outWeight i X Z W) <;>
        by_cases n2 : Vanishes m Z.lower.1 Y.lower.1 (outWeight i Z Y W') <;>
        simp_all [SlicePure.keep, SlicePure.mul]
  rw [key]
  split_ifs <;> rfl

/-- Outputs differentiate as their data do. -/
theorem differential_termOut (h : OutOK X Y W) (hE : E ⊆ S ∩ Finset.Icc 1 m) :
    differential (termOut S i X Y W E) =
      ∑ j ∈ E, termOut S i X Y (SlicePure.raise j W) (E.erase j) := by
  classical
  rw [termOut, differential_ofOption _ (E.image (Equiv.swap i (i + 1))) fun p hp => by
    have := congrArg (Option.map PureElement.toPure) (Option.mem_def.1 hp)
    rw [map_termOut_option h hE, SlicePure.keep] at this
    split_ifs at this
    · exact absurd this (by simp)
    · exact (congrArg SlicePure.gens (Option.some.inj this)).ge,
    Finset.sum_image fun a _ b _ e => Equiv.injective _ e]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [termOut]
  refine congrArg ofOption (PureElement.option_ext ?_)
  have hj' := (Finset.mem_inter.1 (hE hj)).2
  rw [PureElement.map_bind_deriv, map_termOut_option h hE,
    map_termOut_option (h.raise hj') ((Finset.erase_subset _ _).trans hE), outWeight_raise h,
    Finset.image_erase (Equiv.injective _)]
  have v1 := fun v : Vanishes m X.lower.1 Y.lower.1 (outWeight i X Y W) =>
    v.add_right X.lower.le Y.lower.le (X.lower.card.trans Y.lower.card.symm) h.possible.min_le
      (W' := fun t => if t = Equiv.swap i (i + 1) j then 2 else 0) (z := Y.lower.1)
      (fun t => by simp; split <;> omega)
  by_cases n : Vanishes m X.lower.1 Y.lower.1 (outWeight i X Y W)
  · have n' : Vanishes m X.lower.1 Y.lower.1
        (SlicePure.raise (Equiv.swap i (i + 1) j) (outWeight i X Y W)) := v1 n
    simp [SlicePure.keep, n, n']
  · simp [SlicePure.keep, SlicePure.deriv, n, Finset.mem_image_of_mem _ hj]

end BorderedKnot.CrossingLocal
