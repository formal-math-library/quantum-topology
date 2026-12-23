/-
The operations of a positive crossing as terms with windows and monomial weights.
-/
import Canon.Lemmas.BorderedKnot.CrossingVanishing

/-!
# The operations of a positive crossing, term by term

The operations of a positive crossing are sums of outputs, one for each rule that applies to the
windows of the states and the monomial weights at the crossing.  In this form they make sense for
data with vanishing weights as well, where they give zero, so they extend to differentials and
products of inputs.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.CrossingLocal.op_nil`, `BorderedKnot.CrossingLocal.op_single`,
  `BorderedKnot.CrossingLocal.op_pair`, `BorderedKnot.CrossingLocal.op_long`: the operations.
* `BorderedKnot.CrossingLocal.extend_op_single`, `BorderedKnot.CrossingLocal.extend_op_first`,
  `BorderedKnot.CrossingLocal.extend_op_second`: the operations on inputs given by data.
-/

namespace BorderedKnot.CrossingLocal

open SliceState SliceAlgebra DAOperations

attribute [local instance] Classical.propDecidable

variable {m k i : ℕ} {S : Finset ℕ}

/-- The rule with one input applies between `X` and `Y` to the monomial weight `W`. -/
def HasOne (X Y : CrossingState m k i) (W : ℕ → ℕ) : Prop :=
  OneInput X.corner Y.corner (windowAt i X.upper.1) (windowAt i Y.upper.1) (W i) (W (i + 1))

/-- The rule that removes the exterior generator at one position applies between `X` and `Y` to
the monomial weight `W`. -/
def HasRemoving (b : Bool) (X Y : CrossingState m k i) (W : ℕ → ℕ) : Prop :=
  X.corner = .south ∧ Removing b Y.corner (windowAt i X.upper.1) (windowAt i Y.upper.1)
    (W i + riseI b) (W (i + 1) + riseJ b)

/-- The rule with two inputs applies between `X` and `Y`, through the state `z`, to the monomial
weights `W` and `W'`. -/
def HasTwo (X : CrossingState m k i) (z : IdemState m k) (Y : CrossingState m k i)
    (W W' : ℕ → ℕ) : Prop :=
  TwoInput X.corner Y.corner (windowAt i X.upper.1) (windowAt i z.1) (windowAt i Y.upper.1)
    (W i) (W (i + 1)) (W' i) (W' (i + 1))

/-- The outputs of one input given by data. -/
noncomputable def oneTerms (S : Finset ℕ) (X Y : CrossingState m k i) (W : ℕ → ℕ) (J : Finset ℕ) :
    SliceAlgebra m k (S.image (Equiv.swap i (i + 1))) :=
  (if HasOne X Y W then termOut S i X Y W J else 0) +
    ∑ b : Bool, if side i b ∈ J ∧ HasRemoving b X Y W then
      termOut S i X Y (SlicePure.raise (side i b) W) (J.erase (side i b)) else 0

/-- The output of two inputs given by data. -/
noncomputable def twoTerms (S : Finset ℕ) (X : CrossingState m k i) (z : IdemState m k)
    (Y : CrossingState m k i) (W W' : ℕ → ℕ) (J J' : Finset ℕ) :
    SliceAlgebra m k (S.image (Equiv.swap i (i + 1))) :=
  if HasTwo X z Y W W' ∧ Disjoint J J' then
    termOut S i X Y (fun t => W t + W' t) (J ∪ J') else 0

/-- The criterion in the window is monotone in the weights. -/
theorem killed_mono {P Q : Window} {Wi Wj Wi' Wj' : ℤ} {L R : Prop} (hi : Wi ≤ Wi')
    (hj : Wj ≤ Wj') (h : P.Killed Q Wi Wj L R) : P.Killed Q Wi' Wj' L R := by
  simp only [Window.Killed] at *
  grind (splits := 40) only

/-- Outputs of the rules killed in the window are zero, whatever their weights. -/
theorem crossingOutput_eq_zero_of_dead {X Y : CrossingState m k i} {W T : ℕ → ℕ}
    {J drop : Finset ℕ} (hT : ∀ t, T t = W t + if t ∈ J \ drop then 2 else 0)
    (hd : Dead X.corner Y.corner (windowAt i X.upper.1) (windowAt i Y.upper.1) (W i) (W (i + 1))
      (LeftCover i X.lower.1 Y.lower.1 (outWeight i X Y W))
      (RightCover m i X.lower.1 Y.lower.1 (outWeight i X Y W))) :
    crossingOutput (S := S) i X Y T J drop = 0 := by
  have hk : Vanishes m X.lower.1 Y.lower.1 (outWeight i X Y W) := by
    refine vanishes_of_killed X.2.1.1 X.2.1.2 id id ?_
    rw [OutOK.window_lower, OutOK.window_lower]
    refine killed_mono ?_ ?_ hd
    · rw [outWeight, if_pos rfl]
      exact Int.self_le_toNat _
    · rw [outWeight, if_neg (Nat.succ_ne_self i), if_pos rfl]
      exact Int.self_le_toNat _
  unfold crossingOutput pureOf
  split_ifs with hpos
  swap
  · rfl
  rw [PureElement.ofData, dif_neg]
  · rfl
  intro ha
  refine ha.2.2.2.2 ?_
  convert hk using 1
  funext t
  have hmem : (t ∈ (J \ drop).image (Equiv.swap i (i + 1))) ↔
      Equiv.swap i (i + 1) t ∈ J \ drop := by
    conv_lhs => rw [← Equiv.swap_apply_self i (i + 1) t]
    exact (Equiv.injective _).mem_finset_image
  simp only [hT, hmem]
  have hg := shift_eq_grading X.corner
  have hg' := shift_eq_grading Y.corner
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
      omega

/-- A pure element joins close windows with possible weights. -/
theorem admissible_pure (p : PureElement m k S) (hi : 1 ≤ i) :
    Admissible (windowAt i p.left.1) (windowAt i p.right.1) (p.weight i) (p.weight (i + 1)) := by
  refine ⟨fun hf => p.not_vanishes (Or.inl fun hc => ?_), (possible_weight p).balanced i⟩
  simp only [Window.Far, atWest_windowAt hi, atMid_windowAt, beyond_windowAt,
    show ∀ z, (windowAt i z).above = countFrom z (i + 1) from fun _ => rfl] at hf
  have h1 := hc (i - 1)
  have h2 := hc i
  have h3 := hc (i + 1)
  rw [Nat.sub_add_cancel hi] at h1
  rw [show i + 1 + 1 = i + 2 from rfl] at h3
  omega

/-- From the south corner the printed conditions are those of the rules. -/
theorem south_iff {Y : Corner} {x y : Window} {p q : ℕ} (hx : FitsWindow .south x)
    (hY : FitsWindow Y y) (h : Admissible x y p q) :
    ((Y = .south ∧ p = q) ↔ OneInput .south Y x y p q) ∧
      ((Y = .east ∧ q = p) ∨ (Y = .north ∧ q = p + 1) ∨ (Y = .west ∧ q = p + 2) ↔
        Removing true Y x y (p + riseI true) (q + riseJ true)) ∧
      ((Y = .west ∧ p = q) ∨ (Y = .north ∧ p = q + 1) ∨ (Y = .east ∧ p = q + 2) ↔
        Removing false Y x y (p + riseI false) (q + riseJ false)) := by
  cases Y <;>
    simp only [OneInput, Removing, Initial, riseI, riseJ, FitsWindow, Admissible, Balanced,
      reduceCtorEq, Bool.false_eq_true, if_true, if_false, Window.Far, Window.atWest,
      Window.atMid, Window.beyond, gapI, gapJ] at * <;>
    grind (splits := 40) only

/-- The operations without input. -/
theorem op_nil (X Y : CrossingState m k i) :
    (positiveCrossing m k S i).op X [] Y =
      if NoInput X.corner ∧ Y.corner = .south ∧ X.upper = Y.upper then
        termOut S i X Y (fun _ => 0) ∅ else 0 := by
  simp only [positiveCrossing]
  by_cases he : X.upper = Y.upper
  · rw [if_pos (show Composable X.upper ([] : List (PureElement m k S)) Y.upper from he)]
    by_cases h : (X.corner = .west ∨ X.corner = .east) ∧ Y.corner = .south
    · rw [if_pos h, if_pos ⟨h.1, h.2, he⟩,
        crossingOutput_eq (W := fun _ => 0) (outOK_noInput h.1 h.2 he) fun t => by simp,
        Finset.sdiff_self]
    · rw [if_neg h, if_neg fun a => h ⟨a.1, a.2.1⟩]
  · rw [if_neg (show ¬ Composable X.upper ([] : List (PureElement m k S)) Y.upper from he),
      if_neg fun a => he a.2.2]

/-- The operations with one input. -/
theorem op_single (X Y : CrossingState m k i) (a : PureElement m k S) :
    (positiveCrossing m k S i).op X [a] Y =
      if a.left = X.upper ∧ a.right = Y.upper then oneTerms S X Y a.weight a.gens else 0 := by
  simp only [positiveCrossing]
  by_cases hc : a.left = X.upper ∧ a.right = Y.upper
  swap
  · rw [if_neg hc, if_neg (show ¬ Composable X.upper [a] Y.upper from hc)]
  rw [if_pos hc, if_pos (show Composable X.upper [a] Y.upper from hc)]
  obtain ⟨hl, hr⟩ := hc
  have hadm := admissible_pure (i := i) a X.2.1.1
  rw [hl, hr] at hadm
  have hP : Possible m X.upper.1 Y.upper.1 a.weight := hl ▸ hr ▸ possible_weight a
  have hkeep : HasOne X Y a.weight →
      crossingOutput (S := S) i X Y a.totalWeight a.gens ∅ =
        termOut S i X Y a.weight a.gens := fun h => by
    rw [crossingOutput_eq (outOK_oneInput hP h) fun t => by simp [PureElement.totalWeight],
      Finset.sdiff_empty]
  have hdrop : ∀ b, side i b ∈ a.gens → HasRemoving b X Y a.weight →
      crossingOutput (S := S) i X Y a.totalWeight a.gens {side i b} =
        termOut S i X Y (SlicePure.raise (side i b) a.weight) (a.gens.erase (side i b)) :=
    fun b hb h => by
    rw [crossingOutput_eq (outOK_removing h.1 hP h.2) fun t => ?_,
      Finset.sdiff_singleton_eq_erase]
    simp only [PureElement.totalWeight, SlicePure.raise, Finset.mem_sdiff, Finset.mem_singleton]
    by_cases ht : t = side i b
    · subst ht; simp [hb]
    · simp [ht]
  unfold crossingOne oneTerms
  simp only
  by_cases hX : X.corner = .south
  · obtain ⟨e1, e2, e3⟩ := south_iff (hX ▸ fitsWindow_upper X) (fitsWindow_upper Y) hadm
    rw [if_pos hX]
    have hr' : ∀ b, HasRemoving b X Y a.weight ↔ Removing b Y.corner (windowAt i X.upper.1)
        (windowAt i Y.upper.1) (a.weight i + riseI b) (a.weight (i + 1) + riseJ b) :=
      fun b => and_iff_right hX
    have ho : HasOne X Y a.weight ↔ Y.corner = .south ∧ a.weight i = a.weight (i + 1) := by
      rw [HasOne, hX]; exact e1.symm
    rw [Fintype.sum_bool]
    by_cases hY : Y.corner = .south
    · have hn : ∀ b, ¬ HasRemoving b X Y a.weight := fun b h => by
        have := h.2.2
        rw [hY] at this
        cases b <;> simp at this
      rw [if_pos hY]
      simp only [hn, and_false, if_false, add_zero]
      by_cases h : a.weight i = a.weight (i + 1)
      · rw [if_pos h, if_pos (ho.2 ⟨hY, h⟩), hkeep (ho.2 ⟨hY, h⟩)]
      · rw [if_neg h, if_neg fun h' => h (ho.1 h').2]
    · rw [if_neg hY, if_neg fun h' => hY (ho.1 h').1, zero_add]
      refine (add_comm _ _).trans (congr_arg₂ (· + ·) ?_ ?_)
      · refine ite_congr (propext (and_congr_right fun _ => e2.trans (hr' true).symm))
          (fun h => ?_) fun _ => rfl
        exact hdrop true h.1 h.2
      · refine ite_congr (propext (and_congr_right fun _ => e3.trans (hr' false).symm))
          (fun h => ?_) fun _ => rfl
        exact hdrop false h.1 h.2
  · rw [if_neg hX, Finset.sum_eq_zero fun b _ => if_neg fun h => hX h.2.1, add_zero]
    refine ite_congr (propext ?_) hkeep fun _ => rfl
    exact moves_iff (fitsWindow_upper X) (fitsWindow_upper Y) hadm hX

/-- The operations with two inputs. -/
theorem op_pair (X Y : CrossingState m k i) (a b : PureElement m k S) :
    (positiveCrossing m k S i).op X [a, b] Y =
      if a.left = X.upper ∧ b.left = a.right ∧ b.right = Y.upper then
        twoTerms S X a.right Y a.weight b.weight a.gens b.gens else 0 := by
  simp only [positiveCrossing]
  by_cases hc : a.left = X.upper ∧ b.left = a.right ∧ b.right = Y.upper
  swap
  · rw [if_neg hc, if_neg (show ¬ Composable X.upper [a, b] Y.upper from hc)]
  rw [if_pos hc, if_pos (show Composable X.upper [a, b] Y.upper from hc)]
  obtain ⟨hl, hz, hr⟩ := hc
  have hadm := admissible_pure (i := i) a X.2.1.1
  rw [hl] at hadm
  have hadm' := admissible_pure (i := i) b X.2.1.1
  rw [hz, hr] at hadm'
  have hP : Possible m X.upper.1 a.right.1 a.weight := hl ▸ possible_weight a
  have hP' : Possible m a.right.1 Y.upper.1 b.weight := hz ▸ hr ▸ possible_weight b
  have hT : Disjoint a.gens b.gens → ∀ t, a.totalWeight t + b.totalWeight t =
      a.weight t + b.weight t + if t ∈ (a.gens ∪ b.gens) \ ∅ then 2 else 0 := fun hd t => by
    simp only [PureElement.totalWeight, Finset.sdiff_empty, Finset.mem_union]
    by_cases h1 : t ∈ a.gens
    · simp [h1, Finset.disjoint_left.1 hd h1]; omega
    · by_cases h2 : t ∈ b.gens <;> simp [h1, h2] <;> omega
  have hsame : Disjoint a.gens b.gens → HasTwo X a.right Y a.weight b.weight →
      crossingOutput (S := S) i X Y (fun t => a.totalWeight t + b.totalWeight t)
          (a.gens ∪ b.gens) ∅ =
        termOut S i X Y (fun t => a.weight t + b.weight t) (a.gens ∪ b.gens) := fun hd h => by
    rw [crossingOutput_eq (outOK_twoInput hP hP' h) (hT hd), Finset.sdiff_empty]
  unfold crossingTwo twoTerms
  simp only
  by_cases hd : Disjoint a.gens b.gens
  swap
  · rw [if_neg fun h => hd h.2.2.1, if_neg fun h => hd h.2]
  by_cases hXY : X.corner = .south ∧ Y.corner ≠ .south
  swap
  · have hn : ¬ HasTwo X a.right Y a.weight b.weight := fun h => hXY ⟨h.1, fun hY => by
      obtain ⟨-, -, h | h | h | h⟩ := h
      · rw [hY] at h; exact h
      all_goals
        obtain ⟨h, -⟩ := h
        rw [hY] at h
        exact h⟩
    rw [if_neg fun h => hXY ⟨h.1, h.2.1⟩, if_neg fun h => hn h.1]
  have hwin := changes_iff_or_dead
    (L := LeftCover i X.lower.1 Y.lower.1 (outWeight i X Y fun t => a.weight t + b.weight t))
    (R := RightCover m i X.lower.1 Y.lower.1 (outWeight i X Y fun t => a.weight t + b.weight t))
    (bits_windowAt i X.upper.1) (bits_windowAt i a.right.1) (bits_windowAt i Y.upper.1)
    (hXY.1 ▸ fitsWindow_upper X) (fitsWindow_upper Y) hadm hadm' hXY.2
  have hcond : ∀ P : Prop, (X.corner = .south ∧ Y.corner ≠ .south ∧ Disjoint a.gens b.gens ∧ P) ↔
      P := fun P => ⟨fun h => h.2.2.2, fun h => ⟨hXY.1, hXY.2, hd, h⟩⟩
  rcases hwin with hiff | hdead
  · refine ite_congr (propext ?_) (fun h => hsame hd h.1) fun _ => rfl
    rw [hcond, and_iff_left hd, HasTwo, hXY.1]
    exact hiff
  · rw [← hXY.1] at hdead
    have hz0 := crossingOutput_eq_zero_of_dead (S := S)
      (W := fun t => a.weight t + b.weight t) (hT hd) (by push_cast; exact hdead)
    rw [hz0, ite_self]
    split_ifs with h
    · exact (hz0.symm.trans (hsame hd h.1))
    · rfl

/-- There are no operations with three or more inputs. -/
theorem op_long (X Y : CrossingState m k i) (as : List (PureElement m k S))
    (h : 3 ≤ as.length) : (positiveCrossing m k S i).op X as Y = 0 := by
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · simp [positiveCrossing]

/-- Vanishing data give zero with one input. -/
theorem oneTerms_eq_zero {X Y : CrossingState m k i} {W : ℕ → ℕ} {J : Finset ℕ}
    (hP : Possible m X.upper.1 Y.upper.1 W) (hv : Vanishes m X.upper.1 Y.upper.1 W) :
    oneTerms S X Y W J = 0 := by
  rw [oneTerms, Finset.sum_eq_zero fun b _ => ?_, add_zero]
  · split_ifs with h
    · exact termOut_oneInput_eq_zero hP h hv
    · rfl
  · split_ifs with h
    · exact termOut_removing_eq_zero h.2.1 hP h.2.2 hv
    · rfl

/-- Vanishing data give zero with two inputs. -/
theorem twoTerms_eq_zero {X Y : CrossingState m k i} {z : IdemState m k} {W W' : ℕ → ℕ}
    {J J' : Finset ℕ} (hP : Possible m X.upper.1 z.1 W) (hP' : Possible m z.1 Y.upper.1 W')
    (hv : Vanishes m X.upper.1 z.1 W ∨ Vanishes m z.1 Y.upper.1 W') :
    twoTerms S X z Y W W' J J' = 0 := by
  rw [twoTerms]
  split_ifs with h
  · exact termOut_twoInput_eq_zero hP hP' h.1 hv
  · rfl

variable {x y : IdemState m k} {W : ℕ → ℕ} {J : Finset ℕ}

/-- Possible data give no pure element only when the weight vanishes. -/
theorem ofData_cases (hP : Possible m x.1 y.1 W) (hJ : J ⊆ S ∩ Finset.Icc 1 m) :
    Vanishes m x.1 y.1 W ∧ PureElement.ofData (S := S) x y W J = none ∨
      ∃ p : PureElement m k S, PureElement.ofData x y W J = some p ∧ p.left = x ∧
        p.right = y ∧ p.weight = W ∧ p.gens = J := by
  by_cases hv : Vanishes m x.1 y.1 W
  · exact Or.inl ⟨hv, dif_neg fun a => a.2.2.2.2 hv⟩
  · exact Or.inr ⟨_, dif_pos ⟨hP.min_le, hP.parity, hP.support, hJ, hv⟩, rfl, rfl, rfl, rfl⟩

/-- The operations with one input, on an input given by data. -/
theorem extend_op_single (hP : Possible m x.1 y.1 W) (hJ : J ⊆ S ∩ Finset.Icc 1 m)
    (X Y : CrossingState m k i) :
    extend (fun u => (positiveCrossing m k S i).op X [u] Y)
        (ofOption (PureElement.ofData x y W J)) =
      if x = X.upper ∧ y = Y.upper then oneTerms S X Y W J else 0 := by
  rcases ofData_cases (S := S) hP hJ with ⟨hv, e⟩ | ⟨p, e, h1, h2, h3, h4⟩
  · rw [e, ofOption, map_zero]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact (oneTerms_eq_zero hP hv).symm
    · rfl
  · rw [e, ofOption, extend_basisElem, op_single, h1, h2, h3, h4]

/-- The operations with two inputs, the first given by data. -/
theorem extend_op_first (hP : Possible m x.1 y.1 W) (hJ : J ⊆ S ∩ Finset.Icc 1 m)
    (c : PureElement m k S) (X Y : CrossingState m k i) :
    extend (fun u => (positiveCrossing m k S i).op X [u, c] Y)
        (ofOption (PureElement.ofData x y W J)) =
      if x = X.upper ∧ c.left = y ∧ c.right = Y.upper then
        twoTerms S X y Y W c.weight J c.gens else 0 := by
  rcases ofData_cases (S := S) hP hJ with ⟨hv, e⟩ | ⟨p, e, h1, h2, h3, h4⟩
  · rw [e, ofOption, map_zero]
    split_ifs with h
    · obtain ⟨rfl, rfl, hr⟩ := h
      exact (twoTerms_eq_zero hP (hr ▸ possible_weight c) (Or.inl hv)).symm
    · rfl
  · rw [e, ofOption, extend_basisElem, op_pair, h1, h2, h3, h4]

/-- The operations with two inputs, the second given by data. -/
theorem extend_op_second (hP : Possible m x.1 y.1 W) (hJ : J ⊆ S ∩ Finset.Icc 1 m)
    (a : PureElement m k S) (X Y : CrossingState m k i) :
    extend (fun u => (positiveCrossing m k S i).op X [a, u] Y)
        (ofOption (PureElement.ofData x y W J)) =
      if a.left = X.upper ∧ x = a.right ∧ y = Y.upper then
        twoTerms S X a.right Y a.weight W a.gens J else 0 := by
  rcases ofData_cases (S := S) hP hJ with ⟨hv, e⟩ | ⟨p, e, h1, h2, h3, h4⟩
  · rw [e, ofOption, map_zero]
    split_ifs with h
    · obtain ⟨hl, rfl, rfl⟩ := h
      exact (twoTerms_eq_zero (hl ▸ possible_weight a) hP (Or.inr hv)).symm
    · rfl
  · rw [e, ofOption, extend_basisElem, op_pair, h1, h2, h3, h4]

end BorderedKnot.CrossingLocal
