/-
Composites of two operations of the bimodule of a positive crossing.
-/
import Canon.Lemmas.BorderedKnot.CrossingRule

/-!
# Composites at a positive crossing

A composite of two operations of a positive crossing runs through a generator that is fixed by a
corner and the state passed on the way.  The products of the outputs are again outputs of the
composed data, so each composite is a sum of such outputs, one for each pair of rules and each
corner in the middle.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.CrossingLocal.sum_upper`: the sum over the generators over a state.
* `BorderedKnot.CrossingLocal.sum_nil_single` and its companions: the composites.
-/

namespace BorderedKnot.CrossingLocal

open SliceState SliceAlgebra DAOperations

attribute [local instance] Classical.propDecidable

variable {m k i : ℕ} {S : Finset ℕ}

/-- The operations of the positive crossing on its generators as corners with a state above. -/
noncomputable def posOp (S : Finset ℕ) (X : CrossingState m k i) (as : List (PureElement m k S))
    (Y : CrossingState m k i) : SliceAlgebra m k (S.image (Equiv.swap i (i + 1))) :=
  (positiveCrossing m k S i).op X as Y

/-- The operations without input. -/
theorem posOp_nil (X Y : CrossingState m k i) :
    posOp S X [] Y =
      if NoInput X.corner ∧ Y.corner = .south ∧ X.upper = Y.upper then
        termOut S i X Y (fun _ => 0) ∅ else 0 :=
  op_nil X Y

/-- The operations with one input. -/
theorem posOp_single (X Y : CrossingState m k i) (a : PureElement m k S) :
    posOp S X [a] Y =
      if a.left = X.upper ∧ a.right = Y.upper then oneTerms S X Y a.weight a.gens else 0 :=
  op_single X Y a

/-- The operations with two inputs. -/
theorem posOp_pair (X Y : CrossingState m k i) (a b : PureElement m k S) :
    posOp S X [a, b] Y =
      if a.left = X.upper ∧ b.left = a.right ∧ b.right = Y.upper then
        twoTerms S X a.right Y a.weight b.weight a.gens b.gens else 0 :=
  op_pair X Y a b

/-- The rule with one input gives a possible output. -/
theorem HasOne.outOK {X Y : CrossingState m k i} {W : ℕ → ℕ}
    (hP : Possible m X.upper.1 Y.upper.1 W) (h : HasOne X Y W) : OutOK X Y W :=
  outOK_oneInput hP h

/-- The rule that removes an exterior generator gives a possible output. -/
theorem HasRemoving.outOK {b : Bool} {X Y : CrossingState m k i} {W : ℕ → ℕ}
    (hP : Possible m X.upper.1 Y.upper.1 W) (h : HasRemoving b X Y W) :
    OutOK X Y (SlicePure.raise (side i b) W) :=
  outOK_removing h.1 hP h.2

/-- The rule with two inputs gives a possible output. -/
theorem HasTwo.outOK {X Y : CrossingState m k i} {z : IdemState m k} {W W' : ℕ → ℕ}
    (hP : Possible m X.upper.1 z.1 W) (hP' : Possible m z.1 Y.upper.1 W')
    (h : HasTwo X z Y W W') : OutOK X Y fun t => W t + W' t :=
  outOK_twoInput hP hP' h

/-- `1` for a condition that holds and `0` otherwise, in the field with two elements. -/
noncomputable def mark (P : Prop) : ZMod 2 := (count P : ℤ)

/-- The mark of a condition that holds. -/
theorem mark_of {P : Prop} (h : P) : mark P = 1 := by simp [mark, count, h]

/-- The mark of a condition that fails. -/
theorem mark_of_not {P : Prop} (h : ¬ P) : mark P = 0 := by simp [mark, count, h]

/-- A term that is present under a condition, as a multiple. -/
theorem ite_eq_mark_smul {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (P : Prop)
    [Decidable P] (v : V) : (if P then v else 0) = mark P • v := by
  by_cases h : P <;> simp [mark_of, mark_of_not, h]

/-- An even number of times, or zero. -/
theorem cast_smul_eq_zero {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {n : ℤ} {v : V}
    (h : n % 2 = 0 ∨ v = 0) : (n : ZMod 2) • v = 0 := by
  rcases h with h | h
  · rw [(ZMod.intCast_zmod_eq_zero_iff_dvd n 2).2 (Int.dvd_of_emod_eq_zero h), zero_smul]
  · rw [h, smul_zero]

/-- A sum over a set of positions of terms that vanish away from the crossing. -/
theorem sum_side {V : Type*} [AddCommMonoid V] (i : ℕ) (J : Finset ℕ) (g : ℕ → V)
    (h : ∀ j ∈ J, j ≠ i → j ≠ i + 1 → g j = 0) :
    ∑ j ∈ J, g j = ∑ b : Bool, if side i b ∈ J then g (side i b) else 0 := by
  rw [Fintype.sum_bool, ← Finset.sum_pair (f := fun j => if j ∈ J then g j else 0)
    (show side i true ≠ side i false by simp [side]), ← Finset.sum_filter]
  refine (Finset.sum_subset ?_ fun j hj hj' => h j hj ?_ ?_).symm
  · exact fun j hj => (Finset.mem_filter.1 hj).2
  · rintro rfl
    exact hj' (Finset.mem_filter.2 ⟨by simp [side], hj⟩)
  · rintro rfl
    exact hj' (Finset.mem_filter.2 ⟨by simp [side], hj⟩)

/-- An output killed in the window is zero, whatever its weights. -/
theorem termOut_eq_zero_of_killed {X Y : CrossingState m k i} {W : ℕ → ℕ} {E : Finset ℕ}
    (hd : Dead X.corner Y.corner (windowAt i X.upper.1) (windowAt i Y.upper.1) (W i) (W (i + 1))
      (LeftCover i X.lower.1 Y.lower.1 (outWeight i X Y W))
      (RightCover m i X.lower.1 Y.lower.1 (outWeight i X Y W))) :
    termOut S i X Y W E = 0 := by
  refine termOut_eq_zero (vanishes_of_killed X.2.1.1 X.2.1.2 id id ?_)
  rw [OutOK.window_lower, OutOK.window_lower]
  refine killed_mono ?_ ?_ hd
  · rw [outWeight, if_pos rfl]
    exact Int.self_le_toNat _
  · rw [outWeight, if_neg (Nat.succ_ne_self i), if_pos rfl]
    exact Int.self_le_toNat _

/-- The generator over a state with a corner that fits, at the crossing of a given generator. -/
def stateAt (X : CrossingState m k i) (u : IdemState m k) {q : Corner} (h : q.Fits i u.1) :
    CrossingState m k i :=
  ⟨(q, u), X.2.1, h⟩

/-- The sum over the generators over a state runs over the corners that fit. -/
theorem sum_upper {V : Type*} [AddCommMonoid V] (X : CrossingState m k i) (u : IdemState m k)
    (f : CrossingState m k i → V) (hf : ∀ Z, Z.upper ≠ u → f Z = 0) :
    ∑ Z, f Z = ∑ q : Corner, if h : q.Fits i u.1 then f (stateAt X u h) else 0 := by
  refine (Finset.sum_fiberwise Finset.univ CrossingState.corner f).symm.trans ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : q.Fits i u.1
  · rw [dif_pos h]
    refine Finset.sum_eq_single (stateAt X u h) ?_ ?_
    · intro Z hZ hne
      refine hf Z fun e => hne ?_
      have hc := (Finset.mem_filter.1 hZ).2
      exact Subtype.ext (Prod.ext hc e)
    · intro hn
      refine (hn ?_).elim
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, rfl⟩
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun Z hZ => hf Z fun e => h ?_
    have hc := (Finset.mem_filter.1 hZ).2
    subst hc
    subst e
    exact Z.2.2

/-- Two outputs that are present under conditions multiply to one. -/
theorem ite_termOut_mul {P Q : Prop} [Decidable P] [Decidable Q] {X Z Y : CrossingState m k i}
    {W W' : ℕ → ℕ}
    {E E' : Finset ℕ} (hP : P → OutOK X Z W) (hQ : Q → OutOK Z Y W')
    (hE : E ⊆ S ∩ Finset.Icc 1 m) (hE' : E' ⊆ S ∩ Finset.Icc 1 m) :
    (if P then termOut S i X Z W E else 0) * (if Q then termOut S i Z Y W' E' else 0) =
      if P ∧ Q ∧ Disjoint E E' then termOut S i X Y (fun t => W t + W' t) (E ∪ E') else 0 := by
  by_cases hp : P
  · by_cases hq : Q
    · rw [if_pos hp, if_pos hq, termOut_mul (hP hp) (hQ hq) hE hE']
      simp [hp, hq]
    · simp [hq]
  · simp [hp]

/-- A rule with one input ends in a corner that fits. -/
theorem fits_of_oneInput {X q : Corner} {x : Window} {y : Finset ℕ} {p r : ℤ}
    (h : OneInput X q x (windowAt i y) p r) : q.Fits i y :=
  fitsWindow_windowAt.1 h.1

/-- The composite of no input and one input. -/
theorem sum_nil_single (X Y : CrossingState m k i) (a : PureElement m k S) :
    ∑ Z : CrossingState m k i, posOp S X [] Z * posOp S Z [a] Y =
      if a.left = X.upper ∧ a.right = Y.upper then
        (if NoInput X.corner ∧ OneInput .south Y.corner (windowAt i X.upper.1)
            (windowAt i Y.upper.1) (a.weight i) (a.weight (i + 1)) then
          termOut S i X Y a.weight a.gens else 0) +
        ∑ b : Bool, if side i b ∈ a.gens ∧ NoInput X.corner ∧
            Removing b Y.corner (windowAt i X.upper.1) (windowAt i Y.upper.1)
              (a.weight i + riseI b) (a.weight (i + 1) + riseJ b) then
          termOut S i X Y (SlicePure.raise (side i b) a.weight) (a.gens.erase (side i b)) else 0
      else 0 := by
  by_cases hn : NoInput X.corner
  swap
  · rw [Finset.sum_eq_zero fun Z _ => by rw [posOp_nil, if_neg fun h => hn h.1, zero_mul]]
    simp [hn]
  have hS : Corner.Fits i X.upper.1 .south := by
    have := X.2.2
    rcases hn with h | h <;>
    · rw [show X.1.1 = _ from h] at this
      exact this.1
  refine (Finset.sum_eq_single (stateAt X X.upper hS) (fun Z _ hne => ?_) fun h =>
    absurd (Finset.mem_univ _) h).trans ?_
  · rw [posOp_nil, if_neg fun h => hne (Subtype.ext (Prod.ext h.2.1 h.2.2.symm)), zero_mul]
  rw [posOp_nil, posOp_single, if_pos ⟨hn, rfl, rfl⟩]
  by_cases hc : a.left = X.upper ∧ a.right = Y.upper
  swap
  · rw [if_neg hc, if_neg (show ¬ (a.left = (stateAt X X.upper hS).upper ∧ _) from hc), mul_zero]
  rw [if_pos hc, if_pos (show a.left = (stateAt X X.upper hS).upper ∧ _ from hc)]
  obtain ⟨hl, hr⟩ := hc
  have hP : Possible m (stateAt X X.upper hS).upper.1 Y.upper.1 a.weight :=
    hl ▸ hr ▸ possible_weight a
  have h0 : OutOK X (stateAt X X.upper hS) fun _ => 0 := outOK_noInput hn rfl rfl
  have hmul : ∀ {Q : Prop} [Decidable Q] {W : ℕ → ℕ} {E : Finset ℕ},
      (Q → OutOK (stateAt X X.upper hS) Y W) → E ⊆ S ∩ Finset.Icc 1 m →
      termOut S i X (stateAt X X.upper hS) (fun _ => 0) ∅ *
          (if Q then termOut S i (stateAt X X.upper hS) Y W E else 0) =
        if Q then termOut S i X Y W E else 0 := fun {Q} _ {W E} hQ hE => by
    split_ifs with h
    · rw [termOut_mul h0 (hQ h) (Finset.empty_subset _) hE, if_pos (Finset.disjoint_empty_left _)]
      simp
    · rw [mul_zero]
  rw [oneTerms, mul_add, Finset.mul_sum, hmul (HasOne.outOK hP) a.gens_subset]
  refine congr_arg₂ (· + ·) (ite_congr (propext (and_iff_right hn).symm) (fun _ => rfl)
    fun _ => rfl) (Finset.sum_congr rfl fun b _ => ?_)
  refine (hmul (fun h => HasRemoving.outOK hP h.2)
    ((Finset.erase_subset _ _).trans a.gens_subset)).trans ?_
  refine ite_congr (propext (and_congr_right fun _ => ?_)) (fun _ => rfl) fun _ => rfl
  exact ⟨fun h => ⟨hn, h.2⟩, fun h => ⟨rfl, h.2⟩⟩

/-- The composite of one input and no input. -/
theorem sum_single_nil (X Y : CrossingState m k i) (a : PureElement m k S) :
    ∑ Z : CrossingState m k i, posOp S X [a] Z * posOp S Z [] Y =
      if a.left = X.upper ∧ a.right = Y.upper then
        ∑ q : Corner, ((if NoInput q ∧ Y.corner = .south ∧ OneInput X.corner q
            (windowAt i X.upper.1) (windowAt i Y.upper.1) (a.weight i) (a.weight (i + 1)) then
          termOut S i X Y a.weight a.gens else 0) +
        ∑ b : Bool, if side i b ∈ a.gens ∧ NoInput q ∧ Y.corner = .south ∧ X.corner = .south ∧
            Removing b q (windowAt i X.upper.1) (windowAt i Y.upper.1)
              (a.weight i + riseI b) (a.weight (i + 1) + riseJ b) then
          termOut S i X Y (SlicePure.raise (side i b) a.weight) (a.gens.erase (side i b)) else 0)
      else 0 := by
  refine (sum_upper X Y.upper (fun Z => posOp S X [a] Z * posOp S Z [] Y)
    fun Z hZ => ?_).trans ?_
  · rw [posOp_nil, if_neg fun h => hZ h.2.2, mul_zero]
  by_cases hc : a.left = X.upper ∧ a.right = Y.upper
  swap
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs with h
    · rw [posOp_single, if_neg (show ¬ (_ ∧ a.right = (stateAt X Y.upper h).upper) from hc),
        zero_mul]
    · rfl
  rw [if_pos hc]
  obtain ⟨hl, hr⟩ := hc
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q.Fits i Y.upper.1
  swap
  · rw [dif_neg hq, Finset.sum_eq_zero fun b _ =>
      if_neg fun h => hq (fitsWindow_windowAt.1 h.2.2.2.2.1), add_zero,
      if_neg fun h => hq (fits_of_oneInput h.2.2)]
  rw [dif_pos hq]
  have hP : Possible m X.upper.1 (stateAt X Y.upper hq).upper.1 a.weight :=
    hl ▸ hr ▸ possible_weight a
  rw [posOp_single, if_pos (show _ ∧ a.right = (stateAt X Y.upper hq).upper from ⟨hl, hr⟩),
    posOp_nil,
    oneTerms, add_mul, Finset.sum_mul]
  have hQ : NoInput (stateAt X Y.upper hq).corner ∧ Y.corner = .south ∧
      (stateAt X Y.upper hq).upper = Y.upper → OutOK (stateAt X Y.upper hq) Y fun _ => 0 :=
    fun h => outOK_noInput h.1 h.2.1 rfl
  refine congr_arg₂ (· + ·) ?_ (Finset.sum_congr rfl fun b _ => ?_)
  · refine (ite_termOut_mul (HasOne.outOK hP) hQ a.gens_subset (Finset.empty_subset _)).trans ?_
    refine ite_congr (propext ⟨fun h => ⟨h.2.1.1, h.2.1.2.1, h.1⟩,
      fun h => ⟨h.2.2, ⟨h.1, h.2.1, rfl⟩, Finset.disjoint_empty_right _⟩⟩) (fun _ => ?_)
      fun _ => rfl
    simp
  · refine (ite_termOut_mul (fun h => HasRemoving.outOK hP h.2) hQ
      ((Finset.erase_subset _ _).trans a.gens_subset) (Finset.empty_subset _)).trans ?_
    refine ite_congr (propext ⟨fun h => ⟨h.1.1, h.2.1.1, h.2.1.2.1, h.1.2⟩,
      fun h => ⟨⟨h.1, h.2.2.2⟩, ⟨h.2.1, h.2.2.1, rfl⟩, Finset.disjoint_empty_right _⟩⟩)
      (fun _ => ?_) fun _ => rfl
    simp

/-- The composite of one input and one input. -/
theorem sum_single_single (X Y : CrossingState m k i) (a c : PureElement m k S) :
    ∑ Z : CrossingState m k i, posOp S X [a] Z * posOp S Z [c] Y =
      if a.left = X.upper ∧ c.left = a.right ∧ c.right = Y.upper then
        ∑ q : Corner, ((if (OneInput X.corner q (windowAt i X.upper.1) (windowAt i a.right.1)
              (a.weight i) (a.weight (i + 1)) ∧
            OneInput q Y.corner (windowAt i a.right.1) (windowAt i Y.upper.1)
              (c.weight i) (c.weight (i + 1))) ∧ Disjoint a.gens c.gens then
          termOut S i X Y (fun t => a.weight t + c.weight t) (a.gens ∪ c.gens) else 0) +
        (∑ b : Bool, if side i b ∈ a.gens ∧ (X.corner = .south ∧
            Removing b q (windowAt i X.upper.1) (windowAt i a.right.1)
              (a.weight i + riseI b) (a.weight (i + 1) + riseJ b) ∧
            OneInput q Y.corner (windowAt i a.right.1) (windowAt i Y.upper.1)
              (c.weight i) (c.weight (i + 1))) ∧ Disjoint (a.gens.erase (side i b)) c.gens then
          termOut S i X Y (SlicePure.raise (side i b) fun t => a.weight t + c.weight t)
            (a.gens.erase (side i b) ∪ c.gens) else 0) +
        ∑ b : Bool, if side i b ∈ c.gens ∧ (q = .south ∧
            OneInput X.corner q (windowAt i X.upper.1) (windowAt i a.right.1)
              (a.weight i) (a.weight (i + 1)) ∧
            Removing b Y.corner (windowAt i a.right.1) (windowAt i Y.upper.1)
              (c.weight i + riseI b) (c.weight (i + 1) + riseJ b)) ∧
            Disjoint a.gens (c.gens.erase (side i b)) then
          termOut S i X Y (SlicePure.raise (side i b) fun t => a.weight t + c.weight t)
            (a.gens ∪ c.gens.erase (side i b)) else 0)
      else 0 := by
  refine (sum_upper X a.right (fun Z => posOp S X [a] Z * posOp S Z [c] Y)
    fun Z hZ => ?_).trans ?_
  · rw [posOp_single, if_neg fun h => hZ h.2.symm, zero_mul]
  by_cases hc : a.left = X.upper ∧ c.left = a.right ∧ c.right = Y.upper
  swap
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs with h
    · rw [posOp_single, posOp_single]
      by_cases h1 : a.left = X.upper
      · rw [if_neg (c := c.left = (stateAt X a.right h).upper ∧ c.right = Y.upper)
          fun h2 => hc ⟨h1, h2⟩, mul_zero]
      · rw [if_neg (c := a.left = X.upper ∧ _) fun h2 => h1 h2.1, zero_mul]
    · rfl
  rw [if_pos hc]
  obtain ⟨hl, hz, hr⟩ := hc
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q.Fits i a.right.1
  swap
  · rw [dif_neg hq, if_neg fun h => hq (fits_of_oneInput h.1.1),
      Finset.sum_eq_zero fun b _ => if_neg fun h => hq (fitsWindow_windowAt.1 h.2.1.2.1.1),
      Finset.sum_eq_zero fun b _ => if_neg fun h => hq (fits_of_oneInput h.2.1.2.1)]
    simp
  rw [dif_pos hq]
  have hP : Possible m X.upper.1 (stateAt X a.right hq).upper.1 a.weight :=
    hl ▸ possible_weight a
  have hP' : Possible m (stateAt X a.right hq).upper.1 Y.upper.1 c.weight :=
    hr ▸ (show Possible m a.right.1 c.right.1 c.weight from hz ▸ possible_weight c)
  rw [posOp_single, if_pos (show _ ∧ a.right = (stateAt X a.right hq).upper from ⟨hl, rfl⟩),
    posOp_single, if_pos (show c.left = (stateAt X a.right hq).upper ∧ _ from ⟨hz, hr⟩)]
  have hsub : ∀ b, a.gens.erase (side i b) ⊆ S ∩ Finset.Icc 1 m := fun b =>
    (Finset.erase_subset _ _).trans a.gens_subset
  have hsub' : ∀ b, c.gens.erase (side i b) ⊆ S ∩ Finset.Icc 1 m := fun b =>
    (Finset.erase_subset _ _).trans c.gens_subset
  rw [oneTerms, oneTerms, add_mul, mul_add, mul_add, add_assoc (G := SliceAlgebra m k _)]
  refine (congr_arg₂ (· + ·) ?_ ((add_comm _ _).trans (congr_arg₂ (· + ·) ?_ ?_))).trans
    (add_assoc _ _ _).symm
  · refine (ite_termOut_mul (HasOne.outOK hP) (HasOne.outOK hP') a.gens_subset
      c.gens_subset).trans ?_
    exact ite_congr (propext ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩)
      (fun _ => rfl) fun _ => rfl
  · rw [← mul_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_add, Finset.mul_sum, Finset.sum_eq_zero fun b' _ => ?_, add_zero]
    · refine (ite_termOut_mul (fun h => HasRemoving.outOK hP h.2) (HasOne.outOK hP') (hsub b)
        c.gens_subset).trans ?_
      refine ite_congr (propext ⟨fun h => ⟨h.1.1, ⟨h.1.2.1, h.1.2.2, h.2.1⟩, h.2.2⟩,
        fun h => ⟨⟨h.1, h.2.1.1, h.2.1.2.1⟩, h.2.1.2.2, h.2.2⟩⟩) (fun _ => ?_) fun _ => rfl
      congr 1
      funext t
      simp only [SlicePure.raise]
      omega
    · split_ifs with h h'
      · exfalso
        have h1 := h.2.2
        rw [h'.2.1] at h1
        cases b <;> exact h1.2
      all_goals simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine (ite_termOut_mul (HasOne.outOK hP) (fun h => HasRemoving.outOK hP' h.2) a.gens_subset
      (hsub' b)).trans ?_
    refine ite_congr (propext ⟨fun h => ⟨h.2.1.1, ⟨h.2.1.2.1, h.1, h.2.1.2.2⟩, h.2.2⟩,
      fun h => ⟨h.2.1.2.1, ⟨h.1, h.2.1.1, h.2.1.2.2⟩, h.2.2⟩⟩) (fun _ => ?_) fun _ => rfl
    congr 1
    funext t
    simp only [SlicePure.raise]
    omega

/-- A rule with two inputs ends away from south. -/
theorem ne_south_of_twoInput {X Y : Corner} {x z y : Window} {p q r s : ℤ}
    (h : TwoInput X Y x z y p q r s) : Y ≠ .south := by
  rintro rfl
  obtain ⟨-, -, h | h | h | h⟩ := h
  · exact h
  all_goals exact h.1

/-- The composite of no input and two inputs. -/
theorem sum_nil_pair (X Y : CrossingState m k i) (a c : PureElement m k S) :
    ∑ Z : CrossingState m k i, posOp S X [] Z * posOp S Z [a, c] Y =
      if a.left = X.upper ∧ c.left = a.right ∧ c.right = Y.upper then
        if (NoInput X.corner ∧ TwoInput .south Y.corner (windowAt i X.upper.1)
            (windowAt i a.right.1) (windowAt i Y.upper.1) (a.weight i) (a.weight (i + 1))
            (c.weight i) (c.weight (i + 1))) ∧ Disjoint a.gens c.gens then
          termOut S i X Y (fun t => a.weight t + c.weight t) (a.gens ∪ c.gens) else 0
      else 0 := by
  by_cases hn : NoInput X.corner
  swap
  · rw [Finset.sum_eq_zero fun Z _ => by rw [posOp_nil, if_neg fun h => hn h.1, zero_mul]]
    simp [hn]
  have hS : Corner.Fits i X.upper.1 .south := by
    have := X.2.2
    rcases hn with h | h <;>
    · rw [show X.1.1 = _ from h] at this
      exact this.1
  refine (Finset.sum_eq_single (stateAt X X.upper hS) (fun Z _ hne => ?_) fun h =>
    absurd (Finset.mem_univ _) h).trans ?_
  · rw [posOp_nil, if_neg fun h => hne (Subtype.ext (Prod.ext h.2.1 h.2.2.symm)), zero_mul]
  rw [posOp_nil, posOp_pair, if_pos ⟨hn, rfl, rfl⟩]
  by_cases hc : a.left = X.upper ∧ c.left = a.right ∧ c.right = Y.upper
  swap
  · rw [if_neg hc, if_neg (show ¬ (a.left = (stateAt X X.upper hS).upper ∧ _) from hc), mul_zero]
  rw [if_pos hc, if_pos (show a.left = (stateAt X X.upper hS).upper ∧ _ from hc), twoTerms]
  obtain ⟨hl, hz, hr⟩ := hc
  have hP : Possible m (stateAt X X.upper hS).upper.1 a.right.1 a.weight := hl ▸ possible_weight a
  have hP' : Possible m a.right.1 Y.upper.1 c.weight := hz ▸ hr ▸ possible_weight c
  have h0 : OutOK X (stateAt X X.upper hS) fun _ => 0 := outOK_noInput hn rfl rfl
  split_ifs with h h' h'
  · rw [termOut_mul h0 (outOK_twoInput hP hP' h.1) (Finset.empty_subset _)
      (Finset.union_subset a.gens_subset c.gens_subset), if_pos (Finset.disjoint_empty_left _)]
    simp
  · exact absurd ⟨⟨hn, h.1⟩, h.2⟩ h'
  · exact absurd ⟨h'.1.2, h'.2⟩ h
  · exact mul_zero _

/-- The composite of two inputs and no input. -/
theorem sum_pair_nil (X Y : CrossingState m k i) (a c : PureElement m k S) :
    ∑ Z : CrossingState m k i, posOp S X [a, c] Z * posOp S Z [] Y =
      if a.left = X.upper ∧ c.left = a.right ∧ c.right = Y.upper then
        ∑ q : Corner, if (NoInput q ∧ Y.corner = .south ∧ TwoInput X.corner q
            (windowAt i X.upper.1) (windowAt i a.right.1) (windowAt i Y.upper.1) (a.weight i)
            (a.weight (i + 1)) (c.weight i) (c.weight (i + 1))) ∧ Disjoint a.gens c.gens then
          termOut S i X Y (fun t => a.weight t + c.weight t) (a.gens ∪ c.gens) else 0
      else 0 := by
  refine (sum_upper X Y.upper (fun Z => posOp S X [a, c] Z * posOp S Z [] Y)
    fun Z hZ => ?_).trans ?_
  · rw [posOp_nil, if_neg fun h => hZ h.2.2, mul_zero]
  by_cases hc : a.left = X.upper ∧ c.left = a.right ∧ c.right = Y.upper
  swap
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs with h
    · rw [posOp_pair, if_neg (show ¬ (_ ∧ _ ∧ c.right = (stateAt X Y.upper h).upper) from hc),
        zero_mul]
    · rfl
  rw [if_pos hc]
  obtain ⟨hl, hz, hr⟩ := hc
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs with hq h h
  · rw [posOp_pair, if_pos (show _ ∧ _ ∧ c.right = (stateAt X Y.upper hq).upper from ⟨hl, hz, hr⟩),
      posOp_nil, if_pos ⟨h.1.1, h.1.2.1, rfl⟩, twoTerms, if_pos ⟨h.1.2.2, h.2⟩,
      termOut_mul (outOK_twoInput (hl ▸ possible_weight a)
        (show Possible m a.right.1 (stateAt X Y.upper hq).upper.1 c.weight from
          hz ▸ (show Possible m c.left.1 Y.upper.1 c.weight from hr ▸ possible_weight c)) h.1.2.2)
        (outOK_noInput h.1.1 h.1.2.1 rfl) (Finset.union_subset a.gens_subset c.gens_subset)
        (Finset.empty_subset _), if_pos (Finset.disjoint_empty_right _)]
    simp
  · rw [posOp_pair, if_pos (show _ ∧ _ ∧ c.right = (stateAt X Y.upper hq).upper from ⟨hl, hz, hr⟩),
      posOp_nil, twoTerms]
    split_ifs with h1 h2
    · exact absurd ⟨⟨h2.1, h2.2.1, h1.1⟩, h1.2⟩ h
    all_goals simp
  · exact absurd (fitsWindow_windowAt.1 h.1.2.2.2.1) hq
  · rfl

/-- The composite of one input and two inputs. -/
theorem sum_single_pair (X Y : CrossingState m k i) (a b c : PureElement m k S) :
    ∑ Z : CrossingState m k i, posOp S X [a] Z * posOp S Z [b, c] Y =
      if a.left = X.upper ∧ b.left = a.right ∧ c.left = b.right ∧ c.right = Y.upper then
        if (OneInput X.corner .south (windowAt i X.upper.1) (windowAt i a.right.1)
              (a.weight i) (a.weight (i + 1)) ∧
            TwoInput .south Y.corner (windowAt i a.right.1) (windowAt i b.right.1)
              (windowAt i Y.upper.1) (b.weight i) (b.weight (i + 1)) (c.weight i)
              (c.weight (i + 1))) ∧
            Disjoint b.gens c.gens ∧ Disjoint a.gens (b.gens ∪ c.gens) then
          termOut S i X Y (fun t => a.weight t + b.weight t + c.weight t)
            (a.gens ∪ b.gens ∪ c.gens) else 0
      else 0 := by
  refine (sum_upper X a.right (fun Z => posOp S X [a] Z * posOp S Z [b, c] Y)
    fun Z hZ => ?_).trans ?_
  · rw [posOp_single, if_neg fun h => hZ h.2.symm, zero_mul]
  refine (Finset.sum_eq_single Corner.south (fun q _ hne => ?_) fun h =>
    absurd (Finset.mem_univ _) h).trans ?_
  · split_ifs with h
    · rw [posOp_pair, twoTerms]
      split_ifs with h1 h2
      · exact absurd h2.1.1 hne
      all_goals exact mul_zero _
    · rfl
  by_cases hq : Corner.south.Fits i a.right.1
  swap
  · rw [dif_neg hq]
    split_ifs with hc h
    · exact absurd (fits_of_oneInput h.1.1) hq
    all_goals rfl
  rw [dif_pos hq, posOp_single, posOp_pair]
  by_cases hc : a.left = X.upper ∧ b.left = a.right ∧ c.left = b.right ∧ c.right = Y.upper
  swap
  · rw [if_neg hc]
    by_cases h1 : a.left = X.upper
    · rw [if_neg (c := b.left = (stateAt X a.right hq).upper ∧ _) fun h2 => hc ⟨h1, h2⟩, mul_zero]
    · rw [if_neg (c := a.left = X.upper ∧ _) fun h2 => h1 h2.1, zero_mul]
  rw [if_pos hc]
  obtain ⟨hl, hz, hz', hr⟩ := hc
  rw [if_pos (show _ ∧ a.right = (stateAt X a.right hq).upper from ⟨hl, rfl⟩),
    if_pos (show b.left = (stateAt X a.right hq).upper ∧ _ from ⟨hz, hz', hr⟩), twoTerms,
    oneTerms, Finset.sum_eq_zero fun v _ => if_neg ?_, add_zero]
  swap
  · rintro ⟨-, -, -, h'⟩
    cases v <;> exact h'
  have hP : Possible m X.upper.1 (stateAt X a.right hq).upper.1 a.weight :=
    hl ▸ possible_weight a
  have hP1 : Possible m (stateAt X a.right hq).upper.1 b.right.1 b.weight :=
    show Possible m a.right.1 b.right.1 b.weight from hz ▸ possible_weight b
  have hP2 : Possible m b.right.1 Y.upper.1 c.weight := hz' ▸ hr ▸ possible_weight c
  by_cases h1 : HasOne X (stateAt X a.right hq) a.weight
  swap
  · rw [if_neg h1, zero_mul, if_neg fun h => h1 h.1.1]
  by_cases h2 : HasTwo (stateAt X a.right hq) b.right Y b.weight c.weight ∧
      Disjoint b.gens c.gens
  swap
  · rw [if_neg h2, mul_zero, if_neg fun h => h2 ⟨h.1.2, h.2.1⟩]
  rw [if_pos h1, if_pos h2, termOut_mul (HasOne.outOK hP h1) (HasTwo.outOK hP1 hP2 h2.1)
    a.gens_subset (Finset.union_subset b.gens_subset c.gens_subset)]
  refine ite_congr (propext ⟨fun h => ⟨⟨h1, h2.1⟩, h2.2, h⟩, fun h => h.2.2⟩) (fun _ => ?_)
    fun _ => rfl
  rw [Finset.union_assoc]
  simp only [add_assoc]

/-- The composite of two inputs and one input. -/
theorem sum_pair_single (X Y : CrossingState m k i) (a b c : PureElement m k S) :
    ∑ Z : CrossingState m k i, posOp S X [a, b] Z * posOp S Z [c] Y =
      if a.left = X.upper ∧ b.left = a.right ∧ c.left = b.right ∧ c.right = Y.upper then
        ∑ q : Corner, if (TwoInput X.corner q (windowAt i X.upper.1) (windowAt i a.right.1)
              (windowAt i b.right.1) (a.weight i) (a.weight (i + 1)) (b.weight i)
              (b.weight (i + 1)) ∧
            OneInput q Y.corner (windowAt i b.right.1) (windowAt i Y.upper.1)
              (c.weight i) (c.weight (i + 1))) ∧
            Disjoint a.gens b.gens ∧ Disjoint (a.gens ∪ b.gens) c.gens then
          termOut S i X Y (fun t => a.weight t + b.weight t + c.weight t)
            (a.gens ∪ b.gens ∪ c.gens) else 0
      else 0 := by
  refine (sum_upper X b.right (fun Z => posOp S X [a, b] Z * posOp S Z [c] Y)
    fun Z hZ => ?_).trans ?_
  · rw [posOp_pair, if_neg fun h => hZ h.2.2.symm, zero_mul]
  by_cases hc : a.left = X.upper ∧ b.left = a.right ∧ c.left = b.right ∧ c.right = Y.upper
  swap
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs with h
    · rw [posOp_pair, posOp_single]
      by_cases h1 : a.left = X.upper ∧ b.left = a.right
      · rw [if_neg (c := c.left = (stateAt X b.right h).upper ∧ _)
          fun h2 => hc ⟨h1.1, h1.2, h2⟩, mul_zero]
      · rw [if_neg (c := a.left = X.upper ∧ _) fun h2 => h1 ⟨h2.1, h2.2.1⟩, zero_mul]
    · rfl
  rw [if_pos hc]
  obtain ⟨hl, hz, hz', hr⟩ := hc
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q.Fits i b.right.1
  swap
  · rw [dif_neg hq, if_neg fun h => hq (fitsWindow_windowAt.1 h.1.1.2.1)]
  rw [dif_pos hq, posOp_pair, posOp_single,
    if_pos (show _ ∧ _ ∧ b.right = (stateAt X b.right hq).upper from ⟨hl, hz, rfl⟩),
    if_pos (show c.left = (stateAt X b.right hq).upper ∧ _ from ⟨hz', hr⟩), twoTerms]
  have hP : Possible m X.upper.1 a.right.1 a.weight := hl ▸ possible_weight a
  have hP1 : Possible m a.right.1 (stateAt X b.right hq).upper.1 b.weight :=
    show Possible m a.right.1 b.right.1 b.weight from hz ▸ possible_weight b
  have hP2 : Possible m (stateAt X b.right hq).upper.1 Y.upper.1 c.weight :=
    show Possible m b.right.1 Y.upper.1 c.weight from hz' ▸ hr ▸ possible_weight c
  by_cases h1 : HasTwo X a.right (stateAt X b.right hq) a.weight b.weight ∧
      Disjoint a.gens b.gens
  swap
  · rw [if_neg h1, zero_mul, if_neg fun h => h1 ⟨h.1.1, h.2.1⟩]
  rw [if_pos h1, oneTerms, Finset.sum_eq_zero fun v _ => if_neg fun h =>
    ne_south_of_twoInput h1.1 h.2.1, add_zero]
  by_cases h2 : HasOne (stateAt X b.right hq) Y c.weight
  swap
  · rw [if_neg h2, mul_zero, if_neg fun h => h2 h.1.2]
  rw [if_pos h2, termOut_mul (outOK_twoInput hP hP1 h1.1) (outOK_oneInput hP2 h2)
    (Finset.union_subset a.gens_subset b.gens_subset) c.gens_subset]
  exact ite_congr (propext ⟨fun h => ⟨⟨h1.1, h2⟩, h1.2, h⟩, fun h => h.2.2⟩) (fun _ => rfl)
    fun _ => rfl

end BorderedKnot.CrossingLocal
