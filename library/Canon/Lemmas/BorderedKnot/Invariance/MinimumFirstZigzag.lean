/-
The product of a leftmost minimum and a maximum to its right.
-/
import Canon.Lemmas.BorderedKnot.Invariance.Equivalence
import Canon.Lemmas.BorderedKnot.RowProduct

/-!
# The zigzag of a leftmost minimum and a maximum to its right

The maximum at `2` joins the new points `2` and `3`, and the minimum at `1` then joins `1` and `2`.
The product has one generator for each state of the line, and its operations keep the weight at
every point.  So it is a type DA bimodule, an operation with one input returns it or zero, and
there are no operations with more than two inputs.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.zigzagFirst`: the product.

## Main results

* `BorderedKnot.zigzagFirst_isDABimodule`: the laws.
* `BorderedKnot.zigzagFirst_single_eq`: the operations with one input.
-/

namespace BorderedKnot

open SliceState SliceAlgebra MinimumQuotient DAOperations

attribute [local instance] Classical.propDecidable

variable {m k : ℕ} {S : Finset ℕ} {u : Bool}

/-- A maximum at `2` with a minimum at `1` below it. -/
noncomputable abbrev zigzagFirst (m k : ℕ) (S : Finset ℕ) (u : Bool) :
    DAOperations m k S m k S :=
  (firstMinimum (m + 2) (k + 1) S (maximumPoints 2 u S)).box (maximum m k S 2 u)

/-- The points below the zigzag are those above it. -/
theorem minimumPoints_maximumPoints_two (hS : S ⊆ Finset.Icc 1 m) (hu : u = true ↔ 1 ∉ S) :
    minimumPoints 1 (maximumPoints 2 u S) = S := by
  ext t
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · refine iff_of_false (fun h => ?_) fun h => by simpa using hS h
    simp only [minimumPoints_eq_image, Finset.mem_image, Finset.mem_erase] at h
    obtain ⟨s, ⟨h2, h1, hs⟩, e⟩ := h
    simp only [maximumPoints, Finset.mem_insert, Finset.mem_image] at hs
    rcases hs with rfl | ⟨a, ha, rfl⟩
    · cases u <;> simp at h2 e
    · have := Finset.mem_Icc.1 (hS ha)
      unfold shiftUp at h1 h2 e
      split_ifs at h1 h2 e <;> omega
  rw [mem_minimumPoints_one ht]
  simp only [maximumPoints, Finset.mem_insert, Finset.mem_image, shiftUp]
  rcases Nat.eq_or_lt_of_le ht with rfl | ht2
  · cases u <;> simp_all
    intros
    split_ifs <;> omega
  · constructor
    · rintro (h | ⟨a, ha, e⟩)
      · cases u <;> simp at h <;> omega
      · split_ifs at e
        · omega
        · obtain rfl : a = t := by omega
          exact ha
    · exact fun h => Or.inr ⟨t, h, by simp; omega⟩

/-- Exactly one of the two ends of the minimum is upward. -/
theorem maximumPoints_two_legs (hu : u = true ↔ 1 ∉ S) :
    1 ∈ maximumPoints 2 u S ↔ 1 + 1 ∉ maximumPoints 2 u S := by
  have h : ∀ a, shiftUp 2 a ≠ 2 := fun a => by unfold shiftUp; split_ifs <;> omega
  have h1 : ∀ a, shiftUp 2 a = 1 ↔ a = 1 := fun a => by unfold shiftUp; split_ifs <;> omega
  simp only [maximumPoints, Finset.mem_insert, Finset.mem_image, h1, h, exists_eq_right]
  cases u <;> simp_all

/-- The points on the line in the middle lie on it. -/
theorem maximumPoints_two_subset (hS : S ⊆ Finset.Icc 1 m) (hm : 1 ≤ m) :
    maximumPoints 2 u S ⊆ Finset.Icc 1 (m + 2) := by
  intro t ht
  simp only [maximumPoints, Finset.mem_insert, Finset.mem_image] at ht
  rcases ht with rfl | ⟨a, ha, rfl⟩
  · cases u <;> simp; omega
  · have := Finset.mem_Icc.1 (hS ha)
    unfold shiftUp
    split_ifs <;> simp <;> omega

/-- A term of an operation of a leftmost minimum: its ends, its weights, equal weights at the two
legs, and its exterior generators. -/
theorem firstMinimum_term {n l : ℕ} {T S₂ : Finset ℕ} (hS₂ : S₂ = minimumPoints 1 T)
    (h12 : 1 ∈ T ↔ 1 + 1 ∉ T) {x y : MinGen n l} {as : List (PureElement n l T)}
    {c : PureElement (n - 2) (l - 1) S₂}
    (hc : coeff ((firstMinimum n l S₂ T).op x as y) c ≠ 0) :
    c.left = belowMinimum x.1 x.2 ∧ c.right = belowMinimum y.1 y.2 ∧
      (∀ t, 1 ≤ t → c.totalWeight t = inputWeight as (t + 2)) ∧
      inputWeight as 1 = inputWeight as 2 ∧
      ∀ t, 1 ≤ t → (t ∈ c.gens ↔ ∃ a ∈ as, t + 2 ∈ a.gens) := by
  subst hS₂
  obtain ⟨a, r, rfl, hf, -, hs, e1, e2, hw, hg⟩ := firstMinimum_coeff hc
  refine ⟨e1, e2, fun t ht => totalWeight_out hf hw hg ht, ?_, fun t ht => ?_⟩
  · obtain ⟨hb, -⟩ := spells_balance (dn_notMem h12) (values_ofState _ x.1.1).2 hs
    rcases legs (decide (2 ∈ T)) with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e'] at hb
    exacts [hb, hb.symm]
  · rw [hg, mem_outGens]
    exact and_iff_right ht

/-- The generators: the state in the middle has the interval `2` and not `1`. -/
theorem zigzagFirst_gen_mem (p : (zigzagFirst m k S u).Gen) :
    p.1.2.1.1 = p.1.1.1.1 ∧ 2 ∈ p.1.2.1.1 ∧ 1 ∉ p.1.2.1.1 :=
  ⟨congrArg Subtype.val p.2.symm, p.1.2.2.2.1, fun h =>
    p.1.1.2.2.1 (congrArg Subtype.val p.2 ▸ h)⟩

/-- The two states of a generator agree. -/
theorem zigzagFirst_left_eq_right (p : (zigzagFirst m k S u).Gen) :
    (zigzagFirst m k S u).left p = (zigzagFirst m k S u).right p := by
  obtain ⟨he, h2, h1⟩ := zigzagFirst_gen_mem p
  refine Subtype.ext ?_
  show (p.1.1.1.1.erase (if 1 + 1 ∈ p.1.1.1.1 then 1 + 1 else 1 - 1)).image (mergeInterval 1) =
    (p.1.2.1.1.erase 2).image (mergeInterval 2)
  rw [← he, if_pos h2]
  refine Finset.image_congr fun a ha => ?_
  have ha2 := Finset.mem_erase.1 ha
  have : a ≠ 1 := fun e => h1 (e ▸ ha2.2)
  unfold mergeInterval
  split_ifs <;> omega

/-- The count at `2` of the state in the middle. -/
theorem zigzagFirst_count (p : (zigzagFirst m k S u).Gen) :
    countFrom p.1.2.1.1 2 = countFrom ((zigzagFirst m k S u).right p).1 1 + 1 := by
  obtain ⟨-, -, h1⟩ := zigzagFirst_gen_mem p
  have h := (maxPair_aboveMaximum p.1.2.1 p.1.2.2).countFrom_low (show 1 < 2 by omega)
  rw [countFrom_eq_succ_add_ind _ 1, show ind p.1.2.1.1 1 = 0 from if_neg h1, add_zero] at h
  exact h

/-- A generator is fixed by its state. -/
theorem zigzagFirst_gen_ext {p q : (zigzagFirst m k S u).Gen}
    (h : (zigzagFirst m k S u).right p = (zigzagFirst m k S u).right q) : p = q := by
  have e : p.1.2 = q.1.2 := maxGen_ext h (by rw [zigzagFirst_count, zigzagFirst_count, h])
  refine Subtype.ext (Prod.ext (Subtype.ext ?_) e)
  exact p.2.trans ((congrArg (fun y : MaxGen m k 2 => y.1) e).trans q.2.symm)

/-- Every state of the line is that of a generator. -/
theorem zigzagFirst_exists_gen (hm : 1 ≤ m) (x : IdemState m k) :
    ∃ p : (zigzagFirst m k S u).Gen, (zigzagFirst m k S u).right p = x := by
  have hcount : countFrom x.1 1 = countFrom x.1 2 + ind x.1 1 := countFrom_eq_succ_add_ind x.1 1
  have hind : 0 ≤ ind x.1 1 := by unfold ind; split <;> norm_num
  obtain ⟨y, hy, hn⟩ := exists_maxGen x (c := 2) (by omega) (by omega)
    (n := countFrom x.1 1 + 1) (by omega) le_rfl
  have h1 : 1 ∉ y.1.1 := fun h => by
    have h := (maxPair_aboveMaximum y.1 y.2).countFrom_low (show 1 < 2 by omega)
    rw [hy, countFrom_eq_succ_add_ind _ 1, hn, show ind y.1.1 1 = 1 from if_pos ‹1 ∈ y.1.1›] at h
    omega
  exact ⟨⟨(⟨y.1, ⟨le_rfl, by omega⟩, h1, Or.inr y.2.2.1⟩, y), rfl⟩, hy⟩

/-- What the steps of the maximum keep: the weights at the points from above and their exterior
generators, and equal weights at the two new points. -/
theorem maximum_two_path (steps : List (maximum m k S 2 u).Step) (y z : MaxGen m k 2)
    (h : (maximum m k S 2 u).pathCoeff y steps z ≠ 0) :
    (∀ t, inputWeight ((maximum m k S 2 u).outputsOf steps) (shiftUp 2 t) =
        inputWeight (steps.map fun s => s.1).flatten t) ∧
      inputWeight ((maximum m k S 2 u).outputsOf steps) 2 =
        inputWeight ((maximum m k S 2 u).outputsOf steps) 3 ∧
      ∀ t, (∃ b ∈ (maximum m k S 2 u).outputsOf steps, shiftUp 2 t ∈ b.gens) ↔
        ∃ a ∈ (steps.map fun s => s.1).flatten, t ∈ a.gens := by
  refine path_induction (fun _ as l _ => (∀ t, inputWeight l (shiftUp 2 t) = inputWeight as t) ∧
    inputWeight l 2 = inputWeight l 3 ∧
      ∀ t, (∃ b ∈ l, shiftUp 2 t ∈ b.gens) ↔ ∃ a ∈ as, t ∈ a.gens)
    (fun _ => ⟨fun t => rfl, rfl, by simp⟩) (fun w as b w' v l w'' hb hv => ?_) steps y z h
  obtain ⟨v1, v2, v3⟩ := hv
  obtain ⟨-, -, ⟨rfl, -, hd⟩ | ⟨a, rfl, hw, hg⟩⟩ := maximum_coeff_cases hb
  · obtain ⟨h1, h2, -⟩ := totalWeight_turned (b := b) (hd.imp_left (·.2))
    have hno : ∀ t, shiftUp 2 t ∉ b.gens := fun t ht => by
      have h2' : shiftUp 2 t ≠ 2 ∧ shiftUp 2 t ≠ 3 := by unfold shiftUp; split_ifs <;> omega
      rcases hd with ⟨-, -, hg⟩ | ⟨-, hg⟩ <;> rw [hg] at ht
      · cases u <;> simp [maxEnds, h2'.1, h2'.2] at ht
      · simp at ht
    simp only [inputWeight, List.map_cons, List.sum_cons, List.nil_append] at v1 v2 ⊢
    refine ⟨fun t => by rw [h1, zero_add, v1], by rw [v2, h2], fun t => ?_⟩
    simp [hno, ← v3]
  · obtain ⟨h1, h2, h3⟩ := totalWeight_pushed hw hg
    simp only [inputWeight, List.map_cons, List.sum_cons, List.cons_append, List.nil_append]
      at v1 v2 ⊢
    refine ⟨fun t => by rw [h1, v1], by rw [h2, h3, v2], fun t => ?_⟩
    simp only [List.mem_cons, exists_eq_or_imp, ← v3, hg, (shiftUp_injective 2).mem_finset_image]

/-- A term of an operation of the zigzag. -/
theorem zigzagFirst_coeff (hS : S ⊆ Finset.Icc 1 m) (hu : u = true ↔ 1 ∉ S)
    {p q : (zigzagFirst m k S u).Gen} {as : List (PureElement m k S)} {b : PureElement m k S}
    (h : coeff ((zigzagFirst m k S u).op p as q) b ≠ 0) :
    b.left = (zigzagFirst m k S u).left p ∧ b.right = (zigzagFirst m k S u).left q ∧
      (∀ t, 1 ≤ t → b.totalWeight t = inputWeight as t) ∧
      ∀ t, 2 ≤ t → (t ∈ b.gens ↔ ∃ a ∈ as, t ∈ a.gens) := by
  obtain ⟨steps, hfl, hp, hx⟩ := exists_steps_of_box h
  obtain ⟨e1, e2, hT, h12, hG⟩ := firstMinimum_term (minimumPoints_maximumPoints_two hS hu).symm
    (maximumPoints_two_legs hu) hx
  obtain ⟨v1, v2, v3⟩ := maximum_two_path steps p.1.2 q.1.2 hp
  rw [hfl] at v1 v3
  refine ⟨e1, e2, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hT t ht, ← v1 t]
    rcases Nat.eq_or_lt_of_le ht with rfl | ht2
    · exact v2.symm.trans h12.symm
    · rw [show shiftUp 2 t = t + 2 by simp [shiftUp]; omega]
  · rw [hG t (by omega), ← v3 t, show shiftUp 2 t = t + 2 by simp [shiftUp]; omega]

/-- The minimum settles the maximum. -/
theorem settled_zigzagFirst (hS : S ⊆ Finset.Icc 1 m) (hm : 1 ≤ m) (hu : u = true ↔ 1 ∉ S) :
    Settled (firstMinimum (m + 2) (k + 1) S (maximumPoints 2 u S)) (maximum m k S 2 u) := by
  refine settled_of_bound (maximum_isDABimodule hS (by omega) (by omega)) fun x y as => ?_
  refine ⟨∑ t ∈ maximumPoints 2 u S ∩ Finset.Icc 1 (m + 2),
    (if t = 2 ∨ t = 3 then inputWeight as 1 else if t = 1 then inputWeight as 1
      else inputWeight as (t - 2)), fun x' y' steps hfl hp l hw _ _ hne => ?_⟩
  refine le_of_eq (Finset.sum_congr rfl fun t ht => ?_)
  obtain ⟨v1, v2, -⟩ := maximum_two_path steps y y' hp
  rw [hfl] at v1
  obtain ⟨c, hc⟩ := exists_coeff_ne_zero hne
  obtain ⟨-, -, -, h12, -⟩ := firstMinimum_term (minimumPoints_maximumPoints_two hS hu).symm
    (maximumPoints_two_legs hu) hc
  have ht1 := (Finset.mem_Icc.1 (Finset.mem_inter.1 ht).2).1
  split_ifs with e e'
  · rcases e with rfl | rfl
    · rw [← hw, ← h12, hw, ← v1 1]; rfl
    · rw [← v2, ← hw, ← h12, hw, ← v1 1]; rfl
  · subst e'; rw [← v1 1]; rfl
  · rw [← v1 (t - 2), show shiftUp 2 (t - 2) = t by unfold shiftUp; split_ifs <;> omega]

/-- The straight arcs of a line form an oriented matching. -/
theorem isOrientedMatching_swap (m : ℕ) (S : Finset ℕ) :
    IsOrientedMatching m S m S Sum.swap := by
  rintro (t | t) hp <;>
    simp only [boundaryPoints, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum] at hp <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [boundaryPoints, IsUpward, hp]

/-- Equal weights at every point balance the straight arcs. -/
theorem swap_balance {as : List (PureElement m k S)} {b : PureElement m k S}
    (h : ∀ t, 1 ≤ t → b.totalWeight t = inputWeight as t) :
    ∀ p ∈ boundaryPoints m m,
      let σ : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => if t ∈ S then -1 else 1)
        (fun t => if t ∈ S then -1 else 1)
      let out : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => (b.totalWeight t : ℚ) / 2) (fun _ => 0)
      let inp : ℕ ⊕ ℕ → ℚ := Sum.elim (fun _ => 0) (fun t => (inputWeight as t : ℚ) / 2)
      0 + (σ p * inp p + σ (Sum.swap p) * inp (Sum.swap p)) =
        0 + (σ p * out p + σ (Sum.swap p) * out (Sum.swap p)) := by
  rintro (t | t) hp <;>
    simp only [boundaryPoints, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
      Finset.mem_Icc] at hp <;>
    simp [h t hp.1]

/-- The zigzag is a type DA bimodule. -/
theorem zigzagFirst_isDABimodule (hS : S ⊆ Finset.Icc 1 m) (hm : 1 ≤ m)
    (hu : u = true ↔ 1 ∉ S) : (zigzagFirst m k S u).IsDABimodule := by
  have h : (reducedMinimumOver (m + 2) (k + 1) S 1 (maximumPoints 2 u S)).IsDABimodule := by
    have := minimum_one_isDABimodule (k := k + 1) (maximumPoints_two_subset (u := u) hS hm)
      (by omega) (maximumPoints_two_legs hu)
    rwa [minimumPoints_maximumPoints_two hS hu] at this
  exact (settled_zigzagFirst hS hm hu).isDABimodule_box h
    (maximum_isDABimodule hS (by omega) (by omega))

/-- The zigzag is graded by the straight arcs. -/
theorem zigzagFirst_isGradedBy (hS : S ⊆ Finset.Icc 1 m) (hm : 1 ≤ m)
    (hu : u = true ↔ 1 ∉ S) : (zigzagFirst m k S u).IsGradedBy Sum.swap :=
  ⟨isOrientedMatching_swap m S, (zigzagFirst_isDABimodule hS hm hu).maslov_op, fun _ _ => 0,
    fun _ _ _ => rfl, fun p => by
      show (0 : ℚ) + 0 = _
      simp,
    fun p _ q _ hb => swap_balance (zigzagFirst_coeff hS hu (p := p) (q := q) hb).2.2.1⟩

/-- The exterior generators of an output: one more than the inputs have for each input after the
first, and the same away from the first point. -/
theorem zigzagFirst_card (hS : S ⊆ Finset.Icc 1 m) (hm : 1 ≤ m) (hu : u = true ↔ 1 ∉ S)
    {p q : (zigzagFirst m k S u).Gen} {as : List (PureElement m k S)} {b : PureElement m k S}
    (h : coeff ((zigzagFirst m k S u).op p as q) b ≠ 0) :
    (b.gens.card : ℤ) + 1 = (as.map fun a => (a.gens.card : ℤ)).sum + as.length := by
  have hmas := (zigzagFirst_isDABimodule hS hm hu).maslov_op p as q b h
  rw [MinimumQuotient.sum_maslov_eq hS as, PureElement.maslov, Finset.inter_eq_left.2 hS] at hmas
  have hsum : (∑ t ∈ S, (b.totalWeight t : ℤ)) = ∑ t ∈ S, (inputWeight as t : ℤ) :=
    Finset.sum_congr rfl fun t ht => by
      rw [(zigzagFirst_coeff hS hu h).2.2.1 t (Finset.mem_Icc.1 (hS ht)).1]
  have hzero : ∀ r : (zigzagFirst m k S u).Gen, (zigzagFirst m k S u).maslov r = 0 :=
    fun r => add_zero 0
  rw [hzero, hzero, hsum] at hmas
  omega

/-- The exterior generators of an output lie among those of the inputs and the first point. -/
theorem zigzagFirst_gens_subset (hS : S ⊆ Finset.Icc 1 m) (hu : u = true ↔ 1 ∉ S)
    {p q : (zigzagFirst m k S u).Gen} {as : List (PureElement m k S)} {b : PureElement m k S}
    (h : coeff ((zigzagFirst m k S u).op p as q) b ≠ 0) :
    b.gens ⊆ insert 1 ((as.map fun a => a.gens).foldr (· ∪ ·) ∅) := fun t ht => by
  have ht1 := (Finset.mem_Icc.1 (Finset.mem_inter.1 (b.gens_subset ht)).2).1
  rcases Nat.eq_or_lt_of_le ht1 with e | e
  · exact Finset.mem_insert.2 (Or.inl e.symm)
  · exact Finset.mem_insert_of_mem
      (mem_foldr_gens.2 (((zigzagFirst_coeff hS hu h).2.2.2 t e).1 ht))

/-- The union of the exterior generators of some elements has at most as many as they have. -/
theorem card_foldr_gens_le (as : List (PureElement m k S)) :
    ((((as.map fun a : PureElement m k S => a.gens).foldr (· ∪ ·) ∅).card : ℕ) : ℤ) ≤
      (as.map fun a => (a.gens.card : ℤ)).sum := by
  induction as with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    have := Finset.card_union_le a.gens ((as.map fun a => a.gens).foldr (· ∪ ·) ∅)
    omega

/-- There is no operation without input. -/
theorem zigzagFirst_op_nil (hS : S ⊆ Finset.Icc 1 m) (hm : 1 ≤ m) (hu : u = true ↔ 1 ∉ S)
    (p q : (zigzagFirst m k S u).Gen) : (zigzagFirst m k S u).op p [] q = 0 := by
  by_contra hne
  obtain ⟨b, hb⟩ := exists_coeff_ne_zero hne
  have := zigzagFirst_card hS hm hu hb
  simp at this
  omega

/-- There is no operation with more than two inputs, and none with more than one when the first
point is downward. -/
theorem zigzagFirst_op_long (hS : S ⊆ Finset.Icc 1 m) (hm : 1 ≤ m) (hu : u = true ↔ 1 ∉ S)
    (p q : (zigzagFirst m k S u).Gen) (as : List (PureElement m k S))
    (hl : 3 ≤ as.length ∨ (u = true ∧ 2 ≤ as.length)) :
    (zigzagFirst m k S u).op p as q = 0 := by
  by_contra hne
  obtain ⟨b, hb⟩ := exists_coeff_ne_zero hne
  have h1 := zigzagFirst_card hS hm hu hb
  have h2 := card_foldr_gens_le as
  have h3 := zigzagFirst_gens_subset hS hu hb
  have h4 := Finset.card_le_card h3
  have h5 := Finset.card_insert_le 1 ((as.map fun a => a.gens).foldr (· ∪ ·) ∅)
  rcases hl with hl | ⟨hu', hl⟩
  · omega
  · have h6 : b.gens ⊆ (as.map fun a => a.gens).foldr (· ∪ ·) ∅ := fun t ht =>
      (Finset.mem_insert.1 (h3 ht)).resolve_left fun e =>
        hu.1 hu' (e ▸ (Finset.mem_inter.1 (b.gens_subset ht)).1)
    have := Finset.card_le_card h6
    omega

/-- An operation with one input returns it or zero. -/
theorem zigzagFirst_single_eq (hS : S ⊆ Finset.Icc 1 m) (hm : 1 ≤ m) (hu : u = true ↔ 1 ∉ S)
    {p q : (zigzagFirst m k S u).Gen} {a b : PureElement m k S}
    (h : coeff ((zigzagFirst m k S u).op p [a] q) b ≠ 0) : b = a := by
  obtain ⟨e1, e2, ht, hg⟩ := zigzagFirst_coeff hS hu h
  have hc := (zigzagFirst_isDABimodule hS hm hu).incoming p [a] q fun h0 => h (by rw [h0]; rfl)
  simp only [Composable, zigzagFirst_left_eq_right] at hc e1 e2
  have hcard := zigzagFirst_card hS hm hu h
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, List.mem_singleton, exists_eq_left] at hcard hg
  have hge : ∀ t, 1 ≤ t → t ≠ 1 → (t ∈ b.gens ↔ t ∈ a.gens) := fun t h1 h2 => hg t (by omega)
  have hpos : ∀ {c : PureElement m k S} {t : ℕ}, t ∈ c.gens → 1 ≤ t := fun {c t} h' =>
    (Finset.mem_Icc.1 (Finset.mem_inter.1 (c.gens_subset h')).2).1
  have herase : b.gens.erase 1 = a.gens.erase 1 := by
    ext t
    simp only [Finset.mem_erase]
    exact and_congr_right fun hne => ⟨fun h' => (hge t (hpos h') hne).1 h',
      fun h' => (hge t (hpos h') hne).2 h'⟩
  have hgens : b.gens = a.gens := by
    have h1 := congrArg Finset.card herase
    rw [Finset.card_erase_eq_ite, Finset.card_erase_eq_ite] at h1
    by_cases hb1 : 1 ∈ b.gens <;> by_cases ha1 : 1 ∈ a.gens <;> simp [hb1, ha1] at h1
    · rw [← Finset.insert_erase hb1, herase, Finset.insert_erase ha1]
    · have := Finset.card_pos.2 ⟨1, hb1⟩
      omega
    · have := Finset.card_pos.2 ⟨1, ha1⟩
      omega
    · rwa [Finset.erase_eq_of_notMem hb1, Finset.erase_eq_of_notMem ha1] at herase
  refine PureElement.ext (e1.trans hc.1.symm) (e2.trans hc.2.symm) (funext fun t => ?_) hgens
  rcases Nat.eq_zero_or_pos t with rfl | ht'
  · rw [b.support 0 (Or.inl rfl), a.support 0 (Or.inl rfl)]
  · have := ht t ht'
    simp only [inputWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      PureElement.totalWeight, hgens] at this
    omega

/-- An operation with two inputs puts out an exterior generator at the first point. -/
theorem zigzagFirst_pair_one_mem (hS : S ⊆ Finset.Icc 1 m) (hm : 1 ≤ m) (hu : u = true ↔ 1 ∉ S)
    {p q : (zigzagFirst m k S u).Gen} {a c b : PureElement m k S}
    (h : coeff ((zigzagFirst m k S u).op p [a, c] q) b ≠ 0) :
    1 ∈ b.gens ∧ 1 ∉ a.gens ∧ 1 ∉ c.gens := by
  have h1 := zigzagFirst_card hS hm hu h
  have h3 := zigzagFirst_gens_subset hS hu h
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Finset.union_empty,
    List.sum_cons, List.sum_nil, List.length_cons, List.length_nil] at h1 h3
  have hle := Finset.card_le_card h3
  have hu' := Finset.card_union_le a.gens c.gens
  refine ⟨by_contra fun hn => ?_, fun ha => ?_, fun hc => ?_⟩
  · have := Finset.card_le_card fun t ht => (Finset.mem_insert.1 (h3 ht)).resolve_left
      fun e => hn (e ▸ ht)
    omega
  · rw [Finset.insert_eq_of_mem (Finset.mem_union_left _ ha)] at hle
    omega
  · rw [Finset.insert_eq_of_mem (Finset.mem_union_right _ hc)] at hle
    omega

end BorderedKnot
