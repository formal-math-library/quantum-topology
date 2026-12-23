/-
The differential of the bimodule of a maximum.
-/
import Canon.Lemmas.BorderedKnot.MaximumStructure
import Canon.Lemmas.BorderedKnot.OppositeAlgebra

/-!
# The differential of a maximum

Ozsváth and Szabó give the differential of the bimodule of a maximum by the element
`R_{c+1} R_c + L_c L_{c+1}` plus `C_c U_{c+1}` or `U_c C_{c+1}` of the algebra below it.  The
operation without input of `BorderedKnot.maximum` is this element between the two generators.

## Main results

* `BorderedKnot.maximum_op_nil_eq`: the differential.
-/

namespace BorderedKnot

open SliceState SliceAlgebra

attribute [local instance] Classical.propDecidable

namespace SliceAlgebra

variable {m k : ℕ} {S : Finset ℕ}

/-- The pure element that moves one occupied interval a step to the right. -/
theorem isAllowed_shift {x w : IdemState m k} {i : ℕ} (hi : 1 ≤ i) (h1 : i - 1 ∈ x.1)
    (h2 : i ∉ x.1) (h3 : w.1 = insert i (x.1.erase (i - 1))) :
    PureElement.IsAllowed m S x.1 w.1 (fun t => if t = i then 1 else 0) ∅ := by
  have hw (u : ℕ) : countFrom w.1 u = countFrom x.1 u + if u = i then 1 else 0 := by
    rw [h3, countFrom_move h1 h2]
    split_ifs <;> omega
  refine ⟨fun t => ?_, fun t => ?_, fun t ht => if_neg ?_, Finset.empty_subset _, ?_⟩
  · by_cases h : t = i <;> simp [hw, h]
  · by_cases h : t = i <;> simp [hw, h]
  · rintro rfl
    have := w.le t (h3 ▸ Finset.mem_insert_self _ _)
    omega
  · rintro (h | ⟨a, b, hab, -, -, -, h⟩)
    · refine h fun a => ?_
      have e := countFrom_eq_succ_add_ind x.1 a
      have hn : 0 ≤ ind x.1 a := by unfold ind; split <;> norm_num
      have h4 : a + 1 = i → ind x.1 a = 1 := fun h => if_pos (by rwa [← h] at h1)
      rw [hw, hw]
      obtain h5 | h5 := eq_or_ne (a + 1) i
      · rw [if_pos h5, if_neg (by omega)]
        have := h4 h5
        omega
      · rw [if_neg h5]
        split_ifs <;> omega
    · have : 2 ≤ if b = i then 1 else 0 := (h b hab le_rfl).2
      split_ifs at this <;> omega

/-- The right shift between two states. -/
theorem idempotent_mul_rightShift_mul (x y : IdemState m k) (i : ℕ) :
    (idempotent x : SliceAlgebra m k S) * rightShift i * idempotent y =
      if 1 ≤ i ∧ i - 1 ∈ x.1 ∧ i ∉ x.1 ∧ y.1 = insert i (x.1.erase (i - 1)) then
        pureOf x y (Pi.single i 1) ∅ else 0 := by
  split_ifs with h
  · exact idempotent_rightShift_idempotent x y h.1 h.2.1 h.2.2.1 h.2.2.2
  · rw [rightShift, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with h'
    · rw [idempotent_mul_pureOf]
      split_ifs with hx
      · rw [pureOf_mul_idempotent, if_neg]
        rintro rfl
        exact h (hx ▸ h')
      · exact zero_mul _
    · rw [mul_zero, zero_mul]

/-- The product of two pure elements of weight one half. -/
theorem pureOf_single_mul_pureOf_single {x w z : IdemState m k} {i j : ℕ}
    (hu : PureElement.IsAllowed m S x.1 w.1 (fun t => if t = i then 1 else 0) ∅)
    (hv : PureElement.IsAllowed m S w.1 z.1 (fun t => if t = j then 1 else 0) ∅) :
    (pureOf x w (Pi.single i 1) ∅ : SliceAlgebra m k S) * pureOf w z (Pi.single j 1) ∅ =
      ofOption (PureElement.ofData x z
        (fun t => (if t = i then 1 else 0) + if t = j then 1 else 0) ∅) := by
  have h (x y : IdemState m k) (i : ℕ) : (pureOf x y (Pi.single i 1) ∅ : SliceAlgebra m k S) =
      ofOption (PureElement.ofData x y (fun t => if t = i then 1 else 0) ∅) :=
    pureOf_eq _ _ _ _ _ fun t => by by_cases ht : t = i <;> simp [ht]
  rw [h, h, ofOption_mul_ofOption, PureElement.ofData, PureElement.ofData, dif_pos hu, dif_pos hv,
    Option.bind_some, Option.bind_some, PureElement.mul, if_pos ⟨rfl, Finset.disjoint_empty_left _⟩]
  rfl

/-- Two right shifts move two neighbouring occupied intervals. -/
theorem idempotent_rightShifts_idempotent {c : ℕ} (hc : 1 ≤ c) {x z : IdemState m k}
    (hx : c ∈ x.1) :
    (idempotent x : SliceAlgebra m k S) * (rightShift (c + 1) * rightShift c) * idempotent z =
      if c - 1 ∈ x.1 ∧ c + 1 ∉ x.1 ∧ z.1 = insert (c + 1) (x.1.erase (c - 1)) then
        ofOption (PureElement.ofData x z (fun t => if t = c ∨ t = c + 1 then 1 else 0) ∅)
      else 0 := by
  have hid (w : IdemState m k) : (idempotent w : SliceAlgebra m k S) * idempotent w =
      idempotent w := by
    rw [idempotent, mul_def, mulHom_basisElem, idem_mul,
      if_pos (show w = (PureElement.idem w).left from rfl)]
    rfl
  have hsum : (idempotent x : SliceAlgebra m k S) * (rightShift (c + 1) * rightShift c) *
      idempotent z = ∑ w : IdemState m k, idempotent x * rightShift (c + 1) * idempotent w *
        (idempotent w * rightShift c * idempotent z) := by
    calc (idempotent x : SliceAlgebra m k S) * (rightShift (c + 1) * rightShift c) * idempotent z
        = idempotent x * rightShift (c + 1) * 1 * (rightShift c * idempotent z) := by
          simp only [mul_one, mul_assoc]
      _ = _ := by
          rw [one_def, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun w _ => ?_
          change _ * idempotent w * _ = _
          simp only [mul_assoc]
          rw [← mul_assoc (idempotent w) (idempotent w), hid]
  rw [hsum]
  simp only [idempotent_mul_rightShift_mul]
  by_cases h : c - 1 ∈ x.1 ∧ c + 1 ∉ x.1 ∧ z.1 = insert (c + 1) (x.1.erase (c - 1))
  · obtain ⟨h1, h2, h3⟩ := h
    have hcm : c + 1 ≤ m := z.le _ (h3 ▸ Finset.mem_insert_self _ _)
    have hw : insert (c + 1) (x.1.erase c) ∈ (Finset.range (m + 1)).powersetCard k := by
      refine Finset.mem_powersetCard.2 ⟨fun a ha => Finset.mem_range.2 ?_, ?_⟩
      · obtain rfl | ha := Finset.mem_insert.1 ha
        · omega
        · have := x.le a (Finset.mem_of_mem_erase ha)
          omega
      · rw [Finset.card_insert_of_notMem (by simp [h2]), Finset.card_erase_add_one hx, x.card]
    have hz : z.1 = insert c ((insert (c + 1) (x.1.erase c)).erase (c - 1)) := by
      rw [h3]
      ext a
      simp only [Finset.mem_insert, Finset.mem_erase]
      grind
    have c1 : 1 ≤ c + 1 ∧ c + 1 - 1 ∈ x.1 ∧ c + 1 ∉ x.1 ∧
        insert (c + 1) (x.1.erase c) = insert (c + 1) (x.1.erase (c + 1 - 1)) :=
      ⟨by omega, hx, h2, rfl⟩
    have c2 : 1 ≤ c ∧ c - 1 ∈ insert (c + 1) (x.1.erase c) ∧ c ∉ insert (c + 1) (x.1.erase c) ∧
        z.1 = insert c ((insert (c + 1) (x.1.erase c)).erase (c - 1)) :=
      ⟨hc, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨by omega, h1⟩), by simp, hz⟩
    rw [if_pos ⟨h1, h2, h3⟩, Finset.sum_eq_single ⟨_, hw⟩, if_pos c1, if_pos c2,
      pureOf_single_mul_pureOf_single (isAllowed_shift c1.1 c1.2.1 c1.2.2.1 c1.2.2.2)
        (isAllowed_shift c2.1 c2.2.1 c2.2.2.1 c2.2.2.2)]
    · congr 2
      funext t
      split_ifs <;> omega
    · intro w _ hne
      rw [if_neg fun h => hne (Subtype.ext h.2.2.2), zero_mul]
    · simp
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun w _ => ?_
    by_cases h1 : 1 ≤ c + 1 ∧ c + 1 - 1 ∈ x.1 ∧ c + 1 ∉ x.1 ∧
        w.1 = insert (c + 1) (x.1.erase (c + 1 - 1))
    · rw [if_neg (c := 1 ≤ c ∧ _), mul_zero]
      rintro ⟨-, h2, h3, h4⟩
      rw [h1.2.2.2, Nat.add_sub_cancel] at h2 h4
      refine h ⟨?_, h1.2.2.1, h4.trans ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_erase] at h2
        obtain h2 | h2 := h2
        · omega
        · exact h2.2
      · ext a
        simp only [Finset.mem_insert, Finset.mem_erase]
        grind
    · rw [if_neg h1, zero_mul]

/-- Two left shifts move them back. -/
theorem idempotent_leftShifts_idempotent {c : ℕ} (hc : 1 ≤ c) {x z : IdemState m k}
    (hz : c ∈ z.1) :
    (idempotent x : SliceAlgebra m k S) * (leftShift c * leftShift (c + 1)) * idempotent z =
      if c - 1 ∈ z.1 ∧ c + 1 ∉ z.1 ∧ x.1 = insert (c + 1) (z.1.erase (c - 1)) then
        ofOption (PureElement.ofData x z (fun t => if t = c ∨ t = c + 1 then 1 else 0) ∅)
      else 0 := by
  have hI (x : IdemState m k) : opposite (idempotent x : SliceAlgebra m k S) = idempotent x :=
    extend_basisElem _ _
  have h := congrArg opposite (idempotent_rightShifts_idempotent (S := S) (z := x) hc hz)
  rw [opposite_mul, opposite_mul, opposite_mul, hI, hI, opposite_rightShift, opposite_rightShift,
    ← mul_assoc] at h
  rw [h, apply_ite opposite, map_zero, opposite_ofOption, ← PureElement.ofData_opposite]

/-- An exterior generator and a variable at another point keep every state. -/
theorem idempotent_genC_varU_idempotent {i j : ℕ} (hi : i ∈ S ∩ Finset.Icc 1 m)
    (hj : j ∈ Finset.Icc 1 m) (x z : IdemState m k) :
    (idempotent x : SliceAlgebra m k S) * (genC i * varU j) * idempotent z =
      if x = z then ofOption (PureElement.ofData x z (fun t => if t = j then 2 else 0) {i})
      else 0 := by
  set W : ℕ → ℕ := fun t => if t = j then 2 else 0
  have hW (t : ℕ) : Even (W t) := by
    simp only [W]
    split_ifs <;> simp
  have h1 : varU j * (idempotent z : SliceAlgebra m k S) =
      ofOption (PureElement.ofData z z W ∅) := by
    rw [idempotent, varU_eq_sum, sum_ofData_mul _ _ _ hW (support_point hj)
      (Finset.empty_subset _) (Finset.disjoint_empty_left _), Finset.empty_union]
    rfl
  have h2 : (genC i : SliceAlgebra m k S) * ofOption (PureElement.ofData z z W ∅) =
      ofOption (PureElement.ofData z z W {i}) := by
    unfold PureElement.ofData
    split_ifs with h h' h'
    · rw [genC_eq_sum]
      refine (sum_ofData_mul _ _ _ (fun _ => ⟨0, rfl⟩) (fun _ _ => rfl)
        (Finset.singleton_subset_iff.2 hi) (Finset.disjoint_empty_right _)).trans ?_
      rw [Finset.union_empty, PureElement.ofData, dif_pos]
      · simp
      · simpa using h'
    · exact absurd ⟨h.1, h.2.1, h.2.2.1, Finset.singleton_subset_iff.2 hi, h.2.2.2.2⟩ h'
    · exact absurd ⟨h'.1, h'.2.1, h'.2.2.1, Finset.empty_subset _, h'.2.2.2.2⟩ h
    · exact mul_zero _
  rw [mul_assoc, mul_assoc, h1, h2]
  split_ifs with h
  · subst h
    cases hu : PureElement.ofData (S := S) x x W {i} with
    | none => exact mul_zero _
    | some u =>
      rw [ofOption, idempotent, mul_def, mulHom_basisElem, idem_mul,
        if_pos (PureElement.states_of_ofData hu).1.symm]
      rfl
  · exact mul_ofData_of_ne _ _ _ h

end SliceAlgebra

variable {m k c : ℕ} {S : Finset ℕ} {up : Bool}

/-- Two generators of a maximum with the same state above it differ by a move of two neighbouring
occupied intervals. -/
theorem aboveMaximum_eq_iff {y z : MaxGen m k c} (h : y ≠ z) :
    aboveMaximum y.1 y.2 = aboveMaximum z.1 z.2 ↔
      (c - 1 ∈ y.1.1 ∧ c + 1 ∉ y.1.1 ∧ z.1.1 = insert (c + 1) (y.1.1.erase (c - 1))) ∨
        c - 1 ∈ z.1.1 ∧ c + 1 ∉ z.1.1 ∧ y.1.1 = insert (c + 1) (z.1.1.erase (c - 1)) := by
  have hc := y.2.1.1
  have hy := maxPair_aboveMaximum y.1 y.2
  have hz := maxPair_aboveMaximum z.1 z.2
  constructor
  · intro e
    rw [← e] at hz
    have hmid := hy.mid.symm.trans hz.mid
    have key (a : ℕ) (h1 : a ≠ c - 1) (h2 : a ≠ c + 1) : a ∈ y.1.1 ↔ a ∈ z.1.1 := by
      obtain ha | rfl | ha : a + 1 < c ∨ a = c ∨ c + 2 ≤ a := by omega
      · exact (hy.low a ha).symm.trans (hz.low a ha)
      · exact iff_of_true hy.mem hz.mem
      · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ a by omega)
        exact (hy.high b (by omega)).symm.trans (hz.high b (by omega))
    have hne : ¬ ∀ a, a ∈ y.1.1 ↔ a ∈ z.1.1 := fun h' =>
      h (Subtype.ext (Subtype.ext (Finset.ext h')))
    have := hy.one
    have := hz.one
    grind
  · have key {y z : MaxGen m k c} (hy : MaxPair c y.1.1 (aboveMaximum y.1 y.2).1)
        (hz : MaxPair c z.1.1 (aboveMaximum z.1 z.2).1) (h1 : c - 1 ∈ y.1.1)
        (h3 : z.1.1 = insert (c + 1) (y.1.1.erase (c - 1))) :
        aboveMaximum y.1 y.2 = aboveMaximum z.1 z.2 := by
      refine Subtype.ext (Finset.ext fun a => ?_)
      obtain ha | rfl | ha : a + 1 < c ∨ a = c - 1 ∨ c ≤ a := by omega
      · rw [hy.low a ha, hz.low a ha, h3]
        simp only [Finset.mem_insert, Finset.mem_erase]
        grind
      · rw [hy.mid, hz.mid, h3]
        simp [h1]
      · rw [hy.high a ha, hz.high a ha, h3]
        simp only [Finset.mem_insert, Finset.mem_erase]
        grind
    rintro (⟨h1, -, h3⟩ | ⟨h1, -, h3⟩)
    · exact key hy hz h1 h3
    · exact (key hz hy h1 h3).symm

/-- **The differential of a maximum** is that of Ozsváth and Szabó: between two generators it is
`R_{c+1} R_c + L_c L_{c+1}`, plus `C_c U_{c+1}` if the left end is upward and `U_c C_{c+1}` if the
right end is. -/
theorem maximum_op_nil_eq (y z : {y : IdemState (m + 2) (k + 1) // IsAllowedBelowMax m c y.1}) :
    (maximum m k S c up).op y [] z = idempotent y.1 *
      (rightShift (c + 1) * rightShift c + leftShift c * leftShift (c + 1) +
        if up then genC c * varU (c + 1) else varU c * genC (c + 1)) * idempotent z.1 := by
  have hc := y.2.1
  have hS (i : ℕ) (h : i = (maxEnds c up).1) :
      i ∈ maximumPoints c up S ∩ Finset.Icc 1 (m + 2) := by
    subst h
    simp only [Finset.mem_inter, Finset.mem_Icc, maximumPoints, maxEnds]
    cases up <;> simp <;> omega
  have hI (i : ℕ) (h : i = c ∨ i = c + 1) : i ∈ Finset.Icc 1 (m + 2) := by
    rw [Finset.mem_Icc]
    omega
  have hC : idempotent y.1 * (if up then genC c * varU (c + 1) else varU c * genC (c + 1)) *
      idempotent z.1 = if y.1 = z.1 then
        ofOption (PureElement.ofData (S := maximumPoints c up S) y.1 z.1
          (fun t => if t = (maxEnds c up).2 then 2 else 0) {(maxEnds c up).1}) else 0 := by
    cases up
    · rw [if_neg Bool.false_ne_true, varU_mul_comm c (hI c (Or.inl rfl))]
      exact idempotent_genC_varU_idempotent (hS _ rfl) (hI c (Or.inl rfl)) _ _
    · rw [if_pos rfl]
      exact idempotent_genC_varU_idempotent (hS _ rfl) (hI _ (Or.inr rfl)) _ _
  rw [maximum_op_nil, mul_add, mul_add, add_mul, add_mul, hC,
    idempotent_rightShifts_idempotent hc.1 y.2.2.1, idempotent_leftShifts_idempotent hc.1 z.2.2.1]
  unfold turned
  by_cases hyz : y = z
  · subst hyz
    have h (h1 : c - 1 ∈ y.1.1) : y.1.1 ≠ insert (c + 1) (y.1.1.erase (c - 1)) := fun h2 => by
      rw [h2] at h1
      simp only [Finset.mem_insert, Finset.mem_erase] at h1
      omega
    rw [if_pos rfl, if_pos rfl, if_neg fun h' => h h'.1 h'.2.2, zero_add, zero_add]
    congr 2
    funext t
    exact Nat.zero_add _
  · have he := aboveMaximum_eq_iff hyz
    rw [if_neg hyz, if_neg fun h => hyz (Subtype.ext h), add_zero]
    by_cases h1 : c - 1 ∈ y.1.1 ∧ c + 1 ∉ y.1.1 ∧ z.1.1 = insert (c + 1) (y.1.1.erase (c - 1))
    · rw [if_pos (he.2 (Or.inl h1)), if_pos h1, if_neg, add_zero]
      exact fun h2 => h1.2.1 (h2.2.2 ▸ Finset.mem_insert_self _ _)
    · rw [if_neg h1, zero_add]
      by_cases h2 : c - 1 ∈ z.1.1 ∧ c + 1 ∉ z.1.1 ∧ y.1.1 = insert (c + 1) (z.1.1.erase (c - 1))
      · rw [if_pos (he.2 (Or.inr h2)), if_pos h2]
      · rw [if_neg h2, if_neg fun h => (he.1 h).elim h1 h2]
        rfl

end BorderedKnot
