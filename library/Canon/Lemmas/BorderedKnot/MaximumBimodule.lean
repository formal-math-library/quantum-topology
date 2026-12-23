/-
The bimodule of a maximum is a graded type DA bimodule.
-/
import Canon.Lemmas.BorderedKnot.GradingLaws
import Canon.Lemmas.BorderedKnot.MaximumStructure

/-!
# The bimodule of a maximum

The units, the idempotents and the two gradings of the bimodule of a maximum.

## Main results

* `BorderedKnot.maximum_isDABimodule`: the laws.
* `BorderedKnot.maximum_isGradedBy`: the grading by the arcs.
-/

namespace BorderedKnot

open SliceState SliceAlgebra

variable {m k c : ℕ} {S : Finset ℕ} {up : Bool}

/-- A pure element or zero has only one coefficient. -/
theorem eq_some_of_coeff_ne_zero {o : Option (PureElement m k S)} {b : PureElement m k S}
    (h : coeff (ofOption o) b ≠ 0) : o = some b := by
  cases o with
  | none => exact absurd rfl h
  | some p =>
    by_contra hne
    exact h (Finsupp.single_eq_of_ne fun e => hne (congrArg some e.symm))

/-- The data of a pure element given by `ofData`. -/
theorem PureElement.eq_of_ofData {x y : IdemState m k} {W : ℕ → ℕ} {J : Finset ℕ}
    {b : PureElement m k S} (h : PureElement.ofData x y W J = some b) :
    b.left = x ∧ b.right = y ∧ b.weight = W ∧ b.gens = J := by
  unfold PureElement.ofData at h
  split at h
  · cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  · cases h

/-- What an operation of a maximum puts out, by the number of inputs. -/
theorem maximum_coeff_cases {y z : MaxGen m k c} {as : List (PureElement m k S)}
    {b : PureElement (m + 2) (k + 1) (maximumPoints c up S)}
    (h : coeff ((maximum m k S c up).op y as z) b ≠ 0) :
    b.left = y.1 ∧ b.right = z.1 ∧
      ((as = [] ∧ aboveMaximum y.1 y.2 = aboveMaximum z.1 z.2 ∧
          ((y = z ∧ b.weight = SlicePure.raise (maxEnds c up).2 (fun _ => 0) ∧
              b.gens = {(maxEnds c up).1}) ∨
            (b.weight = (fun t => if t = c ∨ t = c + 1 then 1 else 0) ∧ b.gens = ∅))) ∨
        ∃ a, as = [a] ∧ b.weight = spreadAt c a.weight ∧ b.gens = a.gens.image (shiftUp c)) := by
  rcases as with _ | ⟨a, _ | ⟨a', r⟩⟩
  · rw [maximum_op_nil] at h
    have hb := eq_some_of_coeff_ne_zero h
    unfold turned at hb
    split_ifs at hb with h1 h2
    · obtain ⟨e1, e2, e3, e4⟩ := PureElement.eq_of_ofData hb
      subst h1
      exact ⟨e1, e2, Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, e3, e4⟩⟩⟩
    · obtain ⟨e1, e2, e3, e4⟩ := PureElement.eq_of_ofData hb
      exact ⟨e1, e2, Or.inl ⟨rfl, h2, Or.inr ⟨e3, e4⟩⟩⟩
  · rw [maximum_op_single] at h
    have hb := eq_some_of_coeff_ne_zero h
    unfold pushed at hb
    split_ifs at hb
    obtain ⟨e1, e2, e3, e4⟩ := PureElement.eq_of_ofData hb
    exact ⟨e1, e2, Or.inr ⟨a, rfl, e3, e4⟩⟩
  · rw [maximum_op_long y z _ (by simp)] at h
    exact absurd rfl h

/-- The weight of a spread input at a point from above. -/
theorem totalWeight_pushed {a : PureElement m k S}
    {b : PureElement (m + 2) (k + 1) (maximumPoints c up S)}
    (hw : b.weight = spreadAt c a.weight) (hg : b.gens = a.gens.image (shiftUp c)) :
    (∀ t, b.totalWeight (shiftUp c t) = a.totalWeight t) ∧ b.totalWeight c = 0 ∧
      b.totalWeight (c + 1) = 0 := by
  have hout : ∀ e, (e = c ∨ e = c + 1) → e ∉ a.gens.image (shiftUp c) := fun e he h => by
    obtain ⟨s, -, hs⟩ := Finset.mem_image.1 h
    unfold shiftUp at hs
    split_ifs at hs <;> omega
  refine ⟨fun t => ?_, ?_, ?_⟩
  · simp only [PureElement.totalWeight, hw, hg, (shiftUp_injective c).mem_finset_image]
    congr 1
    unfold spreadAt shiftUp
    split_ifs <;> first | rfl | omega
  · simp [PureElement.totalWeight, hw, hg, hout c (Or.inl rfl), spreadAt]
  · simp [PureElement.totalWeight, hw, hg, hout (c + 1) (Or.inr rfl), spreadAt]

/-- The weight of an element of the differential at the points from above and at the two ends. -/
theorem totalWeight_turned {b : PureElement (m + 2) (k + 1) (maximumPoints c up S)}
    (h : (b.weight = SlicePure.raise (maxEnds c up).2 (fun _ => 0) ∧
        b.gens = {(maxEnds c up).1}) ∨
      (b.weight = (fun t => if t = c ∨ t = c + 1 then 1 else 0) ∧ b.gens = ∅)) :
    (∀ t, b.totalWeight (shiftUp c t) = 0) ∧ b.totalWeight c = b.totalWeight (c + 1) ∧
      (b.gens.card : ℤ) - b.totalWeight (maxEnds c up).1 = -1 := by
  have hne : ∀ t, shiftUp c t ≠ c ∧ shiftUp c t ≠ c + 1 := fun t => by
    unfold shiftUp; split_ifs <;> omega
  rcases h with ⟨hw, hg⟩ | ⟨hw, hg⟩
  · refine ⟨fun t => ?_, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hne t
      cases up <;>
        simp [PureElement.totalWeight, hw, hg, SlicePure.raise, maxEnds, h1, h2]
    · cases up <;> simp [PureElement.totalWeight, hw, hg, SlicePure.raise, maxEnds]
    · cases up <;> simp [PureElement.totalWeight, hw, hg, SlicePure.raise, maxEnds]
  · refine ⟨fun t => ?_, ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hne t
      simp [PureElement.totalWeight, hw, hg, h1, h2]
    · simp [PureElement.totalWeight, hw, hg]
    · cases up <;> simp [PureElement.totalWeight, hw, hg, maxEnds]

/-- The operations of a maximum preserve the Maslov grading. -/
theorem maximum_maslov (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hcm : c ≤ m + 1)
    {y z : MaxGen m k c} {as : List (PureElement m k S)}
    {b : PureElement (m + 2) (k + 1) (maximumPoints c up S)}
    (h : coeff ((maximum m k S c up).op y as z) b ≠ 0) :
    b.maslov = (as.map PureElement.maslov).sum + as.length - 1 := by
  have hup : (maxEnds c up).1 ∉ S.image (shiftUp c) := by
    intro h
    obtain ⟨s, -, hs⟩ := Finset.mem_image.1 h
    unfold shiftUp at hs
    cases up <;> simp [maxEnds] at hs <;> split_ifs at hs <;> omega
  have hsub : maximumPoints c up S ∩ Finset.Icc 1 (m + 2) =
      insert (maxEnds c up).1 (S.image (shiftUp c)) := by
    rw [show maximumPoints c up S = insert (maxEnds c up).1 (S.image (shiftUp c)) by
      cases up <;> rfl]
    refine Finset.inter_eq_left.2 fun t ht => ?_
    rcases Finset.mem_insert.1 ht with rfl | ht
    · cases up <;> simp [maxEnds] <;> omega
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      have := Finset.mem_Icc.1 (hS hs)
      unfold shiftUp
      split_ifs <;> simp <;> omega
  have key : b.maslov = b.gens.card - b.totalWeight (maxEnds c up).1 -
      ∑ t ∈ S, (b.totalWeight (shiftUp c t) : ℤ) := by
    rw [PureElement.maslov, hsub, Finset.sum_insert hup,
      Finset.sum_image (shiftUp_injective c).injOn]
    ring
  obtain ⟨-, -, ⟨rfl, -, hd⟩ | ⟨a, rfl, hw, hg⟩⟩ := maximum_coeff_cases h
  · obtain ⟨h1, -, h3⟩ := totalWeight_turned (b := b) (hd.imp_left (·.2))
    rw [key, h3]
    simp [h1]
  · obtain ⟨h1, h2, h3⟩ := totalWeight_pushed hw hg
    have h0 : b.totalWeight (maxEnds c up).1 = 0 := by cases up <;> simp [maxEnds, h2, h3]
    rw [key, h0, hg, Finset.card_image_of_injective _ (shiftUp_injective c)]
    simp [PureElement.maslov, h1, Finset.inter_eq_left.2 hS]

/-- The two ends of a maximum are joined, the other points go straight through. -/
theorem maximum_isOrientedMatching (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hcm : c ≤ m + 1) :
    DAOperations.IsOrientedMatching (m + 2) (maximumPoints c up S) m S (maximumArcs c) := by
  rintro (t | t) hp
  · simp only [DAOperations.boundaryPoints, Finset.inl_mem_disjSum, Finset.mem_Icc] at hp
    by_cases h1 : t = c
    · subst h1
      cases up <;> simp [maximumArcs, DAOperations.boundaryPoints, DAOperations.IsUpward,
        maximumPoints, shiftUp] <;> grind
    by_cases h2 : t = c + 1
    · subst h2
      cases up <;> simp [maximumArcs, DAOperations.boundaryPoints, DAOperations.IsUpward,
        maximumPoints, shiftUp] <;> grind
    have hs : shiftUp c (if t < c then t else t - 2) = t := by
      unfold shiftUp; split_ifs <;> omega
    have hmem : t ∈ maximumPoints c up S ↔ (if t < c then t else t - 2) ∈ S := by
      simp only [maximumPoints, Finset.mem_insert]
      conv_lhs => rw [← hs, (shiftUp_injective c).mem_finset_image]
      rw [hs]
      cases up <;> simp [h1, h2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [maximumArcs, Sum.elim_inl, h1, h2, if_false, DAOperations.boundaryPoints,
        Finset.inr_mem_disjSum, Finset.mem_Icc, Sum.elim_inr, hs, DAOperations.IsUpward]
    · split_ifs <;> omega
    · exact fun h => nomatch h
    · simp [hmem]
  · simp only [DAOperations.boundaryPoints, Finset.inr_mem_disjSum, Finset.mem_Icc] at hp
    have h1 : shiftUp c t ≠ c ∧ shiftUp c t ≠ c + 1 := by unfold shiftUp; split_ifs <;> omega
    have hmem : shiftUp c t ∈ maximumPoints c up S ↔ t ∈ S := by
      simp only [maximumPoints, Finset.mem_insert, (shiftUp_injective c).mem_finset_image]
      cases up <;> simp [h1.1, h1.2]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [maximumArcs, Sum.elim_inl, h1, if_false, DAOperations.boundaryPoints,
        Finset.inl_mem_disjSum, Finset.mem_Icc, Sum.elim_inr, DAOperations.IsUpward]
    · unfold shiftUp; split_ifs <;> omega
    · congr 1; unfold shiftUp; split_ifs <;> omega
    · exact fun h => nomatch h
    · simp [hmem]

/-- The operations of a maximum are balanced on every arc. -/
theorem maximum_balance (hc : 1 ≤ c) {y z : MaxGen m k c} {as : List (PureElement m k S)}
    {b : PureElement (m + 2) (k + 1) (maximumPoints c up S)}
    (h : coeff ((maximum m k S c up).op y as z) b ≠ 0) :
    ∀ p ∈ DAOperations.boundaryPoints (m + 2) m,
      let σ : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => if t ∈ maximumPoints c up S then -1 else 1)
        (fun t => if t ∈ S then -1 else 1)
      let out : ℕ ⊕ ℕ → ℚ := Sum.elim (fun t => (b.totalWeight t : ℚ) / 2) (fun _ => 0)
      let inp : ℕ ⊕ ℕ → ℚ :=
        Sum.elim (fun _ => 0) (fun t => (DAOperations.inputWeight as t : ℚ) / 2)
      0 + (σ p * inp p + σ (maximumArcs c p) * inp (maximumArcs c p)) =
        0 + (σ p * out p + σ (maximumArcs c p) * out (maximumArcs c p)) := by
  have key : (∀ t, b.totalWeight (shiftUp c t) = DAOperations.inputWeight as t) ∧
      b.totalWeight c = b.totalWeight (c + 1) := by
    obtain ⟨-, -, ⟨rfl, -, hd⟩ | ⟨a, rfl, hw, hg⟩⟩ := maximum_coeff_cases h
    · obtain ⟨h1, h2, -⟩ := totalWeight_turned (b := b) (hd.imp_left (·.2))
      exact ⟨fun t => by simp [DAOperations.inputWeight, h1], h2⟩
    · obtain ⟨h1, h2, h3⟩ := totalWeight_pushed hw hg
      exact ⟨fun t => by simp [DAOperations.inputWeight, h1], h2.trans h3.symm⟩
  obtain ⟨k1, k2⟩ := key
  have hsgn : ∀ t, (shiftUp c t ∈ maximumPoints c up S ↔ t ∈ S) := fun t => by
    have h1 : shiftUp c t ≠ c ∧ shiftUp c t ≠ c + 1 := by unfold shiftUp; split_ifs <;> omega
    simp only [maximumPoints, Finset.mem_insert, (shiftUp_injective c).mem_finset_image]
    cases up <;> simp [h1.1, h1.2]
  have hcc : c ∈ maximumPoints c up S ↔ c + 1 ∉ maximumPoints c up S := by
    have : ∀ e, (e = c ∨ e = c + 1) → e ∉ S.image (shiftUp c) := fun e he h => by
      obtain ⟨s, -, hs⟩ := Finset.mem_image.1 h
      unfold shiftUp at hs
      split_ifs at hs <;> omega
    cases up <;> simp [maximumPoints, this c (Or.inl rfl), this (c + 1) (Or.inr rfl)]
  rintro (t | t) hp
  · by_cases h1 : t = c
    · subst h1
      simp only [maximumArcs, Sum.elim_inl, if_true, mul_zero, add_zero, k2]
      by_cases hm : t ∈ maximumPoints t up S
      · simp [hm, hcc.1 hm]
      · simp [hm, not_not.1 (fun hn => hm (hcc.2 hn))]
    by_cases h2 : t = c + 1
    · subst h2
      simp only [maximumArcs, Sum.elim_inl, Nat.succ_ne_self, if_false, if_true, mul_zero,
        add_zero, k2]
      by_cases hm : c ∈ maximumPoints c up S
      · simp [hm, hcc.1 hm]
      · simp [hm, not_not.1 (fun hn => hm (hcc.2 hn))]
    have hs : shiftUp c (if t < c then t else t - 2) = t := by
      unfold shiftUp; split_ifs <;> omega
    simp only [maximumArcs, Sum.elim_inl, h1, h2, if_false, Sum.elim_inr, mul_zero, zero_add,
      add_zero]
    conv_rhs => rw [← hs, k1, if_congr (hsgn _) rfl rfl]
  · simp only [maximumArcs, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_add, add_zero, k1,
      if_congr (hsgn t) rfl rfl]

/-- An idempotent is spread to an idempotent. -/
theorem pushed_idem (y : MaxGen m k c) :
    pushed up y (PureElement.idem (S := S) (aboveMaximum y.1 y.2)) y =
      some (PureElement.idem y.1) := by
  unfold pushed
  rw [if_pos ⟨rfl, rfl, rfl⟩,
    show spreadAt c (PureElement.idem (S := S) (aboveMaximum y.1 y.2)).weight = fun _ => 0 from
      funext fun t => by simp [spreadAt, PureElement.idem],
    show (PureElement.idem (S := S) (aboveMaximum y.1 y.2)).gens.image (shiftUp c) = ∅ from rfl]
  exact PureElement.ofData_self (PureElement.idem y.1)

/-- The bimodule of a maximum is a type DA bimodule. -/
theorem maximum_isDABimodule (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hcm : c ≤ m + 1) :
    (maximum m k S c up).IsDABimodule where
  outgoing y as z b hb := ⟨(maximum_coeff_cases hb).1, (maximum_coeff_cases hb).2.1⟩
  incoming y as z h := by
    by_contra hn
    exact h (if_neg hn)
  unit_self y :=
    (maximum_op_single (S := S) (up := up) y _ y).trans (congrArg ofOption (pushed_idem y))
  unit_other y z h := by
    refine (maximum_op_single (S := S) (up := up) y _ z).trans ?_
    unfold pushed
    rw [if_neg fun hh => h (maxGen_ext hh.2.2 hh.1)]
    rfl
  unit_among y as z h _ := maximum_op_long y z as h
  maslov_op y as z b hb := by
    have := maximum_maslov hS hc hcm hb
    show b.maslov + 0 = 0 + _ + _ - 1
    omega
  alexander_op y as z b hb :=
    (maximum m k S c up).alexander_of_balance (maximum_isOrientedMatching hS hc hcm) (fun _ _ => 0)
      (fun _ => (by simp : (0 : ℚ) = _)) y z as b (maximum_balance hc hb)
  structure_eq y as z := maximum_structure_eq y as z

/-- The bimodule of a maximum is graded by its one-manifold. -/
theorem maximum_isGradedBy (hS : S ⊆ Finset.Icc 1 m) (hc : 1 ≤ c) (hcm : c ≤ m + 1) :
    (maximum m k S c up).IsGradedBy (maximumArcs c) :=
  ⟨maximum_isOrientedMatching hS hc hcm, (maximum_isDABimodule hS hc hcm).maslov_op,
    fun _ _ => 0, fun _ _ _ => rfl, fun _ => (by simp : (0 : ℚ) = _),
    fun _ _ _ _ hb => maximum_balance hc hb⟩

end BorderedKnot
