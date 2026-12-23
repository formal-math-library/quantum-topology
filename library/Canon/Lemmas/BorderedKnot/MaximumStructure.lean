/-
The structure equation of the bimodule of a maximum.
-/
import Canon.Lemmas.BorderedKnot.MaximumRelation
import Canon.Lemmas.BorderedKnot.PureOption
import Canon.Lemmas.BorderedKnot.ShortInputs

/-!
# The bimodule of a maximum satisfies the structure equation

The operations of the maximum are loops, switches and spread elements; the identities of
`MaximumRelation` give the structure equation with zero, one and two inputs, and it is empty for
more.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.maximum_structure_eq`: the structure equation.
-/

namespace BorderedKnot

open SliceState SliceAlgebra

attribute [local instance] Classical.propDecidable

variable {m k c : ℕ} {S : Finset ℕ} {up : Bool}

/-- The state above is the one determined by the state below. -/
theorem maxPair_aboveMaximum (y : IdemState (m + 2) (k + 1)) (h : IsAllowedBelowMax m c y.1) :
    MaxPair c y.1 (aboveMaximum y h).1 := by
  obtain ⟨⟨hc, hcm⟩, hy, hone⟩ := h
  refine ⟨hy, hone, fun a ha => ?_, ?_, fun a ha => ?_⟩
  all_goals simp only [aboveMaximum, Finset.mem_image, Finset.mem_erase, ne_eq]
  · constructor
    · rintro ⟨b, ⟨hbc, hb⟩, e⟩
      unfold mergeInterval at e
      split_ifs at e
      · exact e ▸ hb
      all_goals omega
    · exact fun hb => ⟨a, ⟨by omega, hb⟩, by unfold mergeInterval; split_ifs <;> omega⟩
  · constructor
    · rintro ⟨b, ⟨hbc, hb⟩, e⟩
      unfold mergeInterval at e
      split_ifs at e
      · omega
      · obtain rfl | rfl : b = c - 1 ∨ b = c + 1 := by omega
        · exact Or.inl hb
        · exact Or.inr hb
      · omega
    · rintro (hb | hb)
      · exact ⟨_, ⟨by omega, hb⟩, by unfold mergeInterval; split_ifs <;> omega⟩
      · exact ⟨_, ⟨by omega, hb⟩, by unfold mergeInterval; split_ifs <;> omega⟩
  · constructor
    · rintro ⟨b, ⟨hbc, hb⟩, e⟩
      unfold mergeInterval at e
      split_ifs at e
      · omega
      · omega
      · rwa [show a + 2 = b by omega]
    · exact fun hb => ⟨_, ⟨by omega, hb⟩, by unfold mergeInterval; split_ifs <;> omega⟩

/-- The generators of a maximum. -/
abbrev MaxGen (m k c : ℕ) := {y : IdemState (m + 2) (k + 1) // IsAllowedBelowMax m c y.1}

/-- A state below a maximum exists over a state above for each count in its range. -/
theorem exists_maxGen (x : IdemState m k) (hc : 1 ≤ c) (hcm : c ≤ m + 1) {n : ℤ}
    (h1 : countFrom x.1 c + 1 ≤ n) (h2 : n ≤ countFrom x.1 (c - 1) + 1) :
    ∃ y : MaxGen m k c, aboveMaximum y.1 y.2 = x ∧ countFrom y.1.1 c = n := by
  obtain ⟨y, hy, hn⟩ := MaxPair.exists_of_count hc x.1 h1 h2
  have hle := hy.le_of hcm x.le
  have hcard : y.card = k + 1 := by
    have h0 := hy.countFrom_low (show 0 < c from hc)
    rw [countFrom_zero, countFrom_zero, x.card] at h0
    omega
  have hmem : y ∈ (Finset.range (m + 2 + 1)).powersetCard (k + 1) :=
    Finset.mem_powersetCard.2 ⟨fun a ha => Finset.mem_range.2 (by have := hle a ha; omega), hcard⟩
  refine ⟨⟨⟨y, hmem⟩, ⟨hc, hcm⟩, hy.mem, hy.one⟩, Subtype.ext ?_, hn⟩
  set w : MaxGen m k c := ⟨⟨y, hmem⟩, ⟨hc, hcm⟩, hy.mem, hy.one⟩
  have hw := maxPair_aboveMaximum w.1 w.2
  ext a
  rcases lt_trichotomy (a + 1) c with ha | ha | ha
  · rw [hw.low a ha, hy.low a ha]
  · obtain rfl : a = c - 1 := by omega
    exact hw.mid.trans hy.mid.symm
  · rw [hw.high a (by omega), hy.high a (by omega)]

/-- The count below lies in the range of the state above. -/
theorem count_mem_range (y : MaxGen m k c) :
    countFrom (aboveMaximum y.1 y.2).1 c + 1 ≤ countFrom y.1.1 c ∧
      countFrom y.1.1 c ≤ countFrom (aboveMaximum y.1 y.2).1 (c - 1) + 1 := by
  have h := maxPair_aboveMaximum y.1 y.2
  have hc := y.2.1.1
  have h1 := h.countFrom_c
  have h2 := h.countFrom_low (show c - 1 < c by omega)
  have h3 := countFrom_eq_succ_add_ind y.1.1 (c - 1)
  rw [show c - 1 + 1 = c by omega] at h3
  have h4 : 0 ≤ ind y.1.1 (c + 1) ∧ 0 ≤ ind y.1.1 (c - 1) := by
    unfold ind; constructor <;> split <;> norm_num
  omega

/-- A generator is fixed by the state above and the count. -/
theorem maxGen_ext {y z : MaxGen m k c} (h : aboveMaximum y.1 y.2 = aboveMaximum z.1 z.2)
    (e : countFrom y.1.1 c = countFrom z.1.1 c) : y = z :=
  Subtype.ext (Subtype.ext ((maxPair_aboveMaximum y.1 y.2).unique
    (h ▸ maxPair_aboveMaximum z.1 z.2) e))

/-- The upward end of a maximum and the other one. -/
def maxEnds (c : ℕ) (up : Bool) : ℕ × ℕ :=
  if up then (c, c + 1) else (c + 1, c)

open Classical in
/-- An input spread between two generators, as an optional pure element. -/
noncomputable def pushed (up : Bool) (y : MaxGen m k c) (a : PureElement m k S)
    (z : MaxGen m k c) :
    Option (PureElement (m + 2) (k + 1) (maximumPoints c up S)) :=
  if countFrom y.1.1 c = countFrom z.1.1 c ∧ a.left = aboveMaximum y.1 y.2 ∧
      a.right = aboveMaximum z.1 z.2 then
    PureElement.ofData y.1 z.1 (spreadAt c a.weight) (a.gens.image (shiftUp c))
  else none

open Classical in
/-- The differential between two generators, as an optional pure element. -/
noncomputable def turned (S : Finset ℕ) (up : Bool) (y z : MaxGen m k c) :
    Option (PureElement (m + 2) (k + 1) (maximumPoints c up S)) :=
  if y = z then
    PureElement.ofData y.1 z.1 (SlicePure.raise (maxEnds c up).2 fun _ => 0) {(maxEnds c up).1}
  else if aboveMaximum y.1 y.2 = aboveMaximum z.1 z.2 then
    PureElement.ofData y.1 z.1 (fun t => if t = c ∨ t = c + 1 then 1 else 0) ∅
  else none

/-- The operation without input. -/
theorem maximum_op_nil (y z : MaxGen m k c) :
    (maximum m k S c up).op y [] z = ofOption (turned S up y z) := by
  classical
  show (if DAOperations.Composable (aboveMaximum y.1 y.2) [] (aboveMaximum z.1 z.2) then _
    else _) = _
  unfold turned
  by_cases hyz : y = z
  · subst hyz
    rw [if_pos (show DAOperations.Composable _ [] _ from rfl), if_pos rfl]
    simp only [if_true]
    rw [show (if up then c else c + 1) = (maxEnds c up).1 by cases up <;> rfl]
    refine pureOf_eq _ _ _ _ _ fun t => ?_
    unfold maxEnds SlicePure.raise
    cases up <;> simp <;> split_ifs <;> omega
  · rw [if_neg hyz]
    by_cases he : aboveMaximum y.1 y.2 = aboveMaximum z.1 z.2
    · rw [if_pos (show DAOperations.Composable _ [] _ from he), if_pos he]
      simp only [hyz, if_false]
      exact pureOf_eq _ _ _ _ _ fun t => by split_ifs <;> simp_all
    · rw [if_neg (show ¬ DAOperations.Composable _ [] _ from he), if_neg he, if_neg hyz]
      rfl

/-- The operation with one input. -/
theorem maximum_op_single (y : MaxGen m k c) (a : PureElement m k S) (z : MaxGen m k c) :
    (maximum m k S c up).op y [a] z = ofOption (pushed up y a z) := by
  classical
  show (if DAOperations.Composable (aboveMaximum y.1 y.2) [a] (aboveMaximum z.1 z.2) then _
    else _) = _
  unfold pushed
  by_cases h : a.left = aboveMaximum y.1 y.2 ∧ a.right = aboveMaximum z.1 z.2
  · rw [if_pos (show DAOperations.Composable _ [a] _ from ⟨h.1, h.2⟩)]
    have hT : ∀ t, (if t < c then (a.totalWeight t : ℤ) else if t ≤ c + 1 then 0
        else (a.totalWeight (t - 2) : ℤ)) =
        (spreadAt c a.weight t : ℕ) + if t ∈ a.gens.image (shiftUp c) then 2 else 0 := by
      intro t
      simp only [PureElement.totalWeight, spreadAt]
      by_cases h1 : t < c
      · have : t ∈ a.gens.image (shiftUp c) ↔ t ∈ a.gens := by
          conv_lhs => rw [show t = shiftUp c t by simp [shiftUp, h1]]
          exact (shiftUp_injective c).mem_finset_image
        simp [h1, this]
      by_cases h2 : t ≤ c + 1
      · have : t ∉ a.gens.image (shiftUp c) := by
          simp only [Finset.mem_image, not_exists, not_and]
          intro s _ hs
          unfold shiftUp at hs
          split_ifs at hs <;> omega
        simp [h1, h2, this]
      · have : t ∈ a.gens.image (shiftUp c) ↔ t - 2 ∈ a.gens := by
          conv_lhs => rw [show t = shiftUp c (t - 2) by
            simp [shiftUp, show ¬ t - 2 < c by omega]; omega]
          exact (shiftUp_injective c).mem_finset_image
        simp [h1, h2, this]
    rw [pureOf_eq _ _ _ (spreadAt c a.weight) _ hT]
    by_cases e : countFrom y.1.1 c = countFrom z.1.1 c
    · rw [if_pos ⟨e, h⟩]
    · rw [if_neg fun hh => e hh.1]
      have : PureElement.ofData (S := maximumPoints c up S) y.1 z.1 (spreadAt c a.weight)
          (a.gens.image (shiftUp c)) = none := by
        refine dif_neg fun hh => e ?_
        have := hh.1 c
        simpa [spreadAt, abs_nonpos_iff, sub_eq_zero] using this
      rw [this]
  · rw [if_neg fun hh : DAOperations.Composable _ [a] _ => h ⟨hh.1, hh.2⟩,
      if_neg fun hh => h hh.2]
    rfl

/-- There is no operation with two or more inputs. -/
theorem maximum_op_long (y z : MaxGen m k c) :
    ∀ as : List (PureElement m k S), 2 ≤ as.length → (maximum m k S c up).op y as z = 0
  | [], h => by simp at h
  | [_], h => by simp at h
  | _ :: _ :: _, _ => by
    classical
    show (if _ then _ else _) = _
    split_ifs <;> rfl

/-- The data of a switch or a loop. -/
theorem map_turned (y z : MaxGen m k c) :
    (turned S up y z).map PureElement.toPure =
      open Classical in
      if y = z then SlicePure.maxLoop m (maxEnds c up).2 (maxEnds c up).1 y.1.1
      else if aboveMaximum y.1 y.2 = aboveMaximum z.1 z.2 then
        SlicePure.maxSwitch m c y.1.1 z.1.1
      else none := by
  classical
  obtain ⟨hc, hcm⟩ := y.2.1
  unfold turned
  split_ifs with h1 h2
  · subst h1
    have hx : ∀ a ∈ y.1.1, a ≤ m + 2 := y.1.le
    refine PureElement.map_ofData _ _ _ _ (fun t => by simp) (fun t => ?_) (fun t ht => ?_) ?_
    · simp only [SlicePure.raise, sub_self, sub_zero]
      split <;> decide
    · simp only [SlicePure.raise, maxEnds]
      cases up <;> simp <;> omega
    · simp only [Finset.singleton_subset_iff, Finset.mem_inter, Finset.mem_Icc, maximumPoints,
        maxEnds]
      cases up <;> simp <;> omega
  · have hp := SlicePure.IsPure.switch hc hcm (maxPair_aboveMaximum y.1 y.2)
      (h2 ▸ maxPair_aboveMaximum z.1 z.2) (aboveMaximum y.1 y.2).le
    refine PureElement.map_ofData _ _ _ _ hp.min_le (fun t => ?_) (fun t ht => ?_)
      (Finset.empty_subset _)
    · have hy := maxPair_aboveMaximum y.1 y.2
      have hz := maxPair_aboveMaximum z.1 z.2
      rw [← h2] at hz
      have hne : countFrom y.1.1 c ≠ countFrom z.1.1 c := fun e => h1 (maxGen_ext h2 e)
      have b1 := count_mem_range y
      have b2 := count_mem_range z
      rw [← h2] at b2
      have hr := countFrom_eq_succ_add_ind (aboveMaximum y.1 y.2).1 (c - 1)
      rw [show c - 1 + 1 = c by omega] at hr
      have hr' : ind (aboveMaximum y.1 y.2).1 (c - 1) ≤ 1 := by unfold ind; split <;> norm_num
      have e1 := hy.countFrom_succ
      have e2 := hz.countFrom_succ
      have e3 := hy.countFrom_c
      have e4 := hz.countFrom_c
      rw [Int.even_iff]
      rcases lt_trichotomy t c with ht | rfl | ht
      · simp [hy.countFrom_low ht, hz.countFrom_low ht, show t ≠ c by omega,
          show t ≠ c + 1 by omega]
      · simp only [true_or, if_true, Nat.cast_one]; omega
      · rcases Nat.eq_or_lt_of_le (show c + 1 ≤ t from ht) with rfl | ht'
        · simp only [or_true, if_true, Nat.cast_one]; omega
        · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
          rw [hy.countFrom_high (show c ≤ s by omega), hz.countFrom_high (show c ≤ s by omega)]
          simp [show s + 2 ≠ c by omega, show s + 2 ≠ c + 1 by omega]
    · exact if_neg (by omega)
  · rfl

/-- The data of a spread input. -/
theorem map_pushed (y : MaxGen m k c) (a : PureElement m k S) (z : MaxGen m k c) :
    (pushed up y a z).map PureElement.toPure =
      open Classical in
      if countFrom y.1.1 c = countFrom z.1.1 c ∧ a.left = aboveMaximum y.1 y.2 ∧
          a.right = aboveMaximum z.1 z.2 then
        SlicePure.spreadMax m c y.1.1 z.1.1 a.toPure
      else none := by
  classical
  obtain ⟨hc, hcm⟩ := y.2.1
  unfold pushed
  split_ifs with h
  · obtain ⟨e, hl, hr⟩ := h
    have hy : MaxPair c y.1.1 a.toPure.left := by
      show MaxPair c y.1.1 a.left.1
      rw [hl]; exact maxPair_aboveMaximum y.1 y.2
    have hz : MaxPair c z.1.1 a.toPure.right := by
      show MaxPair c z.1.1 a.right.1
      rw [hr]; exact maxPair_aboveMaximum z.1 z.2
    refine PureElement.map_ofData _ _ _ _ (hy.abs_le_spreadAt hz e a.min_le) (fun t => ?_)
      (fun t ht => ?_) ?_
    · unfold spreadAt
      split_ifs with h1 h2
      · rw [hy.countFrom_low h1, hz.countFrom_low h1, add_sub_add_right_eq_sub]
        exact a.parity t
      · obtain rfl | rfl : t = c ∨ t = c + 1 := by omega
        · simp [e]
        · simp [hy.countFrom_succ_eq hz e]
      · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
        rw [hy.countFrom_high (show c ≤ s by omega), hz.countFrom_high (show c ≤ s by omega)]
        simpa [PureElement.toPure] using a.parity s
    · unfold spreadAt
      split_ifs <;> first | rfl | exact a.support _ (by omega)
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
      have hs' := a.gens_subset hs
      simp only [Finset.mem_inter, Finset.mem_Icc] at hs'
      simp only [Finset.mem_inter, Finset.mem_Icc, maximumPoints, Finset.mem_insert]
      refine ⟨Or.inr (Finset.mem_image.2 ⟨s, hs'.1, rfl⟩), ?_, ?_⟩ <;>
        unfold shiftUp <;> split_ifs <;> omega
  · rfl

/-- The differential of a spread input is the spread differential. -/
theorem differential_pushed (y : MaxGen m k c) (a : PureElement m k S) (z : MaxGen m k c) :
    differential (ofOption (pushed up y a z)) =
      extend (fun b => ofOption (pushed up y b z)) (differential (basisElem a)) := by
  classical
  obtain ⟨hc, hcm⟩ := y.2.1
  rw [differential_ofOption _ (a.gens.image (shiftUp c))]
  · simp only [differential, extend_basisElem, map_sum]
    rw [Finset.sum_image ((shiftUp_injective c).injOn)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have key : (pushed up y a z).bind (PureElement.deriv (shiftUp c j)) =
        (PureElement.deriv j a).bind fun b => pushed up y b z := by
      refine PureElement.option_ext ?_
      rw [PureElement.map_bind_deriv, map_pushed]
      by_cases h : countFrom y.1.1 c = countFrom z.1.1 c ∧ a.left = aboveMaximum y.1 y.2 ∧
          a.right = aboveMaximum z.1 z.2
      · rw [if_pos h, SlicePure.deriv_spreadMax hc hcm a.isPure
          (show MaxPair c y.1.1 a.left.1 from h.2.1 ▸ maxPair_aboveMaximum y.1 y.2)
          (show MaxPair c z.1.1 a.right.1 from h.2.2 ▸ maxPair_aboveMaximum z.1 z.2) h.1,
          ← PureElement.map_deriv]
        cases hb : PureElement.deriv j a with
        | none => rfl
        | some b =>
          have hlr : b.left = a.left ∧ b.right = a.right := by
            unfold PureElement.deriv PureElement.ofData at hb
            split_ifs at hb
            cases hb; exact ⟨rfl, rfl⟩
          simp [map_pushed, hlr, h]
      · rw [if_neg h, Option.bind_none]
        cases hb : PureElement.deriv j a with
        | none => rfl
        | some b =>
          have hlr : b.left = a.left ∧ b.right = a.right := by
            unfold PureElement.deriv PureElement.ofData at hb
            split_ifs at hb
            cases hb; exact ⟨rfl, rfl⟩
          simp [map_pushed, hlr, h]
    rw [key]
    cases PureElement.deriv j a <;> simp [ofOption]
  · intro p hp
    simp only [Option.mem_def, pushed, PureElement.ofData] at hp
    split_ifs at hp
    cases hp
    exact subset_rfl

/-- The relation with two inputs: products are spread to products. -/
theorem pushed_mul_sum (y : MaxGen m k c) (a b : PureElement m k S) (w : MaxGen m k c) :
    ∑ z : MaxGen m k c, ofOption (pushed up y a z) * ofOption (pushed up z b w) =
      extend (fun u => ofOption (pushed up y u w)) (basisElem a * basisElem b) := by
  classical
  obtain ⟨hc, hcm⟩ := y.2.1
  rw [mul_def, mulHom_basisElem]
  by_cases hH : countFrom y.1.1 c = countFrom w.1.1 c ∧ a.left = aboveMaximum y.1 y.2 ∧
      a.right = b.left ∧ b.right = aboveMaximum w.1 w.2
  swap
  · rw [Finset.sum_eq_zero fun z _ => ?_]
    · cases hu : PureElement.mul a b with
      | none => simp [ofOption]
      | some u =>
        have : a.right = b.left ∧ u.left = a.left ∧ u.right = b.right := by
          unfold PureElement.mul PureElement.ofData at hu
          split_ifs at hu with h1 h2
          cases hu; exact ⟨h1.1, rfl, rfl⟩
        rw [ofOption, extend_basisElem, pushed, if_neg fun hh => hH
          ⟨hh.1, this.2.1 ▸ hh.2.1, this.1, this.2.2 ▸ hh.2.2⟩]
        rfl
    · unfold pushed
      split_ifs with h1 h2
      · exact absurd ⟨h1.1.trans h2.1, h1.2.1, h1.2.2.trans h2.2.1.symm, h2.2.2⟩ hH
      all_goals simp [ofOption]
  obtain ⟨e, hl, hm, hr⟩ := hH
  have hx : MaxPair c y.1.1 a.toPure.left := by
    show MaxPair c y.1.1 a.left.1
    rw [hl]; exact maxPair_aboveMaximum y.1 y.2
  have hwp : MaxPair c w.1.1 b.toPure.right := by
    show MaxPair c w.1.1 b.right.1
    rw [hr]; exact maxPair_aboveMaximum w.1 w.2
  have hab : a.toPure.right = b.toPure.left := congrArg Subtype.val hm
  have hR : extend (fun u => ofOption (pushed up y u w)) (ofOption (PureElement.mul a b)) =
      ofOption ((PureElement.mul a b).bind fun u => pushed up y u w) := by
    cases PureElement.mul a b <;> simp [ofOption]
  have hmapR : ((PureElement.mul a b).bind fun u => pushed up y u w).map PureElement.toPure =
      (SlicePure.mul m a.toPure b.toPure).bind (SlicePure.spreadMax m c y.1.1 w.1.1) := by
    rw [← PureElement.map_mul]
    cases hu : PureElement.mul a b with
    | none => rfl
    | some u =>
      have : u.left = a.left ∧ u.right = b.right := by
        unfold PureElement.mul PureElement.ofData at hu
        split_ifs at hu
        cases hu; exact ⟨rfl, rfl⟩
      simp [map_pushed, this, e, hl, hr]
  rw [hR]
  by_cases hn : countFrom a.right.1 c + 1 ≤ countFrom y.1.1 c ∧
      countFrom y.1.1 c ≤ countFrom a.right.1 (c - 1) + 1
  · obtain ⟨z, hz, hzc⟩ := exists_maxGen a.right hc hcm hn.1 hn.2
    rw [Finset.sum_eq_single z]
    · rw [ofOption_mul_ofOption]
      refine congrArg ofOption (PureElement.option_ext ?_)
      rw [PureElement.map_bind_mul, map_pushed, map_pushed, hmapR,
        if_pos ⟨hzc.symm, hl, hz.symm⟩, if_pos ⟨hzc.trans e, hm.symm.trans hz.symm, hr⟩]
      exact SlicePure.spreadMax_mul hc hcm a.isPure b.isPure hab hx
        (show MaxPair c z.1.1 a.right.1 from hz ▸ maxPair_aboveMaximum z.1 z.2) hwp hzc.symm
        (hzc.trans e)
    · intro z' _ hne
      rw [pushed, if_neg fun hh => hne (maxGen_ext (hh.2.2.symm.trans hz.symm)
        (hh.1.symm.trans hzc.symm))]
      simp [ofOption]
    · simp
  · rw [Finset.sum_eq_zero fun z _ => ?_]
    · rw [show (PureElement.mul a b).bind (fun u => pushed up y u w) = none from
        PureElement.option_ext (hmapR.trans (SlicePure.spreadMax_mul_detour hc hcm a.isPure
          b.isPure hab hx hwp e a.not_vanishes b.not_vanishes hn))]
      rfl
    · rw [pushed, if_neg fun hh => hn ?_]
      · simp [ofOption]
      · have := count_mem_range z
        rw [← hh.2.2, ← hh.1] at this
        exact this

/-- The relation with one input: the differential commutes with spreading. -/
theorem turned_pushed_sum (y : MaxGen m k c) (a : PureElement m k S) (w : MaxGen m k c) :
    ∑ z : MaxGen m k c, (ofOption (turned S up y z) * ofOption (pushed up z a w) +
      ofOption (pushed up y a z) * ofOption (turned S up z w)) = 0 := by
  classical
  obtain ⟨hc, hcm⟩ := y.2.1
  by_cases hH : a.left = aboveMaximum y.1 y.2 ∧ a.right = aboveMaximum w.1 w.2
  swap
  · refine Finset.sum_eq_zero fun z _ => ?_
    have e1 : turned S up y z = none ∨ pushed up z a w = none := by
      by_cases hz : aboveMaximum y.1 y.2 = aboveMaximum z.1 z.2
      · exact Or.inr (if_neg fun hh => hH ⟨hh.2.1.trans hz.symm, hh.2.2⟩)
      · exact Or.inl (by rw [turned, if_neg fun (h : y = z) => hz (h ▸ rfl), if_neg hz])
    have e2 : pushed up y a z = none ∨ turned S up z w = none := by
      by_cases hz : aboveMaximum z.1 z.2 = aboveMaximum w.1 w.2
      · exact Or.inl (if_neg fun hh => hH ⟨hh.2.1, hh.2.2.trans hz⟩)
      · exact Or.inr (by rw [turned, if_neg fun (h : z = w) => hz (h ▸ rfl), if_neg hz])
    rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> simp [e1, e2, ofOption]
  obtain ⟨hl, hr⟩ := hH
  have hx : MaxPair c y.1.1 a.toPure.left := by
    show MaxPair c y.1.1 a.left.1
    rw [hl]; exact maxPair_aboveMaximum y.1 y.2
  have hwp : MaxPair c w.1.1 a.toPure.right := by
    show MaxPair c w.1.1 a.right.1
    rw [hr]; exact maxPair_aboveMaximum w.1 w.2
  rw [Finset.sum_add_distrib]
  by_cases e : countFrom y.1.1 c = countFrom w.1.1 c
  · -- loops commute
    rw [Finset.sum_eq_single y, Finset.sum_eq_single w, ofOption_mul_ofOption,
      ofOption_mul_ofOption]
    · rw [show (turned S up y y).bind (fun u => (pushed up y a w).bind (u.mul ·)) =
          (pushed up y a w).bind (fun u => (turned S up w w).bind (u.mul ·)) from
        PureElement.option_ext (by
          rw [PureElement.map_bind_mul, PureElement.map_bind_mul, map_turned, map_turned,
            map_pushed, if_pos rfl, if_pos rfl, if_pos ⟨e, hl, hr⟩]
          exact SlicePure.maxLoop_comm hc hcm a.isPure hx hwp e
            (by unfold maxEnds; cases up <;> simp))]
      exact ZModModule.add_self _
    · intro z _ hne
      rw [pushed, if_neg fun hh => hne (maxGen_ext (hh.2.2.symm.trans hr) (hh.1.symm.trans e))]
      simp [ofOption]
    · simp
    · intro z _ hne
      rw [show pushed up z a w = none from if_neg fun hh => hne
        (maxGen_ext (hh.2.1.symm.trans hl) (hh.1.trans e.symm))]
      simp [ofOption]
    · simp
  · -- switches commute
    have hsum1 : ∀ v : MaxGen m k c, aboveMaximum v.1 v.2 = a.left →
        countFrom v.1.1 c = countFrom w.1.1 c →
        ∑ z, ofOption (turned S up y z) * ofOption (pushed up z a w) =
          ofOption (turned S up y v) * ofOption (pushed up v a w) := by
      intro v hv hvc
      refine Finset.sum_eq_single v (fun z _ hne => ?_) (by simp)
      rw [show pushed up z a w = none from if_neg fun hh => hne
        (maxGen_ext (hh.2.1.symm.trans hv.symm) (hh.1.trans hvc.symm))]
      simp [ofOption]
    have hsum2 : ∀ v : MaxGen m k c, aboveMaximum v.1 v.2 = a.right →
        countFrom v.1.1 c = countFrom y.1.1 c →
        ∑ z, ofOption (pushed up y a z) * ofOption (turned S up z w) =
          ofOption (pushed up y a v) * ofOption (turned S up v w) := by
      intro v hv hvc
      refine Finset.sum_eq_single v (fun z _ hne => ?_) (by simp)
      rw [pushed, if_neg fun hh => hne
        (maxGen_ext (hh.2.2.symm.trans hv.symm) (hh.1.symm.trans hvc.symm))]
      simp [ofOption]
    by_cases h1 : countFrom a.left.1 c + 1 ≤ countFrom w.1.1 c ∧
        countFrom w.1.1 c ≤ countFrom a.left.1 (c - 1) + 1
    · obtain ⟨z, hz, hzc⟩ := exists_maxGen a.left hc hcm h1.1 h1.2
      have hzy : y ≠ z := fun h => e (h ▸ hzc)
      rw [hsum1 z hz hzc]
      by_cases h2 : countFrom a.right.1 c + 1 ≤ countFrom y.1.1 c ∧
          countFrom y.1.1 c ≤ countFrom a.right.1 (c - 1) + 1
      · obtain ⟨v, hv, hvc⟩ := exists_maxGen a.right hc hcm h2.1 h2.2
        have hvw : v ≠ w := fun h => e ((h ▸ hvc).symm)
        rw [hsum2 v hv hvc, ofOption_mul_ofOption, ofOption_mul_ofOption,
          show (turned S up y z).bind (fun u => (pushed up z a w).bind (u.mul ·)) =
            (pushed up y a v).bind (fun u => (turned S up v w).bind (u.mul ·)) from
          PureElement.option_ext (by
            rw [PureElement.map_bind_mul, PureElement.map_bind_mul, map_turned, map_turned,
              map_pushed, map_pushed, if_neg hzy, if_neg hvw, if_pos (hl.symm.trans hz.symm),
              if_pos ⟨hzc, hz.symm, hr⟩, if_pos ⟨hvc.symm, hl, hv.symm⟩,
              if_pos (hv.trans hr)]
            exact SlicePure.maxSwitch_comm hc hcm a.isPure hx
              (show MaxPair c z.1.1 a.left.1 from hz ▸ maxPair_aboveMaximum z.1 z.2)
              (show MaxPair c v.1.1 a.right.1 from hv ▸ maxPair_aboveMaximum v.1 v.2) hwp hzc
              hvc.symm)]
        exact ZModModule.add_self _
      · rw [Finset.sum_eq_zero (f := fun z => ofOption (pushed up y a z) *
          ofOption (turned S up z w)) fun z' _ => ?_, add_zero, ofOption_mul_ofOption]
        · rw [show (turned S up y z).bind (fun u => (pushed up z a w).bind (u.mul ·)) = none from
            PureElement.option_ext (by
              rw [PureElement.map_bind_mul, map_turned, map_pushed, if_neg hzy,
                if_pos (hl.symm.trans hz.symm), if_pos ⟨hzc, hz.symm, hr⟩]
              cases h3 : SlicePure.maxSwitch m c y.1.1 z.1.1 with
              | none => rfl
              | some p =>
                cases h4 : SlicePure.spreadMax m c z.1.1 w.1.1 a.toPure with
                | none => rfl
                | some q =>
                  refine SlicePure.maxSwitch_eq_none hc hx hwp (Or.inl h2) ?_ ?_
                  · unfold SlicePure.maxSwitch SlicePure.keep at h3
                    split_ifs at h3; cases h3; rfl
                  · unfold SlicePure.spreadMax SlicePure.keep at h4
                    split_ifs at h4; cases h4; rfl)]
          rfl
        · rw [pushed, if_neg fun hh => h2 ?_]
          · simp [ofOption]
          · have := count_mem_range z'
            rwa [← hh.2.2, ← hh.1] at this
    · rw [Finset.sum_eq_zero (f := fun z => ofOption (turned S up y z) *
        ofOption (pushed up z a w)) fun z' _ => ?_, zero_add]
      · by_cases h2 : countFrom a.right.1 c + 1 ≤ countFrom y.1.1 c ∧
            countFrom y.1.1 c ≤ countFrom a.right.1 (c - 1) + 1
        · obtain ⟨v, hv, hvc⟩ := exists_maxGen a.right hc hcm h2.1 h2.2
          have hvw : v ≠ w := fun h => e ((h ▸ hvc).symm)
          rw [hsum2 v hv hvc, ofOption_mul_ofOption,
            show (pushed up y a v).bind (fun u => (turned S up v w).bind (u.mul ·)) = none from
            PureElement.option_ext (by
              rw [PureElement.map_bind_mul, map_turned, map_pushed, if_neg hvw,
                if_pos ⟨hvc.symm, hl, hv.symm⟩, if_pos (hv.trans hr)]
              cases h3 : SlicePure.spreadMax m c y.1.1 v.1.1 a.toPure with
              | none => rfl
              | some p =>
                cases h4 : SlicePure.maxSwitch m c v.1.1 w.1.1 with
                | none => rfl
                | some q =>
                  refine SlicePure.maxSwitch_eq_none hc hx hwp (Or.inr h1) ?_ ?_
                  · unfold SlicePure.spreadMax SlicePure.keep at h3
                    split_ifs at h3; cases h3; rfl
                  · unfold SlicePure.maxSwitch SlicePure.keep at h4
                    split_ifs at h4; cases h4; rfl)]
          rfl
        · refine Finset.sum_eq_zero fun z' _ => ?_
          rw [pushed, if_neg fun hh => h2 ?_]
          · simp [ofOption]
          · have := count_mem_range z'
            rwa [← hh.2.2, ← hh.1] at this
      · rw [show pushed up z' a w = none from if_neg fun hh => h1 ?_]
        · simp [ofOption]
        · have := count_mem_range z'
          rwa [← hh.2.1, hh.1] at this

/-- The relation without input: the differential squares to zero. -/
theorem turned_sum (y w : MaxGen m k c) :
    differential (ofOption (turned S up y w)) +
      ∑ z : MaxGen m k c, ofOption (turned S up y z) * ofOption (turned S up z w) = 0 := by
  classical
  obtain ⟨hc, hcm⟩ := y.2.1
  have hnone : ∀ u v : MaxGen m k c, aboveMaximum u.1 u.2 ≠ aboveMaximum v.1 v.2 →
      turned S up u v = none := fun u v h => by
    rw [turned, if_neg fun (e : u = v) => h (e ▸ rfl), if_neg h]
  by_cases hab : aboveMaximum y.1 y.2 = aboveMaximum w.1 w.2
  swap
  · rw [hnone y w hab, Finset.sum_eq_zero fun z _ => ?_]
    · simp [ofOption]
    · by_cases h : aboveMaximum y.1 y.2 = aboveMaximum z.1 z.2
      · simp [hnone z w fun h' => hab (h.trans h'), ofOption]
      · simp [hnone y z h, ofOption]
  have hy := maxPair_aboveMaximum y.1 y.2
  have hb := count_mem_range y
  have hr := countFrom_eq_succ_add_ind (aboveMaximum y.1 y.2).1 (c - 1)
  rw [show c - 1 + 1 = c by omega] at hr
  have hr' : 0 ≤ ind (aboveMaximum y.1 y.2).1 (c - 1) ∧
      ind (aboveMaximum y.1 y.2).1 (c - 1) ≤ 1 := by
    unfold ind; split <;> norm_num
  have hgens : ∀ u v : MaxGen m k c, ∀ p ∈ turned S up u v, p.gens ⊆ {(maxEnds c up).1} := by
    intro u v p hp
    simp only [Option.mem_def, turned, PureElement.ofData] at hp
    split_ifs at hp <;> (cases hp; simp)
  rw [differential_ofOption _ _ (hgens y w), Finset.sum_singleton]
  simp only [ofOption_mul_ofOption]
  by_cases hyw : y = w
  · subst hyw
    -- a loop against switching back and forth
    have hloop : ((turned S up y y).bind (PureElement.deriv (maxEnds c up).1)).map
        PureElement.toPure = SlicePure.keep (m + 2)
          ⟨y.1.1, y.1.1, SlicePure.raise (c + 1) (SlicePure.raise c fun _ => 0), ∅⟩ := by
      rw [PureElement.map_bind_deriv, map_turned, if_pos rfl, SlicePure.deriv_maxLoop y.1.le]
      congr 2
      funext t
      unfold maxEnds SlicePure.raise
      cases up <;> simp +arith
    have hsq : (turned S up y y).bind (fun u => (turned S up y y).bind (u.mul ·)) = none := by
      cases h : turned S up y y with
      | none => rfl
      | some p =>
        have hp : p.gens = {(maxEnds c up).1} := by
          simp only [turned, if_true, PureElement.ofData] at h
          split_ifs at h
          cases h; rfl
        simp [PureElement.mul, hp]
    rcases eq_or_ne (ind (aboveMaximum y.1 y.2).1 (c - 1)) 0 with h0 | h0
    · rw [Finset.sum_eq_single y, hsq]
      · rw [show (turned S up y y).bind (PureElement.deriv (maxEnds c up).1) = none from
          PureElement.option_ext (hloop.trans
            (SlicePure.keep_eq_none_of_single hc hcm hy fun h => by simp [ind, h] at h0))]
        simp [ofOption]
      · intro z _ hne
        rw [hnone y z fun h => hne ?_]
        · simp [ofOption]
        · have := count_mem_range z
          rw [← h] at this
          exact maxGen_ext h.symm (by omega)
      · simp
    · obtain ⟨z, hz, hzc⟩ := exists_maxGen (aboveMaximum y.1 y.2) hc hcm
        (n := 2 * countFrom (aboveMaximum y.1 y.2).1 c + 3 - countFrom y.1.1 c)
        (by omega) (by omega)
      have hne : y ≠ z := fun h => by subst h; omega
      rw [Finset.sum_eq_add_of_mem y z (Finset.mem_univ _) (Finset.mem_univ _) hne, hsq]
      · rw [show (turned S up y z).bind (fun u => (turned S up z y).bind (u.mul ·)) =
            (turned S up y y).bind (PureElement.deriv (maxEnds c up).1) from
          PureElement.option_ext (by
            rw [hloop, PureElement.map_bind_mul, map_turned, map_turned, if_neg hne,
              if_pos hz.symm, if_neg hne.symm, if_pos hz]
            exact SlicePure.maxSwitch_mul hc hcm hy (hz ▸ maxPair_aboveMaximum z.1 z.2)
              (aboveMaximum y.1 y.2).le)]
        simp [ofOption, ZModModule.add_self]
      · intro v _ hv
        rw [hnone y v fun h => ?_]
        · simp [ofOption]
        · have := count_mem_range v
          rw [← h] at this
          by_cases hvc : countFrom v.1.1 c = countFrom y.1.1 c
          · exact hv.1 (maxGen_ext h.symm hvc)
          · exact hv.2 (maxGen_ext (h.symm.trans hz.symm) (by omega))
  · have hne : countFrom y.1.1 c ≠ countFrom w.1.1 c := fun h => hyw (maxGen_ext hab h)
    have hbw := count_mem_range w
    rw [← hab] at hbw
    rw [show (turned S up y w).bind (PureElement.deriv (maxEnds c up).1) = none by
      cases h : turned S up y w with
      | none => rfl
      | some p =>
        have hp : p.gens = ∅ := by
          simp only [turned, hyw, if_false, hab, if_true, PureElement.ofData] at h
          split_ifs at h
          cases h; rfl
        simp [PureElement.deriv, hp]]
    rw [Finset.sum_eq_add_of_mem y w (Finset.mem_univ _) (Finset.mem_univ _) hyw]
    · rw [show (turned S up y y).bind (fun u => (turned S up y w).bind (u.mul ·)) =
          (turned S up y w).bind (fun u => (turned S up w w).bind (u.mul ·)) from
        PureElement.option_ext (by
          rw [PureElement.map_bind_mul, PureElement.map_bind_mul, map_turned, map_turned,
            map_turned, if_pos rfl, if_pos rfl, if_neg hyw, if_pos hab]
          rw [SlicePure.maxLoop, SlicePure.maxSwitch, SlicePure.maxLoop,
            SlicePure.mul_keep (SlicePure.IsPure.loop y.1.le _ _)
              (SlicePure.IsPure.switch hc hcm hy (hab ▸ maxPair_aboveMaximum w.1 w.2)
                (aboveMaximum y.1 y.2).le) rfl (Finset.disjoint_empty_right _),
            SlicePure.mul_keep (SlicePure.IsPure.switch hc hcm hy
                (hab ▸ maxPair_aboveMaximum w.1 w.2) (aboveMaximum y.1 y.2).le)
              (SlicePure.IsPure.loop w.1.le _ _) rfl (Finset.disjoint_empty_left _)]
          simp [add_comm])]
      simp [ofOption, ZModModule.add_self]
    · intro v _ hv
      rw [hnone y v fun h => ?_]
      · simp [ofOption]
      · have := count_mem_range v
        rw [← h] at this
        by_cases hvc : countFrom v.1.1 c = countFrom y.1.1 c
        · exact hv.1 (maxGen_ext h.symm hvc)
        · exact hv.2 (maxGen_ext (h.symm.trans hab) (by omega))

/-- The bimodule of a maximum satisfies the structure equation. -/
theorem maximum_structure_eq (y : MaxGen m k c) (as : List (PureElement m k S))
    (w : MaxGen m k c) : (maximum m k S c up).relation y as w = 0 := by
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨d, r⟩⟩⟩
  · refine ((maximum m k S c up).relation_nil y w).trans ?_
    refine Eq.trans (congrArg₂ (· + ·) (congrArg differential (maximum_op_nil y w)) ?_)
      (turned_sum (S := S) (up := up) y w)
    exact Finset.sum_congr rfl fun z _ =>
      congrArg₂ (· * ·) (maximum_op_nil y z) (maximum_op_nil z w)
  · refine ((maximum m k S c up).relation_single y a w).trans ?_
    refine Eq.trans (congrArg₂ (· + ·) (?_ : _ = (0 : SliceAlgebra _ _ _)) ?_) (zero_add _ |>.trans
      ((Finset.sum_add_distrib).symm.trans (turned_pushed_sum (up := up) y a w)))
    · rw [maximum_op_single y a w, differential_pushed]
      refine Eq.trans (congrArg₂ (· + ·) rfl ?_) (ZModModule.add_self _)
      exact congrArg (fun f => extend f _) (funext fun b => maximum_op_single y b w)
    · exact congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun z _ => congrArg₂ (· * ·) (maximum_op_nil y z)
          (maximum_op_single z a w))
        (Finset.sum_congr rfl fun z _ => congrArg₂ (· * ·) (maximum_op_single y a z)
          (maximum_op_nil z w))
  · refine ((maximum m k S c up).relation_pair y a b w).trans ?_
    have h2 : ∀ u v p q, (maximum m k S c up).op u [p, q] v = 0 :=
      fun u v p q => maximum_op_long u v _ le_rfl
    have he : ∀ (f : PureElement m k S → PureElement m k S × PureElement m k S) v,
        extend (fun p => (maximum m k S c up).op y [(f p).1, (f p).2] w) v = 0 := fun f v => by
      induction v using SliceAlgebra.induction_linear with
      | zero => simp
      | add u v hu hv => simp [hu, hv]
      | single p r =>
        rw [map_smul, extend_basisElem]
        exact (congrArg (r • ·) (h2 y w _ _)).trans (smul_zero r)
    have h := pushed_mul_sum (up := up) y a b w
    refine Eq.trans (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
      ((congrArg differential (h2 y w a b)).trans (map_zero _))
      ((congrArg₂ (· + ·) (he (fun p => (p, b)) _) (he (fun p => (a, p)) _)).trans (zero_add _)))
      ((congrArg (fun f => extend f _) (funext fun u => maximum_op_single y u w)).trans h.symm))
      (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_eq_zero fun z _ => (congrArg _ (h2 z w a b)).trans (mul_zero _))
        (Finset.sum_congr rfl fun z _ => congrArg₂ (· * ·) (maximum_op_single y a z)
          (maximum_op_single z b w)))
        (Finset.sum_eq_zero fun z _ => (congrArg (· * _) (h2 y z a b)).trans (zero_mul _)))) ?_
    simp only [zero_add, add_zero]
    exact ZModModule.add_self _
  · exact (maximum m k S c up).relation_eq_zero_of_long 2
      (fun u as v h => maximum_op_long u v as h) y _ w (by simp) (by simp)

end BorderedKnot
