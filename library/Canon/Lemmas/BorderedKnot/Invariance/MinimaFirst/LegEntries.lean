/-
The elements of the dual basis at the legs of a minimum at the third point.
-/
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Values
import Canon.Lemmas.BorderedKnot.MinimumMoves

/-!
# The dual basis at the legs of a minimum at the third point

An element of degree one with equal weights, one or two, at the points `3` and `4` and none
elsewhere is fixed by its states: with weight one they differ by the interval next to the cup,
with weight two they are equal.  These elements, the one with a variable at both legs and those
that also move an interval at another point are realisable.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.MinimaFirst.IsLegEntry`: the elements with equal weights at the two legs.

## Main results

* `BorderedKnot.MinimaFirst.IsLegEntry.eq`: they are fixed by their states.
* `BorderedKnot.MinimaFirst.IsLegEntry.stop_eq`, `BorderedKnot.MinimaFirst.IsLegEntry.exchange`:
  their states.
* `BorderedKnot.MinimaFirst.exists_twoEntry`, `BorderedKnot.MinimaFirst.exists_oneEntry`,
  `BorderedKnot.MinimaFirst.exists_bothLegs`, `BorderedKnot.MinimaFirst.exists_shiftEntry`:
  the elements.
-/

namespace BorderedKnot.MinimaFirst

open SliceState SliceAlgebra Duality PureElement

variable {m k : ℕ} {S : Finset ℕ} {d u : ℕ}

/-- An element of degree one with weight `a` at either leg and none elsewhere. -/
structure IsLegEntry (a : ℕ) (ξ : DualBasis m k S) : Prop where
  maslov : ξ.elem.maslov = -1
  left_leg : ξ.elem.totalWeight 3 = a
  right_leg : ξ.elem.totalWeight 4 = a
  other : ∀ t, t ≠ 3 → t ≠ 4 → ξ.elem.totalWeight t = 0

/-- Of the two legs one is downward and one upward. -/
theorem exists_legs (h34 : 3 ∈ S ↔ 4 ∉ S) :
    ∃ d u, (d = 3 ∧ u = 4 ∨ d = 4 ∧ u = 3) ∧ d ∉ S ∧ u ∈ S := by
  by_cases h : 3 ∈ S
  · exact ⟨4, 3, Or.inr ⟨rfl, rfl⟩, h34.1 h, h⟩
  · exact ⟨3, 4, Or.inl ⟨rfl, rfl⟩, h, by by_contra h'; exact h (h34.2 h')⟩

/-- The counts of two states differ as those of their complements, turned round. -/
theorem count_diff_compl (x y : IdemState m k) (t : ℕ) :
    countFrom x.compl.1 t - countFrom y.compl.1 t = countFrom y.1 t - countFrom x.1 t := by
  rw [x.countFrom_compl, y.countFrom_compl]
  ring

/-- Membership in a complement. -/
theorem mem_compl {x : IdemState m k} {a : ℕ} : a ∈ x.compl.1 ↔ a ≤ m ∧ a ∉ x.1 := by
  simp [IdemState.compl]

/-- The exterior generators are at the downward leg, and there are as many as the weight less
one. -/
theorem IsLegEntry.gens_eq {a : ℕ} (ha : a = 1 ∨ a = 2) (hm : 4 ≤ m) {ξ : DualBasis m k S}
    (h : IsLegEntry a ξ) (hdu : d = 3 ∧ u = 4 ∨ d = 4 ∧ u = 3) (hd : d ∉ S) (hu : u ∈ S) :
    ξ.elem.gens = if a = 2 then {d} else ∅ := by
  have hsub : ξ.elem.gens ⊆ {d} := fun t ht => by
    obtain ⟨h1, -⟩ := Finset.mem_inter.1 (ξ.elem.gens_subset ht)
    obtain ⟨-, h2⟩ := Finset.mem_sdiff.1 h1
    have htw : ξ.elem.totalWeight t ≠ 0 := by simp [totalWeight, ht]
    rw [Finset.mem_singleton]
    by_contra hne
    by_cases h3 : t = u
    · exact h2 (h3 ▸ hu)
    · exact htw (h.other t (by omega) (by omega))
  have hm1 := h.maslov
  have hsum : ∑ t ∈ (Finset.Icc 1 m \ S) ∩ Finset.Icc 1 m, (ξ.elem.totalWeight t : ℤ) = a := by
    rw [Finset.sum_eq_single d]
    · rcases hdu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [h.left_leg]
      · rw [h.right_leg]
    · intro t ht hne
      obtain ⟨h1, -⟩ := Finset.mem_inter.1 ht
      obtain ⟨-, h2⟩ := Finset.mem_sdiff.1 h1
      have : t ≠ u := fun e => h2 (e ▸ hu)
      rw [h.other t (by omega) (by omega)]
      rfl
    · intro hn
      exact absurd (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩,
        hd⟩, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩) hn
  rw [PureElement.maslov, hsum] at hm1
  rcases Finset.subset_singleton_iff.1 hsub with e | e <;> rw [e] at hm1 ⊢ <;> simp at hm1 <;>
    rcases ha with rfl | rfl <;> simp_all

/-- A leg entry is fixed by its weight and its states. -/
theorem IsLegEntry.eq {a : ℕ} (ha : a = 1 ∨ a = 2) (hm : 4 ≤ m) (h34 : 3 ∈ S ↔ 4 ∉ S)
    {ξ η : DualBasis m k S} (h : IsLegEntry a ξ) (h' : IsLegEntry a η) (hs : ξ.start = η.start)
    (ht : ξ.stop = η.stop) : ξ = η := by
  obtain ⟨d, u, hdu, hd, hu⟩ := exists_legs h34
  refine DualBasis.ext (PureElement.ext ?_ ?_ (funext fun t => ?_) ?_)
  · rw [ξ.left_eq, η.left_eq, hs]
  · rw [ξ.right_eq, η.right_eq, ht]
  · have e : ξ.elem.totalWeight t = η.elem.totalWeight t := by
      by_cases h3 : t = 3
      · rw [h3, h.left_leg, h'.left_leg]
      by_cases h4 : t = 4
      · rw [h4, h.right_leg, h'.right_leg]
      rw [h.other t h3 h4, h'.other t h3 h4]
    simp only [totalWeight, h.gens_eq ha hm hdu hd hu, h'.gens_eq ha hm hdu hd hu] at e
    omega
  · rw [h.gens_eq ha hm hdu hd hu, h'.gens_eq ha hm hdu hd hu]

/-- The counts of the two states of an element are equal away from its weights. -/
theorem count_eq_of_weight {ξ : DualBasis m k S} {t : ℕ} (h : ξ.elem.totalWeight t = 0) :
    countFrom ξ.start.1 t = countFrom ξ.stop.1 t := by
  have e := ξ.elem.min_le t
  have h' : ξ.elem.weight t = 0 := by simp only [totalWeight] at h; omega
  rw [h', ξ.left_eq, ξ.right_eq, count_diff_compl, Nat.cast_zero, abs_nonpos_iff] at e
  omega

/-- An element with weight at most two at the legs, even there and zero elsewhere, joins a state
to itself. -/
theorem stop_eq_of_even {ξ : DualBasis m k S} (hev : Even (ξ.elem.totalWeight 3))
    (hev' : Even (ξ.elem.totalWeight 4))
    (h : ∀ t, t ≠ 3 → t ≠ 4 → ξ.elem.totalWeight t = 0) : ξ.stop = ξ.start := by
  have hpar : ∀ t, Even (ξ.elem.totalWeight t) →
      Even (countFrom ξ.start.1 t - countFrom ξ.stop.1 t) := fun t ht => by
    have e := ξ.elem.parity t
    rw [ξ.left_eq, ξ.right_eq, count_diff_compl] at e
    simp only [totalWeight] at ht
    rw [Int.even_iff] at e ⊢
    rw [Nat.even_iff] at ht
    split_ifs at ht <;> omega
  have h5 := count_eq_of_weight (h 5 (by omega) (by omega))
  have hb : ∀ (x : IdemState m k) a, ind x.1 a = 0 ∨ ind x.1 a = 1 := fun x a => by
    unfold ind; split_ifs <;> simp
  have a4 : countFrom ξ.start.1 4 = countFrom ξ.start.1 5 + ind ξ.start.1 4 :=
    countFrom_eq_succ_add_ind _ 4
  have b4 : countFrom ξ.stop.1 4 = countFrom ξ.stop.1 5 + ind ξ.stop.1 4 :=
    countFrom_eq_succ_add_ind _ 4
  have a3 : countFrom ξ.start.1 3 = countFrom ξ.start.1 4 + ind ξ.start.1 3 :=
    countFrom_eq_succ_add_ind _ 3
  have b3 : countFrom ξ.stop.1 3 = countFrom ξ.stop.1 4 + ind ξ.stop.1 3 :=
    countFrom_eq_succ_add_ind _ 3
  have e4 := hpar 4 hev'
  have e3 := hpar 3 hev
  rw [Int.even_iff] at e3 e4
  have c4 : countFrom ξ.start.1 4 = countFrom ξ.stop.1 4 := by
    rcases hb ξ.start 4 with p | p <;> rcases hb ξ.stop 4 with q | q <;> omega
  have c3 : countFrom ξ.start.1 3 = countFrom ξ.stop.1 3 := by
    rcases hb ξ.start 3 with p | p <;> rcases hb ξ.stop 3 with q | q <;> omega
  refine Subtype.ext (eq_of_countFrom_eq fun t => ?_)
  by_cases h3 : t = 3
  · rw [h3, c3]
  by_cases h4 : t = 4
  · rw [h4, c4]
  exact (count_eq_of_weight (h t h3 h4)).symm

/-- An element with weight one at either leg exchanges the intervals next to the cup. -/
theorem IsLegEntry.exchange {ξ : DualBasis m k S} (h : IsLegEntry 1 ξ) (h0 : 3 ∉ ξ.start.1)
    (h0' : 3 ∉ ξ.stop.1) :
    (2 ∈ ξ.start.1 ∧ 4 ∉ ξ.start.1 ∧ ξ.stop.1 = insert 4 (ξ.start.1.erase 2)) ∨
      (4 ∈ ξ.start.1 ∧ 2 ∉ ξ.start.1 ∧ ξ.stop.1 = insert 2 (ξ.start.1.erase 4)) := by
  have hpar : ∀ t, t = 3 ∨ t = 4 →
      ¬ countFrom ξ.start.1 t = countFrom ξ.stop.1 t := fun t ht e => by
    have e' := ξ.elem.parity t
    have hw : ξ.elem.totalWeight t = 1 := by
      rcases ht with rfl | rfl
      exacts [h.left_leg, h.right_leg]
    rw [ξ.left_eq, ξ.right_eq, count_diff_compl] at e'
    simp only [totalWeight] at hw
    rw [Int.even_iff] at e'
    split_ifs at hw <;> omega
  have c : ∀ t, t ≠ 3 → t ≠ 4 → countFrom ξ.start.1 t = countFrom ξ.stop.1 t := fun t h1 h2 =>
    count_eq_of_weight (h.other t h1 h2)
  have step : ∀ a, countFrom ξ.start.1 a = countFrom ξ.start.1 (a + 1) + ind ξ.start.1 a ∧
      countFrom ξ.stop.1 a = countFrom ξ.stop.1 (a + 1) + ind ξ.stop.1 a := fun a =>
    ⟨countFrom_eq_succ_add_ind _ a, countFrom_eq_succ_add_ind _ a⟩
  have a4 : countFrom ξ.start.1 4 = countFrom ξ.start.1 5 + ind ξ.start.1 4 := (step 4).1
  have b4 : countFrom ξ.stop.1 4 = countFrom ξ.stop.1 5 + ind ξ.stop.1 4 := (step 4).2
  have a3 : countFrom ξ.start.1 3 = countFrom ξ.start.1 4 + ind ξ.start.1 3 := (step 3).1
  have b3 : countFrom ξ.stop.1 3 = countFrom ξ.stop.1 4 + ind ξ.stop.1 3 := (step 3).2
  have a2 : countFrom ξ.start.1 2 = countFrom ξ.start.1 3 + ind ξ.start.1 2 := (step 2).1
  have b2 : countFrom ξ.stop.1 2 = countFrom ξ.stop.1 3 + ind ξ.stop.1 2 := (step 2).2
  have z3 : ind ξ.start.1 3 = 0 := if_neg h0
  have z3' : ind ξ.stop.1 3 = 0 := if_neg h0'
  have c5 := c 5 (by omega) (by omega)
  have c2 := c 2 (by omega) (by omega)
  have n4 := hpar 4 (Or.inr rfl)
  have hsame : ∀ a, a ≠ 2 → a ≠ 3 → a ≠ 4 → (a ∈ ξ.start.1 ↔ a ∈ ξ.stop.1) := fun a p q r => by
    obtain ⟨a1, b1⟩ := step a
    have e1 := c a q r
    have e2 := c (a + 1) (by omega) (by omega)
    have : ind ξ.start.1 a = ind ξ.stop.1 a := by omega
    by_cases hs : a ∈ ξ.start.1 <;> by_cases ht : a ∈ ξ.stop.1 <;>
      simp [ind, hs, ht] at this ⊢
  by_cases h4 : 4 ∈ ξ.start.1
  · right
    have i4 : ind ξ.start.1 4 = 1 := if_pos h4
    have j4 : 4 ∉ ξ.stop.1 := fun hh =>
      n4 (by rw [a4, b4, i4, show ind ξ.stop.1 4 = 1 from if_pos hh, c5])
    have j4' : ind ξ.stop.1 4 = 0 := if_neg j4
    have i2 : 2 ∉ ξ.start.1 ∧ 2 ∈ ξ.stop.1 := by
      simp only [ind] at a2 b2
      split_ifs at a2 b2 <;> first | omega | exact ⟨by assumption, by assumption⟩
    refine ⟨h4, i2.1, Finset.ext fun a => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_erase]
    rcases (show a = 2 ∨ a = 3 ∨ a = 4 ∨ (a ≠ 2 ∧ a ≠ 3 ∧ a ≠ 4) by omega) with
      rfl | rfl | rfl | ⟨p, q, r⟩
    · simp [i2.2]
    · simp [h0, h0']
    · simp [j4]
    · rw [hsame a p q r]; simp [p, r]
  · left
    have i4 : ind ξ.start.1 4 = 0 := if_neg h4
    have j4 : 4 ∈ ξ.stop.1 := by
      by_contra hh
      exact n4 (by rw [a4, b4, i4, show ind ξ.stop.1 4 = 0 from if_neg hh, c5])
    have j4' : ind ξ.stop.1 4 = 1 := if_pos j4
    have i2 : 2 ∈ ξ.start.1 ∧ 2 ∉ ξ.stop.1 := by
      simp only [ind] at a2 b2
      split_ifs at a2 b2 <;> first | omega | exact ⟨by assumption, by assumption⟩
    refine ⟨i2.1, h4, Finset.ext fun a => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_erase]
    rcases (show a = 2 ∨ a = 3 ∨ a = 4 ∨ (a ≠ 2 ∧ a ≠ 3 ∧ a ≠ 4) by omega) with
      rfl | rfl | rfl | ⟨p, q, r⟩
    · simp [i2.2]
    · simp [h0, h0']
    · simp [j4]
    · rw [hsame a p q r]; simp [p, r]

/-- With weight only at the upward points and the legs, nothing is stuck next to a free interval
at the cup. -/
theorem not_isStuck_legs {x : IdemState m k} (hm : 4 ≤ m) (hdu : d = 3 ∧ u = 4 ∨ d = 4 ∧ u = 3)
    (hx : 2 ∈ x.1 ∨ 4 ∈ x.1) {p : DualElement m k S} (hl : p.left = x.compl) (hu : 2 ≤ p.weight u)
    (hoff : ∀ t ∈ Finset.Icc 1 m \ S, t ≠ d → p.totalWeight t ≤ 1) (t : ℕ) : ¬ IsStuck p t := by
  intro hs
  obtain rfl : t = d := by
    by_contra hne
    have := hoff t hs.mem hne
    have := hs.two_le
    omega
  have hc : ∀ a, a = 2 ∨ a = 3 ∨ a = 4 → Connected m p.weight t a := fun a ha =>
    ⟨by omega, fun v h1 h2 => (show v = u by omega) ▸ hu,
      fun v h1 h2 => (show v = u by omega) ▸ hu⟩
  have key : ∀ a, a = 2 ∨ a = 4 → a ∉ x.1 := fun a ha hax => by
    have h := (hs.occupied a (hc a (by omega))).1
    rw [hl, x.ind_compl (by omega)] at h
    simp [ind, hax] at h
  rcases hx with h | h
  exacts [key 2 (Or.inl rfl) h, key 4 (Or.inr rfl) h]

/-- The complement of a state with the interval of the cup free is not killed by a variable at
one leg. -/
theorem not_vanishes_leg {x y : Finset ℕ} (hc : Close x y) (hx : 3 ∈ x ∩ y) {W : ℕ → ℕ}
    (hW : ∀ t, t ≠ u → W t ≤ 1) (hu : u = 3 ∨ u = 4) : ¬ Vanishes m x y W := by
  rintro (h | ⟨i, j, hij, -, hi, hj, hrun⟩)
  · exact h hc
  · have h1 : i + 1 = u := by
      by_contra hne
      have := (hrun (i + 1) (by omega) hij).2
      have := hW _ hne
      omega
    have h2 : j = u := by
      by_contra hne
      have := (hrun j hij le_rfl).2
      have := hW _ hne
      omega
    rcases hu with rfl | rfl
    · exact hj (h2 ▸ hx)
    · exact hi ((show i = 3 by omega) ▸ hx)

/-- The element with weight two at both legs and one exterior generator. -/
theorem exists_twoEntry (hm : 4 ≤ m) (h34 : 3 ∈ S ↔ 4 ∉ S) (x : IdemState m k) (h3 : 3 ∉ x.1)
    (hx : 2 ∈ x.1 ∨ 4 ∈ x.1) :
    ∃ ξ : DualBasis m k S, ξ.start = x ∧ ξ.stop = x ∧ IsLegEntry 2 ξ := by
  obtain ⟨d, u, hdu, hd, hu⟩ := exists_legs h34
  let p : DualElement m k S :=
    ⟨x.compl, x.compl, fun t => if t = u then 2 else 0, {d}, fun t => by simp; split_ifs <;> omega,
      fun t => by simp only [sub_self, sub_zero]; split_ifs <;> simp [even_two],
      fun t ht => if_neg (by omega),
      Finset.singleton_subset_iff.2 (by simp [hd]; omega),
      not_vanishes_leg (u := u) (Close.refl _) (Finset.mem_inter.2 ⟨mem_compl.2 ⟨by omega, h3⟩,
        mem_compl.2 ⟨by omega, h3⟩⟩) (fun t ht => by simp [ht]) (by omega)⟩
  have hp : ∀ t, p.totalWeight t = if t = 3 ∨ t = 4 then 2 else 0 := fun t => by
    simp only [totalWeight, p, Finset.mem_singleton]
    split_ifs <;> omega
  obtain ⟨ξ, h1, h2, h3'⟩ := exists_dualBasis (x := x) (y := x) (p := p) rfl rfl
    (not_isStuck_legs hm hdu hx rfl (by simp [p]) fun t ht hne => by
      have : t ≠ u := fun e => (Finset.mem_sdiff.1 ht).2 (e ▸ hu)
      rw [hp, if_neg (by omega)]
      omega)
  refine ⟨ξ, h1, h2, ⟨?_, ?_, ?_, fun t a b => ?_⟩⟩ <;> rw [h3']
  · rw [PureElement.maslov, Finset.sum_eq_single d]
    · rw [hp, if_pos (by omega)]
      rfl
    · intro t ht hne
      have : t ≠ u := fun e => (Finset.mem_sdiff.1 (Finset.mem_inter.1 ht).1).2 (e ▸ hu)
      rw [hp, if_neg (by omega)]
      rfl
    · intro hn
      exact absurd (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩,
        hd⟩, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩) hn
  · rw [hp, if_pos (Or.inl rfl)]
  · rw [hp, if_pos (Or.inr rfl)]
  · rw [hp, if_neg (by omega)]

/-- The element with weight one at both legs. -/
theorem exists_oneEntry (hm : 4 ≤ m) (h34 : 3 ∈ S ↔ 4 ∉ S) (x y : IdemState m k) (h3 : 3 ∉ x.1)
    (hxy : (2 ∈ x.1 ∧ 4 ∉ x.1 ∧ y.1 = insert 4 (x.1.erase 2)) ∨
      (4 ∈ x.1 ∧ 2 ∉ x.1 ∧ y.1 = insert 2 (x.1.erase 4))) :
    ∃ ξ : DualBasis m k S, ξ.start = x ∧ ξ.stop = y ∧ IsLegEntry 1 ξ := by
  obtain ⟨d, u, hdu, hd, hu⟩ := exists_legs h34
  -- the counts drop at the two legs in one direction
  suffices key : ∀ z z' : IdemState m k, 4 ∈ z'.1 → 4 ∉ z.1 → 3 ∉ z.1 →
      z'.1 = insert 4 (z.1.erase 2) → 2 ∈ z.1 →
      ∃ p : DualElement m k S, p.left = z.compl ∧ p.right = z'.compl ∧ p.gens = ∅ ∧
        ∀ t, p.weight t = if t = 3 ∨ t = 4 then 1 else 0 by
    obtain ⟨p, hl, hr, hg, hw⟩ : ∃ p : DualElement m k S, p.left = x.compl ∧ p.right = y.compl ∧
        p.gens = ∅ ∧ ∀ t, p.weight t = if t = 3 ∨ t = 4 then 1 else 0 := by
      rcases hxy with ⟨h2, h4, hy⟩ | ⟨h4, h2, hy⟩
      · exact key x y (by rw [hy]; simp) h4 h3 hy h2
      · obtain ⟨p, hl, hr, hg, hw⟩ := key y x h4 (by rw [hy]; simp) (by rw [hy]; simp [h3])
          (by rw [hy]; ext t; simp; grind) (by rw [hy]; simp)
        exact ⟨p.opposite, hr, hl, hg, hw⟩
    have hp : ∀ t, p.totalWeight t = if t = 3 ∨ t = 4 then 1 else 0 := fun t => by
      simp [totalWeight, hg, hw t]
    obtain ⟨ξ, h1, h2, h3'⟩ := exists_dualBasis (x := x) (y := y) hl hr fun t hs => by
      have := hs.two_le
      rw [hp] at this
      split_ifs at this <;> omega
    refine ⟨ξ, h1, h2, ⟨?_, ?_, ?_, fun t a b => ?_⟩⟩ <;> rw [h3']
    · rw [PureElement.maslov, Finset.sum_eq_single d]
      · rw [hp, if_pos (by omega), hg]
        rfl
      · intro t ht hne
        have : t ≠ u := fun e => (Finset.mem_sdiff.1 (Finset.mem_inter.1 ht).1).2 (e ▸ hu)
        rw [hp, if_neg (by omega)]
        rfl
      · intro hn
        exact absurd (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2
          ⟨by omega, by omega⟩, hd⟩, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩) hn
    · rw [hp, if_pos (Or.inl rfl)]
    · rw [hp, if_pos (Or.inr rfl)]
    · rw [hp, if_neg (by omega)]
  intro z z' h4' h4 h3z hz' h2z
  have hdiff : ∀ t, countFrom z.compl.1 t - countFrom z'.compl.1 t =
      if t = 3 ∨ t = 4 then 1 else 0 := fun t => by
    have e := countFrom_move h2z h4 t
    rw [← hz'] at e
    rw [count_diff_compl]
    split_ifs at e ⊢ <;> omega
  refine ⟨⟨z.compl, z'.compl, fun t => if t = 3 ∨ t = 4 then 1 else 0, ∅, fun t => ?_, fun t => ?_,
    fun t ht => if_neg (by omega), Finset.empty_subset _, ?_⟩, rfl, rfl, rfl, fun _ => rfl⟩
  · rw [hdiff]; split_ifs <;> simp
  · rw [hdiff]; split_ifs <;> simp
  · rintro (hc | ⟨i, j, hij, -, -, -, hrun⟩)
    · refine hc fun a => ⟨?_, ?_⟩
      · have := hdiff a
        have := countFrom_eq_succ_add_ind z.compl.1 a
        have hb : 0 ≤ ind z.compl.1 a := by unfold ind; split_ifs <;> omega
        by_cases ha : a = 3 ∨ a = 4
        · have : ind z.compl.1 a = 1 := if_pos (mem_compl.2 ⟨by omega, by
            rcases ha with rfl | rfl <;> assumption⟩)
          rw [if_pos ha] at *
          omega
        · rw [if_neg ha] at *
          omega
      · have := hdiff (a + 1)
        have := countFrom_eq_succ_add_ind z.compl.1 a
        have hb : 0 ≤ ind z.compl.1 a := by unfold ind; split_ifs <;> omega
        split_ifs at * <;> omega
    · have := (hrun j hij le_rfl).2
      beta_reduce at this
      split_ifs at this <;> omega

/-- The element with a variable at both legs. -/
theorem exists_bothLegs (hm : 4 ≤ m) (h34 : 3 ∈ S ↔ 4 ∉ S) (x : IdemState m k) (h3 : 3 ∉ x.1)
    (hx : 2 ∈ x.1 ∧ 4 ∉ x.1 ∨ 4 ∈ x.1 ∧ 2 ∉ x.1) :
    ∃ ξ : DualBasis m k S, ξ.start = x ∧ ξ.stop = x ∧ ξ.elem.gens = ∅ ∧
      ∀ t, ξ.elem.weight t = if t = 3 ∨ t = 4 then 2 else 0 := by
  obtain ⟨d, u, hdu, hd, hu⟩ := exists_legs h34
  let p : DualElement m k S :=
    ⟨x.compl, x.compl, fun t => if t = 3 ∨ t = 4 then 2 else 0, ∅,
      fun t => by simp; split_ifs <;> omega,
      fun t => by simp only [sub_self, sub_zero]; split_ifs <;> simp [even_two],
      fun t ht => if_neg (by omega), Finset.empty_subset _, by
        have h3c : 3 ∈ x.compl.1 := mem_compl.2 ⟨by omega, h3⟩
        rintro (h | ⟨i, j, hij, -, hi, hj, hrun⟩)
        · exact h (Close.refl _)
        · have hi' : i + 1 = 3 ∨ i + 1 = 4 := by
            by_contra hne
            have := (hrun (i + 1) (by omega) hij).2
            beta_reduce at this
            rw [if_neg hne] at this
            omega
          have hj' : j = 3 ∨ j = 4 := by
            by_contra hne
            have := (hrun j hij le_rfl).2
            beta_reduce at this
            rw [if_neg hne] at this
            omega
          simp only [Finset.inter_self] at hi hj
          have i2 : i = 2 := by
            rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl
            exacts [rfl, absurd h3c hi]
          have j4 : j = 4 := by
            rcases hj' with rfl | rfl
            exacts [absurd h3c hj, rfl]
          subst i2 j4
          rcases hx with ⟨-, h4⟩ | ⟨-, h2⟩
          exacts [hj (mem_compl.2 ⟨hm, h4⟩), hi (mem_compl.2 ⟨by omega, h2⟩)]⟩
  obtain ⟨ξ, h1, h2, h3'⟩ := exists_dualBasis (x := x) (y := x) (p := p) rfl rfl
    (not_isStuck_legs hm hdu (hx.imp And.left And.left) rfl
      (by show 2 ≤ if u = 3 ∨ u = 4 then 2 else 0; rw [if_pos (by omega)])
      fun t ht hne => by
        have : t ≠ u := fun e => (Finset.mem_sdiff.1 ht).2 (e ▸ hu)
        simp only [totalWeight, p, Finset.notMem_empty, if_false, add_zero]
        rw [if_neg (by omega)]
        omega)
  exact ⟨ξ, h1, h2, by rw [h3'], fun t => by rw [h3']⟩

/-- The element of weight two at both legs with a move at another point. -/
theorem exists_shiftEntry (hm : 4 ≤ m) (h34 : 3 ∈ S ↔ 4 ∉ S) {x y : IdemState m k}
    (h3 : 3 ∉ x.1) (h3' : 3 ∉ y.1) (hx : 2 ∈ x.1 ∨ 4 ∈ x.1) {t : ℕ} (ht : t ∈ Finset.Icc 1 m)
    (h3t : t ≠ 3) (h4t : t ≠ 4) {e : DualElement m k S} (hel : e.left = x.compl)
    (her : e.right = y.compl) (he : IsMove t e) :
    ∃ ξ f : DualBasis m k S, ξ.start = x ∧ ξ.stop = y ∧ f.start = x ∧ f.stop = y ∧ f.elem = e ∧
      (∀ v, ξ.elem.totalWeight v = if v = 3 ∨ v = 4 then 2 else if v = t then 1 else 0) ∧
      ∀ d, d ∉ S → (d = 3 ∨ d = 4) → ξ.elem.gens = {d} := by
  obtain ⟨d, u, hdu, hd, hu⟩ := exists_legs h34
  have htw := Finset.mem_Icc.1 ht
  let p : DualElement m k S :=
    ⟨x.compl, y.compl, fun v => if v = u then 2 else e.weight v, {d}, fun v => ?_, fun v => ?_,
      fun v hv => by rw [if_neg (by omega)]; exact e.support v hv,
      Finset.singleton_subset_iff.2 (by simp [hd]; omega), ?_⟩
  rotate_left
  · have h := e.min_le v
    rw [hel, her] at h
    split_ifs with hv
    · have h0 := he.1 v
      rw [if_neg (by omega)] at h0
      rw [h0] at h
      push_cast at h ⊢
      omega
    · exact h
  · have h := e.parity v
    rw [hel, her] at h
    split_ifs with hv
    · have h0 := he.1 v
      rw [if_neg (by omega)] at h0
      rw [h0] at h
      rw [Int.even_iff] at h ⊢
      push_cast at h ⊢
      omega
    · exact h
  · refine not_vanishes_leg (u := u) ?_ ?_ (fun v hv => ?_) (by omega)
    · have h := e.not_vanishes
      rw [hel, her] at h
      exact not_not.1 fun hc => h (Or.inl hc)
    · exact Finset.mem_inter.2 ⟨mem_compl.2 ⟨by omega, h3⟩, mem_compl.2 ⟨by omega, h3'⟩⟩
    · rw [if_neg hv, he.1]
      split_ifs <;> omega
  have hp : ∀ v, p.totalWeight v = if v = 3 ∨ v = 4 then 2 else if v = t then 1 else 0 :=
    fun v => by
      simp only [totalWeight, p, Finset.mem_singleton, he.1]
      split_ifs <;> omega
  obtain ⟨ξ, h1, h2, h3e⟩ := exists_dualBasis (x := x) (y := y) (p := p) rfl rfl
    (not_isStuck_legs hm hdu hx rfl (by simp [p]) fun v hv hne => by
      have : v ≠ u := fun e => (Finset.mem_sdiff.1 hv).2 (e ▸ hu)
      rw [hp, if_neg (by omega)]
      split_ifs <;> omega)
  obtain ⟨f, hf1, hf2, hf3⟩ := exists_dualBasis (x := x) (y := y) (p := e) hel her fun v hs => by
    have := hs.two_le
    rw [he.totalWeight] at this
    split_ifs at this <;> omega
  refine ⟨ξ, f, h1, h2, hf1, hf2, hf3, fun v => by rw [h3e]; exact hp v, fun d' hd' hd'' => ?_⟩
  rw [h3e]
  show ({d} : Finset ℕ) = {d'}
  rw [Finset.singleton_inj]
  by_contra hne
  exact hd' ((show u = d' by omega) ▸ hu)

end BorderedKnot.MinimaFirst
