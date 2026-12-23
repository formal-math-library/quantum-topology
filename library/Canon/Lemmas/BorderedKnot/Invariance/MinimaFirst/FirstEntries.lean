/-
The elements of the dual basis at the first two points below two minima.
-/
import Canon.Lemmas.BorderedKnot.Duality.Realisable
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.LegEntries
import Canon.Lemmas.BorderedKnot.Invariance.MinimaFirst.Weights

/-!
# The dual basis at the first two points

An element of degree one with equal weights, one or two, at the points `1` and `2` and none
elsewhere is fixed by its states.  Elements without weight two somewhere have no exterior
generators, and such an element with the weight two added at the first two points is realisable.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.MinimaFirst.IsFirstEntry`: the elements with equal weights at the two points.

## Main results

* `BorderedKnot.MinimaFirst.IsFirstEntry.eq`: they are fixed by their states.
* `BorderedKnot.MinimaFirst.exists_withFirstTwo`, `BorderedKnot.MinimaFirst.exists_firstTwo`,
  `BorderedKnot.MinimaFirst.exists_firstOne`, `BorderedKnot.MinimaFirst.exists_bothFirst`: the
  elements.
-/

namespace BorderedKnot.MinimaFirst

open SliceState SliceAlgebra Duality PureElement

variable {m k : ℕ} {S : Finset ℕ} {d u : ℕ}

/-- An element of degree one with weight `a` at each of the first two points and none
elsewhere. -/
structure IsFirstEntry (a : ℕ) (ξ : DualBasis m k S) : Prop where
  maslov : ξ.elem.maslov = -1
  first : ξ.elem.totalWeight 1 = a
  second : ξ.elem.totalWeight 2 = a
  other : ∀ t, t ≠ 1 → t ≠ 2 → ξ.elem.totalWeight t = 0

/-- Of the first two points one is downward and one upward. -/
theorem exists_firstPoints (h12 : 1 ∈ S ↔ 2 ∉ S) :
    ∃ d u, (d = 1 ∧ u = 2 ∨ d = 2 ∧ u = 1) ∧ d ∉ S ∧ u ∈ S := by
  by_cases h : 1 ∈ S
  · exact ⟨2, 1, Or.inr ⟨rfl, rfl⟩, h12.1 h, h⟩
  · exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩, h, by by_contra h'; exact h (h12.2 h')⟩

/-- Without weight two there are no exterior generators. -/
theorem gens_eq_empty_of_le_one {p : PureElement m k S} (h : ∀ t, p.totalWeight t ≤ 1) :
    p.gens = ∅ :=
  Finset.eq_empty_of_forall_notMem fun t ht => by
    have := h t
    simp only [totalWeight, if_pos ht] at this
    omega

/-- An element of the dual basis is fixed by its states, exterior generators and weights. -/
theorem dualBasis_eq {ξ η : DualBasis m k S} (hs : ξ.start = η.start) (ht : ξ.stop = η.stop)
    (hg : ξ.elem.gens = η.elem.gens) (hw : ∀ t, ξ.elem.totalWeight t = η.elem.totalWeight t) :
    ξ = η := by
  refine DualBasis.ext (PureElement.ext ?_ ?_ (funext fun t => ?_) hg)
  · rw [ξ.left_eq, η.left_eq, hs]
  · rw [ξ.right_eq, η.right_eq, ht]
  · have := hw t
    simp only [totalWeight, hg] at this
    omega

/-- An exterior generator is at the downward one of the two points, and there is one exactly for
weight two. -/
theorem IsFirstEntry.gens_eq {a : ℕ} (ha : a = 1 ∨ a = 2) (hm : 2 ≤ m) {ξ : DualBasis m k S}
    (h : IsFirstEntry a ξ) (hdu : d = 1 ∧ u = 2 ∨ d = 2 ∧ u = 1) (hd : d ∉ S) (hu : u ∈ S) :
    ξ.elem.gens = if a = 2 then {d} else ∅ := by
  have hoff : ∀ t, t ≠ d → t ≠ u → ξ.elem.totalWeight t = 0 := fun t p q =>
    h.other t (by omega) (by omega)
  have hda : ξ.elem.totalWeight d = a := by
    rcases hdu with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [h.first, h.second]
  have hsub : ξ.elem.gens ⊆ {d} := fun t ht => by
    obtain ⟨h1, -⟩ := Finset.mem_inter.1 (ξ.elem.gens_subset ht)
    obtain ⟨-, h2⟩ := Finset.mem_sdiff.1 h1
    rw [Finset.mem_singleton]
    by_contra hne
    have := hoff t hne fun e => h2 (e ▸ hu)
    simp [totalWeight, ht] at this
  have hsum := ξ.elem.neg_maslov_eq
  rw [h.maslov, Finset.sum_eq_single d] at hsum
  rotate_left
  · intro t ht hne
    have : t ≠ u := fun e => (Finset.mem_sdiff.1 (Finset.mem_inter.1 ht).1).2 (e ▸ hu)
    rw [hoff t hne this, if_neg fun e => hne (Finset.mem_singleton.1 (hsub e))]
    rfl
  · intro hn
    exact absurd (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩,
      hd⟩, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩) hn
  rw [hda] at hsum
  rcases Finset.subset_singleton_iff.1 hsub with e | e <;> rw [e] at hsum ⊢ <;> simp at hsum <;>
    rcases ha with rfl | rfl <;> simp_all

/-- Such an entry is fixed by its weight and its states. -/
theorem IsFirstEntry.eq {a : ℕ} (ha : a = 1 ∨ a = 2) (hm : 2 ≤ m) (h12 : 1 ∈ S ↔ 2 ∉ S)
    {ξ η : DualBasis m k S} (h : IsFirstEntry a ξ) (h' : IsFirstEntry a η)
    (hs : ξ.start = η.start) (ht : ξ.stop = η.stop) : ξ = η := by
  obtain ⟨d, u, hdu, hd, hu⟩ := exists_firstPoints h12
  refine dualBasis_eq hs ht ((h.gens_eq ha hm hdu hd hu).trans (h'.gens_eq ha hm hdu hd hu).symm)
    fun t => ?_
  by_cases h1 : t = 1
  · rw [h1, h.first, h'.first]
  by_cases h2 : t = 2
  · rw [h2, h.second, h'.second]
  rw [h.other t h1 h2, h'.other t h1 h2]

/-- An element with weight two at both points and none elsewhere joins a state to itself. -/
theorem IsFirstEntry.stop_eq {ξ : DualBasis m k S} (h : IsFirstEntry 2 ξ) :
    ξ.stop = ξ.start := by
  have c : ∀ t, t ≠ 1 → t ≠ 2 → countFrom ξ.start.1 t = countFrom ξ.stop.1 t := fun t h1 h2 =>
    count_eq_of_weight (h.other t h1 h2)
  have par : ∀ t, t = 1 ∨ t = 2 →
      (countFrom ξ.start.1 t - countFrom ξ.stop.1 t) % 2 = 0 := fun t ht => by
    have e := ξ.elem.parity t
    have hw : ξ.elem.totalWeight t = 2 := by
      rcases ht with rfl | rfl
      exacts [h.first, h.second]
    rw [ξ.left_eq, ξ.right_eq, count_diff_compl, Int.even_iff] at e
    simp only [totalWeight] at hw
    split_ifs at hw <;> omega
  have hb : ∀ (x : IdemState m k) a, ind x.1 a = 0 ∨ ind x.1 a = 1 := fun x a => by
    unfold ind; split_ifs <;> simp
  have a2 : countFrom ξ.start.1 2 = countFrom ξ.start.1 3 + ind ξ.start.1 2 :=
    countFrom_eq_succ_add_ind _ 2
  have b2 : countFrom ξ.stop.1 2 = countFrom ξ.stop.1 3 + ind ξ.stop.1 2 :=
    countFrom_eq_succ_add_ind _ 2
  have a1 : countFrom ξ.start.1 1 = countFrom ξ.start.1 2 + ind ξ.start.1 1 :=
    countFrom_eq_succ_add_ind _ 1
  have b1 : countFrom ξ.stop.1 1 = countFrom ξ.stop.1 2 + ind ξ.stop.1 1 :=
    countFrom_eq_succ_add_ind _ 1
  have c3 := c 3 (by omega) (by omega)
  have p1 := par 1 (Or.inl rfl)
  have p2 := par 2 (Or.inr rfl)
  have := hb ξ.start 1
  have := hb ξ.stop 1
  have := hb ξ.start 2
  have := hb ξ.stop 2
  refine (Subtype.ext (eq_of_countFrom_eq fun t => ?_)).symm
  rcases (show t = 1 ∨ t = 2 ∨ (t ≠ 1 ∧ t ≠ 2) by omega) with rfl | rfl | ⟨p, q⟩
  exacts [by omega, by omega, c t p q]

/-- An element with weight one at either point exchanges the intervals `0` and `2`. -/
theorem IsFirstEntry.exchange {ξ : DualBasis m k S} (h : IsFirstEntry 1 ξ) (h1 : 1 ∉ ξ.start.1)
    (h1' : 1 ∉ ξ.stop.1) :
    (0 ∈ ξ.start.1 ∧ 2 ∉ ξ.start.1 ∧ ξ.stop.1 = insert 2 (ξ.start.1.erase 0)) ∨
      (2 ∈ ξ.start.1 ∧ 0 ∉ ξ.start.1 ∧ ξ.stop.1 = insert 0 (ξ.start.1.erase 2)) := by
  have par : ∀ t, t = 1 ∨ t = 2 →
      countFrom ξ.start.1 t ≠ countFrom ξ.stop.1 t := fun t ht e => by
    have e' := ξ.elem.parity t
    have hw : ξ.elem.totalWeight t = 1 := by
      rcases ht with rfl | rfl
      exacts [h.first, h.second]
    rw [ξ.left_eq, ξ.right_eq, count_diff_compl, Int.even_iff] at e'
    simp only [totalWeight] at hw
    split_ifs at hw <;> omega
  have c : ∀ t, t ≠ 1 → t ≠ 2 → countFrom ξ.start.1 t = countFrom ξ.stop.1 t := fun t p q =>
    count_eq_of_weight (h.other t p q)
  have step := fun (x : IdemState m k) a => countFrom_eq_succ_add_ind x.1 a
  have hsame : ∀ a, 2 < a → (a ∈ ξ.start.1 ↔ a ∈ ξ.stop.1) := fun a ha => by
    have e1 := c a (by omega) (by omega)
    have e2 := c (a + 1) (by omega) (by omega)
    have : ind ξ.start.1 a = ind ξ.stop.1 a := by
      have := step ξ.start a
      have := step ξ.stop a
      omega
    by_cases hs : a ∈ ξ.start.1 <;> by_cases ht : a ∈ ξ.stop.1 <;> simp [ind, hs, ht] at this ⊢
  have i0 : ∀ x : IdemState m k, countFrom x.1 0 = countFrom x.1 1 + ind x.1 0 :=
    fun x => step x 0
  have i2 : ∀ x : IdemState m k, countFrom x.1 2 = countFrom x.1 3 + ind x.1 2 :=
    fun x => step x 2
  have c3 := c 3 (by omega) (by omega)
  have c0 := c 0 (by omega) (by omega)
  have n1 := par 1 (Or.inl rfl)
  have n2 := par 2 (Or.inr rfl)
  have := i0 ξ.start
  have := i0 ξ.stop
  have := i2 ξ.start
  have := i2 ξ.stop
  have j : countFrom ξ.start.1 1 = countFrom ξ.start.1 2 ∧
      countFrom ξ.stop.1 1 = countFrom ξ.stop.1 2 := by
    have := step ξ.start 1
    have := step ξ.stop 1
    simp [ind, h1, h1'] at *
    omega
  have hb : ∀ (x : IdemState m k) a, ind x.1 a = 0 ∨ ind x.1 a = 1 := fun x a => by
    unfold ind; split_ifs <;> simp
  have := hb ξ.start 0
  have := hb ξ.stop 0
  have := hb ξ.start 2
  have := hb ξ.stop 2
  obtain ⟨hone, hs0, hs2⟩ : ind ξ.start.1 0 + ind ξ.start.1 2 = 1 ∧
      ind ξ.stop.1 0 = ind ξ.start.1 2 ∧ ind ξ.stop.1 2 = ind ξ.start.1 0 := by omega
  have hmem : ∀ (x : IdemState m k) a, a ∈ x.1 ↔ ind x.1 a = 1 := fun x a => by
    simp [ind]
  have hzero : ∀ (x : IdemState m k) a, a ∉ x.1 ↔ ind x.1 a = 0 := fun x a => by
    simp [ind]
  rcases hb ξ.start 0 with a0 | a0
  · have a2 : ind ξ.start.1 2 = 1 := by omega
    refine Or.inr ⟨(hmem _ _).2 a2, (hzero _ _).2 a0, Finset.ext fun a => ?_⟩
    have b0 := (hmem ξ.stop 0).2 (hs0.trans a2)
    have b2 := (hzero ξ.stop 2).2 (hs2.trans a0)
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ 2 < a by omega) with rfl | rfl | rfl | ha
    · simp [b0]
    · simp [h1, h1']
    · simp [b2]
    · simp [hsame a ha, show a ≠ 0 by omega, show a ≠ 2 by omega]
  · have a2 : ind ξ.start.1 2 = 0 := by omega
    refine Or.inl ⟨(hmem _ _).2 a0, (hzero _ _).2 a2, Finset.ext fun a => ?_⟩
    have b0 := (hzero ξ.stop 0).2 (hs0.trans a2)
    have b2 := (hmem ξ.stop 2).2 (hs2.trans a0)
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ 2 < a by omega) with rfl | rfl | rfl | ha
    · simp [b0]
    · simp [h1, h1']
    · simp [b2]
    · simp [hsame a ha, show a ≠ 0 by omega, show a ≠ 2 by omega]

/-- With weight two only at the first two points nothing is stuck next to an occupied interval
`0` or `2`. -/
theorem not_isStuck_first {x : IdemState m k} (hm : 2 ≤ m)
    (hdu : d = 1 ∧ u = 2 ∨ d = 2 ∧ u = 1) (hx : 0 ∈ x.1 ∨ 2 ∈ x.1) {p : DualElement m k S}
    (hl : p.left = x.compl) (hu : 2 ≤ p.weight u)
    (hoff : ∀ t ∈ Finset.Icc 1 m \ S, t ≠ d → p.totalWeight t ≤ 1) (t : ℕ) : ¬ IsStuck p t := by
  intro hs
  obtain rfl : t = d := by
    by_contra hne
    have := hoff t hs.mem hne
    have := hs.two_le
    omega
  have hc : ∀ a, a = 0 ∨ a = 2 → Connected m p.weight t a := fun a ha =>
    ⟨by omega, fun v h1 h2 => (show v = u by omega) ▸ hu,
      fun v h1 h2 => (show v = u by omega) ▸ hu⟩
  have key : ∀ a, a = 0 ∨ a = 2 → a ∉ x.1 := fun a ha hax => by
    have h := (hs.occupied a (hc a ha)).1
    rw [hl, x.ind_compl (by omega)] at h
    simp [ind, hax] at h
  rcases hx with h | h
  exacts [key 0 (Or.inl rfl) h, key 2 (Or.inr rfl) h]

/-- Weight two at the first two points is added to an element without weight two. -/
theorem exists_withFirstTwo (hm : 2 ≤ m) (hdu : d = 1 ∧ u = 2 ∨ d = 2 ∧ u = 1) (hd : d ∉ S)
    (hu : u ∈ S) {x y : IdemState m k} (hx1 : 1 ∉ x.1) (hy1 : 1 ∉ y.1) (hx : 0 ∈ x.1 ∨ 2 ∈ x.1)
    {e : DualElement m k S} (hel : e.left = x.compl) (her : e.right = y.compl)
    (hthin : ∀ t, e.totalWeight t ≤ 1) (he1 : e.totalWeight 1 = 0) (he2 : e.totalWeight 2 = 0) :
    ∃ ξ : DualBasis m k S, ξ.start = x ∧ ξ.stop = y ∧ ξ.elem.gens = {d} ∧
      ∀ t, ξ.elem.totalWeight t = if t = 1 ∨ t = 2 then 2 else e.totalWeight t := by
  have hg := gens_eq_empty_of_le_one hthin
  have hw : ∀ t, e.totalWeight t = e.weight t := fun t => by simp [totalWeight, hg]
  rw [hw] at he1 he2
  let p : DualElement m k S :=
    ⟨x.compl, y.compl, fun v => if v = u then 2 else e.weight v, {d}, fun v => ?_, fun v => ?_,
      fun v hv => by rw [if_neg (by omega)]; exact e.support v hv,
      Finset.singleton_subset_iff.2 (by simp [hd]; omega), ?_⟩
  rotate_left
  · have h := e.min_le v
    rw [hel, her] at h
    split_ifs with hv
    · have h0 : e.weight v = 0 := by rcases hdu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> subst hv <;> assumption
      rw [h0] at h
      push_cast at h ⊢
      omega
    · exact h
  · have h := e.parity v
    rw [hel, her] at h
    split_ifs with hv
    · have h0 : e.weight v = 0 := by rcases hdu with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> subst hv <;> assumption
      rw [h0] at h
      rw [Int.even_iff] at h ⊢
      push_cast at h ⊢
      omega
    · exact h
  · have hne := e.not_vanishes
    rw [hel, her] at hne
    rintro (h | ⟨i, j, hij, -, hi, hj, hrun⟩)
    · exact hne (Or.inl h)
    have hone : 1 ∈ x.compl.1 ∩ y.compl.1 :=
      Finset.mem_inter.2 ⟨mem_compl.2 ⟨by omega, hx1⟩, mem_compl.2 ⟨by omega, hy1⟩⟩
    have at_u : ∀ t, i < t → t ≤ j → t = u := fun t h1 h2 => by
      by_contra hne'
      have := (hrun t h1 h2).2
      beta_reduce at this
      rw [if_neg hne'] at this
      have := hthin t
      rw [hw] at this
      omega
    have h1 := at_u (i + 1) (by omega) hij
    have h2 := at_u j hij le_rfl
    rcases hdu with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hi ((show i = 1 by omega) ▸ hone)
    · exact hj (h2 ▸ hone)
  have hp : ∀ t, p.totalWeight t = if t = 1 ∨ t = 2 then 2 else e.totalWeight t := fun t => by
    rw [hw]
    simp only [totalWeight, p, Finset.mem_singleton]
    by_cases hd' : t = d
    · subst hd'
      rcases hdu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [he1, he2]
    · rw [if_neg hd']
      split_ifs <;> omega
  obtain ⟨ξ, h1, h2, h3⟩ := exists_dualBasis (x := x) (y := y) (p := p) rfl rfl
    (not_isStuck_first hm hdu hx rfl (by simp [p]) fun v hv hne => by
      have : v ≠ u := fun e => (Finset.mem_sdiff.1 hv).2 (e ▸ hu)
      rw [hp, if_neg (by omega)]
      exact hthin v)
  exact ⟨ξ, h1, h2, by rw [h3], fun t => by rw [h3]; exact hp t⟩

/-- The element with weight two at both points and one exterior generator. -/
theorem exists_firstTwo (hm : 2 ≤ m) (h12 : 1 ∈ S ↔ 2 ∉ S) (x : IdemState m k) (h1 : 1 ∉ x.1)
    (hx : 0 ∈ x.1 ∨ 2 ∈ x.1) :
    ∃ ξ : DualBasis m k S, ξ.start = x ∧ ξ.stop = x ∧ IsFirstEntry 2 ξ := by
  obtain ⟨d, u, hdu, hd, hu⟩ := exists_firstPoints h12
  obtain ⟨ξ, hs, ht, hg, hw⟩ := exists_withFirstTwo hm hdu hd hu h1 h1 hx
    (e := PureElement.idem x.compl) rfl rfl (fun t => by rw [(idem_gradings _).2.2]; omega)
    ((idem_gradings _).2.2 1) ((idem_gradings _).2.2 2)
  simp only [(idem_gradings _).2.2] at hw
  refine ⟨ξ, hs, ht, ?_, ?_, ?_, fun t a b => ?_⟩
  · have hsum := ξ.elem.neg_maslov_eq
    rw [hg, Finset.sum_eq_single d] at hsum
    · simp [hw, show d = 1 ∨ d = 2 by omega] at hsum
      omega
    · intro t ht' hne
      have : t ≠ u := fun e => (Finset.mem_sdiff.1 (Finset.mem_inter.1 ht').1).2 (e ▸ hu)
      rw [hw, if_neg (by omega), if_neg (by simpa using hne)]
      rfl
    · intro hn
      exact absurd (Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2
        ⟨by omega, by omega⟩, hd⟩, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩) hn
  · rw [hw, if_pos (Or.inl rfl)]
  · rw [hw, if_pos (Or.inr rfl)]
  · rw [hw, if_neg (by omega)]

/-- The element with weight one at both points. -/
theorem exists_firstOne (hm : 2 ≤ m) (h12 : 1 ∈ S ↔ 2 ∉ S) (x y : IdemState m k) (h1 : 1 ∉ x.1)
    (hxy : (0 ∈ x.1 ∧ 2 ∉ x.1 ∧ y.1 = insert 2 (x.1.erase 0)) ∨
      (2 ∈ x.1 ∧ 0 ∉ x.1 ∧ y.1 = insert 0 (x.1.erase 2))) :
    ∃ ξ : DualBasis m k S, ξ.start = x ∧ ξ.stop = y ∧ IsFirstEntry 1 ξ := by
  -- the counts drop at the two points in one direction
  suffices key : ∀ z z' : IdemState m k, 0 ∈ z.1 → 2 ∉ z.1 → 1 ∉ z.1 →
      z'.1 = insert 2 (z.1.erase 0) →
      ∃ p : DualElement m k S, p.left = z.compl ∧ p.right = z'.compl ∧ p.gens = ∅ ∧
        ∀ t, p.weight t = if t = 1 ∨ t = 2 then 1 else 0 by
    obtain ⟨p, hl, hr, hg, hw⟩ : ∃ p : DualElement m k S, p.left = x.compl ∧ p.right = y.compl ∧
        p.gens = ∅ ∧ ∀ t, p.weight t = if t = 1 ∨ t = 2 then 1 else 0 := by
      rcases hxy with ⟨h0, h2, hy⟩ | ⟨h2, h0, hy⟩
      · exact key x y h0 h2 h1 hy
      · obtain ⟨p, hl, hr, hg, hw⟩ := key y x (by rw [hy]; simp) (by rw [hy]; simp)
          (by rw [hy]; simp [h1]) (by rw [hy]; ext t; simp; grind)
        exact ⟨p.opposite, hr, hl, hg, hw⟩
    have hp : ∀ t, p.totalWeight t = if t = 1 ∨ t = 2 then 1 else 0 := fun t => by
      simp [totalWeight, hg, hw t]
    obtain ⟨ξ, e1, e2, e3⟩ := exists_dualBasis (x := x) (y := y) hl hr fun t hs => by
      have := hs.two_le
      rw [hp] at this
      split_ifs at this <;> omega
    obtain ⟨d, u, hdu, hd, hu⟩ := exists_firstPoints h12
    refine ⟨ξ, e1, e2, ⟨?_, ?_, ?_, fun t a b => ?_⟩⟩ <;> rw [e3]
    · have hsum := p.neg_maslov_eq
      rw [hg, Finset.sum_eq_single d] at hsum
      · simp [hp, show d = 1 ∨ d = 2 by omega] at hsum
        omega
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
  intro z z' h0 h2 h1z hz'
  have hdiff : ∀ t, countFrom z.compl.1 t - countFrom z'.compl.1 t =
      if t = 1 ∨ t = 2 then 1 else 0 := fun t => by
    have e := countFrom_move h0 h2 t
    rw [← hz'] at e
    rw [count_diff_compl]
    split_ifs at e ⊢ <;> omega
  refine ⟨⟨z.compl, z'.compl, fun t => if t = 1 ∨ t = 2 then 1 else 0, ∅, fun t => ?_, fun t => ?_,
    fun t ht => if_neg (by omega), Finset.empty_subset _, ?_⟩, rfl, rfl, rfl, fun _ => rfl⟩
  · rw [hdiff]; split_ifs <;> simp
  · rw [hdiff]; split_ifs <;> simp
  · rintro (hc | ⟨i, j, hij, -, -, -, hrun⟩)
    · refine hc fun a => ⟨?_, ?_⟩
      · have := hdiff a
        have := countFrom_eq_succ_add_ind z.compl.1 a
        have hb : 0 ≤ ind z.compl.1 a := by unfold ind; split_ifs <;> omega
        by_cases ha : a = 1 ∨ a = 2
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

/-- The element with a variable at both points. -/
theorem exists_bothFirst (hm : 2 ≤ m) (h12 : 1 ∈ S ↔ 2 ∉ S) (x : IdemState m k) (h1 : 1 ∉ x.1)
    (hx : 0 ∈ x.1 ∧ 2 ∉ x.1 ∨ 2 ∈ x.1 ∧ 0 ∉ x.1) :
    ∃ ξ : DualBasis m k S, ξ.start = x ∧ ξ.stop = x ∧ ξ.elem.gens = ∅ ∧
      ∀ t, ξ.elem.weight t = if t = 1 ∨ t = 2 then 2 else 0 := by
  obtain ⟨d, u, hdu, hd, hu⟩ := exists_firstPoints h12
  let p : DualElement m k S :=
    ⟨x.compl, x.compl, fun t => if t = 1 ∨ t = 2 then 2 else 0, ∅,
      fun t => by simp; split_ifs <;> omega,
      fun t => by simp only [sub_self, sub_zero]; split_ifs <;> simp [even_two],
      fun t ht => if_neg (by omega), Finset.empty_subset _, by
        have h1c : 1 ∈ x.compl.1 := mem_compl.2 ⟨by omega, h1⟩
        rintro (h | ⟨i, j, hij, -, hi, hj, hrun⟩)
        · exact h (Close.refl _)
        · simp only [Finset.inter_self] at hi hj
          have at12 : ∀ t, i < t → t ≤ j → t = 1 ∨ t = 2 := fun t a b => by
            by_contra hne
            have := (hrun t a b).2
            beta_reduce at this
            rw [if_neg hne] at this
            omega
          have hi' := at12 (i + 1) (by omega) hij
          have hj' := at12 j hij le_rfl
          have i0 : i = 0 := by
            rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
            exacts [rfl, absurd h1c hi]
          have j2 : j = 2 := by
            rcases hj' with rfl | rfl
            exacts [absurd h1c hj, rfl]
          subst i0 j2
          rcases hx with ⟨-, h2⟩ | ⟨-, h0⟩
          exacts [hj (mem_compl.2 ⟨hm, h2⟩), hi (mem_compl.2 ⟨by omega, h0⟩)]⟩
  obtain ⟨ξ, e1, e2, e3⟩ := exists_dualBasis (x := x) (y := x) (p := p) rfl rfl
    (not_isStuck_first hm hdu (hx.imp And.left And.left) rfl
      (by show 2 ≤ if u = 1 ∨ u = 2 then 2 else 0; rw [if_pos (by omega)])
      fun t ht hne => by
        have : t ≠ u := fun e => (Finset.mem_sdiff.1 ht).2 (e ▸ hu)
        simp only [totalWeight, p, Finset.notMem_empty, if_false, add_zero]
        rw [if_neg (by omega)]
        omega)
  exact ⟨ξ, e1, e2, by rw [e3], fun t => by rw [e3]⟩

end BorderedKnot.MinimaFirst
