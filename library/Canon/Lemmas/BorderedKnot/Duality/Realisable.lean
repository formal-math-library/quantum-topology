/-
The pure elements that are products of partners.
-/
import Canon.Lemmas.BorderedKnot.Duality.DualBasis
import Canon.Lemmas.BorderedKnot.Duality.KoszulCells

/-!
# The realisable pure elements

A point outside `S` with weight is stuck in a pure element of the complementary algebra when its
gap is zero and both ends occupy every interval that can be reached from it through weights two
or more.  The products of partners are exactly the pure elements without a stuck point.  A
functional on the others that kills boundaries is a coboundary of such a functional: the first
stuck point can be given or stripped of its exterior generator.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.Duality.not_isStuck_of_coeff_wordMap`: a product of partners has no stuck point.
* `BorderedKnot.Duality.exists_word_of_not_isStuck`: the converse.
* `BorderedKnot.Duality.exists_stuck_primitive`: acyclicity of the others.
-/

namespace BorderedKnot.Duality

open SliceAlgebra PureElement SliceState

variable {m k : ℕ} {S : Finset ℕ} {t a v : ℕ}

/-- The interval `a` is reached from the point `t` through weights two or more. -/
structure Connected (m : ℕ) (W : ℕ → ℕ) (t a : ℕ) : Prop where
  le : a ≤ m
  right : ∀ u, t < u → u ≤ a → 2 ≤ W u
  left : ∀ u, a < u → u < t → 2 ≤ W u

/-- The interval to the right of a point is reached from it. -/
theorem connected_self {W : ℕ → ℕ} (ht : t ≤ m) : Connected m W t t :=
  ⟨ht, fun u h1 h2 => by omega, fun u h1 h2 => by omega⟩

/-- The interval to the left of a point is reached from it. -/
theorem connected_pred {W : ℕ → ℕ} (ht : t ≤ m) (h : 1 ≤ t) : Connected m W t (t - 1) :=
  ⟨by omega, fun u h1 h2 => by omega, fun u h1 h2 => by omega⟩

/-- Reached intervals shrink with the weight. -/
theorem Connected.mono {W W' : ℕ → ℕ} (h : Connected m W t a)
    (hle : ∀ u, u ≠ t → 2 ≤ W u → 2 ≤ W' u) : Connected m W' t a :=
  ⟨h.le, fun u h1 h2 => hle u (by omega) (h.right u h1 h2),
    fun u h1 h2 => hle u (by omega) (h.left u h1 h2)⟩

/-- The point `t` is stuck in `p`. -/
structure IsStuck (p : DualElement m k S) (t : ℕ) : Prop where
  mem : t ∈ Finset.Icc 1 m \ S
  two_le : 2 ≤ p.totalWeight t
  gap : countFrom p.left.1 t = countFrom p.right.1 t
  occupied : ∀ a, Connected m p.weight t a → ind p.left.1 a = 1 ∧ ind p.right.1 a = 1

variable {p q : DualElement m k S}

/-- A stuck point is a point. -/
theorem IsStuck.bounds (h : IsStuck p t) : 1 ≤ t ∧ t ≤ m :=
  Finset.mem_Icc.1 (Finset.mem_sdiff.1 h.mem).1

/-- Both intervals at a stuck point are occupied. -/
theorem IsStuck.adjacent (h : IsStuck p t) :
    ind p.left.1 (t - 1) = 1 ∧ ind p.left.1 t = 1 ∧ ind p.right.1 (t - 1) = 1 ∧
      ind p.right.1 t = 1 :=
  have h1 := h.occupied t (connected_self h.bounds.2)
  have h2 := h.occupied (t - 1) (connected_pred h.bounds.2 h.bounds.1)
  ⟨h2.1, h1.1, h2.2, h1.2⟩

/-- The gaps vanish around the intervals reached from a stuck point. -/
theorem IsStuck.gap_eq (h : IsStuck p t) (ha : Connected m p.weight t a) :
    countFrom p.left.1 a = countFrom p.right.1 a ∧
      countFrom p.left.1 (a + 1) = countFrom p.right.1 (a + 1) := by
  obtain ⟨h1, h2⟩ := h.bounds
  have step : ∀ b, Connected m p.weight t b → (countFrom p.left.1 b = countFrom p.right.1 b ↔
      countFrom p.left.1 (b + 1) = countFrom p.right.1 (b + 1)) := fun b hb => by
    have := h.occupied b hb
    have := countFrom_eq_succ_add_ind p.left.1 b
    have := countFrom_eq_succ_add_ind p.right.1 b
    omega
  rcases le_or_gt t a with hta | hta
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hta
    induction d with
    | zero => exact ⟨h.gap, (step _ ha).1 h.gap⟩
    | succ d ih =>
      have hd : Connected m p.weight t (t + d) := ⟨by have := ha.le; omega,
        fun u u1 u2 => ha.right u u1 (by omega), fun u u1 u2 => by omega⟩
      have := (ih hd (Nat.le_add_right t d)).2
      exact ⟨this, (step _ ha).1 this⟩
  · obtain ⟨d, hd⟩ : ∃ d, a + 1 + d = t := ⟨t - a - 1, by omega⟩
    induction d generalizing a with
    | zero =>
      subst hd
      exact ⟨(step a ha).2 h.gap, h.gap⟩
    | succ d ih =>
      have ha' : Connected m p.weight t (a + 1) := ⟨by omega, fun u u1 u2 => by omega,
        fun u u1 u2 => ha.left u (by omega) u2⟩
      have := (ih ha' (by omega) (by omega)).1
      exact ⟨(step a ha).2 this, this⟩

/-- Lowering weights, keeping ends and total weights, keeps stuck points. -/
theorem IsStuck.mono (h : IsStuck p t) (hl : q.left = p.left) (hr : q.right = p.right)
    (hT : p.totalWeight t ≤ q.totalWeight t)
    (hle : ∀ u, u ≠ t → 2 ≤ q.weight u → 2 ≤ p.weight u) : IsStuck q t where
  mem := h.mem
  two_le := h.two_le.trans hT
  gap := by rw [hl, hr]; exact h.gap
  occupied a ha := by rw [hl, hr]; exact h.occupied a (ha.mono hle)

/-- A partner of a letter in front keeps stuck points. -/
theorem IsStuck.of_mul {b : PureElement m k S} {u r : DualElement m k S}
    (hu : b.partner = some u) (h : mul u q = some r) (hs : IsStuck r t) : IsStuck q t := by
  obtain ⟨hb, hul, hur, huW, huJ⟩ := data_of_partner hu
  obtain ⟨huq, -, hl, hr, hW, -⟩ := of_mul_eq_some h
  obtain ⟨j, hj, hjm, hsh⟩ := hb.shape
  have hu0 : ∀ s, s ≠ j → countFrom u.left.1 s = countFrom u.right.1 s := fun s hs => by
    have h1 := u.min_le s
    have e : u.weight s = 0 := by
      rw [huW]
      rcases hsh with ⟨e, g⟩ | ⟨e, g⟩ | ⟨e, g⟩ <;> simp [PureElement.totalWeight, e, g, hs]
    rw [e, Nat.cast_zero, abs_nonpos_iff] at h1
    omega
  obtain ⟨hadj1, hadj2, -, -⟩ := hs.adjacent
  obtain ⟨ht1, htm⟩ := hs.bounds
  rw [hl] at hadj1 hadj2
  have i1 := ind_le_one u.left.1 (j - 1)
  have i2 := ind_le_one u.left.1 j
  have c1 := countFrom_pred u.left.1 hj
  have c2 := countFrom_pred u.right.1 hj
  have c3 := countFrom_eq_succ_add_ind u.left.1 j
  have c4 := countFrom_eq_succ_add_ind u.right.1 j
  have i3 := ind_le_one u.right.1 (j - 1)
  have i4 := ind_le_one u.right.1 j
  have := hu0 (j - 1) (by omega)
  have := hu0 (j + 1) (by omega)
  -- the letter is not at the stuck point
  have hne : t ≠ j := by
    rintro rfl
    have htS := (Finset.mem_sdiff.1 hs.mem).2
    rcases hsh with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, g⟩
    · have hp := u.parity t
      rw [Int.even_iff] at hp
      have huW' : u.weight t = 1 := by
        rw [huW]
        have hg : t ∉ b.gens := fun hg => htS (Finset.mem_inter.1 (b.gens_subset hg)).1
        simp [PureElement.totalWeight, e, hg]
      omega
    · have h1 := b.left.ind_compl htm
      have h2 := b.left.ind_compl (a := t - 1) (by omega)
      rw [hul] at hadj1 hadj2
      have := b.admits.lt_two_of_free ht1 htm (by omega) (by omega)
      simp [e] at this
    · exact htS (Finset.mem_inter.1 (b.gens_subset (by simp [g]))).1
  have hagree : ∀ a, Connected m r.weight t a → ind u.right.1 a = ind u.left.1 a := by
    intro a ha
    by_cases he : countFrom u.left.1 j = countFrom u.right.1 j
    · rw [Subtype.ext (eq_of_countFrom_eq fun s => by
        rcases eq_or_ne s j with rfl | hs'
        exacts [he, hu0 s hs'] : u.left.1 = u.right.1)]
    have hone : 1 ≤ u.weight j := by
      have := u.min_le j
      have : (1 : ℤ) ≤ |countFrom u.left.1 j - countFrom u.right.1 j| :=
        Int.one_le_abs (by omega)
      omega
    rcases eq_or_ne a j with rfl | ha1
    · exfalso
      obtain ⟨g1, -⟩ := hs.gap_eq ha
      have ha' : Connected m r.weight t (a - 1) := by
        refine ⟨by omega, fun s s1 s2 => ha.right s s1 (by omega), fun s s1 s2 => ?_⟩
        rcases eq_or_ne s a with rfl | hsa
        · have hp := r.parity s
          rw [Int.even_iff] at hp
          rw [hW] at hp ⊢
          simp only at hp ⊢
          omega
        · exact ha.left s (by omega) s2
      have := (hs.occupied a ha).1
      have := (hs.occupied (a - 1) ha').1
      rw [hl] at *
      omega
    rcases eq_or_ne (a + 1) j with rfl | ha2
    · exfalso
      obtain ⟨-, g2⟩ := hs.gap_eq ha
      have ha' : Connected m r.weight t (a + 1) := by
        refine ⟨hjm, fun s s1 s2 => ?_, fun s s1 s2 => ha.left s (by omega) s2⟩
        rcases eq_or_ne s (a + 1) with rfl | hsa
        · have hp := r.parity (a + 1)
          rw [Int.even_iff] at hp
          rw [hW] at hp ⊢
          simp only at hp ⊢
          omega
        · exact ha.right s s1 (by omega)
      have := (hs.occupied a ha).1
      have := (hs.occupied (a + 1) ha').1
      rw [hl, Nat.add_sub_cancel] at *
      omega
    exact ind_congr_of_agree (fun s hs' => (hu0 s hs').symm) ha1 ha2
  have hq : ∀ a, Connected m q.weight t a → Connected m r.weight t a := fun a ha =>
    ha.mono fun s _ hs' => by rw [hW]; simp only; omega
  refine ⟨hs.mem, ?_, ?_, fun a ha => ?_⟩
  · have h1 := totalWeight_mul h t
    have h2 := totalWeight_partner hu t
    have h3 : b.totalWeight t = 0 := by
      rcases hsh with ⟨e, g⟩ | ⟨e, g⟩ | ⟨e, g⟩ <;> simp [PureElement.totalWeight, e, g, hne]
    have := hs.two_le
    omega
  · rw [← huq, ← hu0 t hne, ← hl, ← hr]
    exact hs.gap
  · have h1 := hs.occupied a (hq a ha)
    rw [hl, hr] at h1
    rw [← huq, hagree a (hq a ha)]
    exact h1

/-- A product of partners has no stuck point. -/
theorem not_isStuck_of_coeff_wordMap {w : List (PureElement m k S)} {p : DualElement m k S}
    (h : coeff (wordMap w) p ≠ 0) (t : ℕ) : ¬ IsStuck p t := by
  induction w generalizing p with
  | nil =>
    intro hs
    have := hs.two_le
    rw [← data_of_coeff_wordMap h t] at this
    simp [DAOperations.inputWeight] at this
  | cons b w ih =>
    intro hs
    rw [wordMap_cons] at h
    obtain ⟨u, q, hu, hq, huq⟩ := exists_mul_of_coeff_ne_zero h
    rw [letterMap] at hu
    exact ih hq (hs.of_mul (coeff_ofOption_eq_one hu).2 huq)

/-- The product of the partners of a list with an entry is pure or zero. -/
theorem exists_wordMap_eq_ofOption (b : PureElement m k S) (w : List (PureElement m k S)) :
    ∃ o, wordMap (b :: w) = ofOption o := by
  induction w generalizing b with
  | nil => exact ⟨b.partner, by simp [wordMap, letterMap]⟩
  | cons c w ih =>
    obtain ⟨o, ho⟩ := ih c
    exact ⟨_, by rw [wordMap_cons, ho, letterMap, ofOption_mul_ofOption]⟩

/-- A partner in front of a word. -/
theorem coeff_wordMap_cons {b : PureElement m k S} {u q r : DualElement m k S}
    {w : List (PureElement m k S)} (hu : b.partner = some u) (h : mul u q = some r)
    (hw : coeff (wordMap w) q ≠ 0) : coeff (wordMap (b :: w)) r ≠ 0 := by
  have hprod : letterMap b * basisElem q = basisElem r := by
    rw [letterMap, hu, ofOption, mul_def, mulHom_basisElem, h, ofOption]
  have hone : coeff (basisElem r) r = 1 := by
    rw [coeff_eq, toFinsupp_basisElem, Finsupp.single_eq_same]
  cases w with
  | nil =>
    rw [wordMap, List.map_nil, List.prod_nil, one_def, coeff_eq, map_sum,
      Finsupp.finsetSum_apply] at hw
    obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    rw [toFinsupp_basisElem] at hs
    obtain rfl : PureElement.idem s = q :=
      by_contra fun hn => hs (Finsupp.single_eq_of_ne (Ne.symm hn))
    rw [mul_idem] at h
    split at h
    · cases h
      rw [wordMap_cons, wordMap, List.map_nil, List.prod_nil, mul_one, letterMap, hu, ofOption,
        hone]
      exact one_ne_zero
    · cases h
  | cons c w =>
    obtain ⟨o, ho⟩ := exists_wordMap_eq_ofOption c w
    rw [ho] at hw
    obtain ⟨-, rfl⟩ := coeff_ofOption_eq_one hw
    rw [wordMap_cons, ho, ofOption, hprod, hone]
    exact one_ne_zero

/-- A first step: a letter and what is left after it, smaller and without a stuck point. -/
def HasStep (p : DualElement m k S) : Prop :=
  ∃ b u q, PureElement.IsLetter b ∧ b.partner = some u ∧ mul u q = some p ∧
    (∀ t, ¬ IsStuck q t) ∧ q.size < p.size

/-- The size falls behind a letter. -/
theorem size_lt_of_mul {b : PureElement m k S} {u q : DualElement m k S}
    (hu : b.partner = some u) (h : mul u q = some p) : q.size < p.size := by
  have hlt : b.size ≠ 0 := fun h0 => by
    obtain ⟨t, ht⟩ := exists_totalWeight_ne_zero (data_of_partner hu).1
    rw [size_eq_zero_iff.1 h0] at ht
    exact ht ((idem_gradings b.left).2.2 t)
  have : p.size = b.size + q.size := by
    simp only [PureElement.size, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by
      rw [totalWeight_mul h, totalWeight_partner hu]
  omega

/-- The data behind an exterior generator at a free interval. -/
theorem exists_variable_step {x : IdemState m k} (hx : p.left = x.compl) (ht : t ∈ p.gens)
    (hfree : ¬ (ind p.left.1 (t - 1) = 1 ∧ ind p.left.1 t = 1)) :
    ∃ b u q, PureElement.IsLetter b ∧ b.partner = some u ∧ mul u q = some p ∧
      b.left = x ∧ b.right = x ∧ b.weight = Pi.single t 2 ∧ b.gens = ∅ ∧
      q.left = p.left ∧ q.right = p.right ∧ q.weight = p.weight ∧ q.gens = p.gens.erase t := by
  have htm := Finset.mem_inter.1 (p.gens_subset ht)
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 htm.2
  have hA := isAllowed_single_two (S := S) (s := x) h1 h2 fun hh => hfree (by
    have := x.ind_compl h2
    have := x.ind_compl (a := t - 1) (by omega)
    rw [hx]
    omega)
  let b : PureElement m k S :=
    ⟨x, x, Pi.single t 2, ∅, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2⟩
  let u : DualElement m k S :=
    { PureElement.idem (S := Finset.Icc 1 m \ S) p.left with
      gens := {t}
      gens_subset := Finset.singleton_subset_iff.2 (p.gens_subset ht) }
  let q : DualElement m k S :=
    { p with gens := p.gens.erase t
             gens_subset := (Finset.erase_subset _ _).trans p.gens_subset }
  have hb : b.IsLetter := ⟨t, Or.inr (by simp [b, PureElement.totalWeight]), fun s hs => by
    simp [b, PureElement.totalWeight, hs]⟩
  have hu : b.partner = some u := partner_eq hb hx (by simp [u, PureElement.idem, b, hx])
    (funext fun s => by
      rcases eq_or_ne s t with rfl | hs <;>
        simp [b, u, PureElement.totalWeight, PureElement.idem, *])
    (by
      ext s
      rcases eq_or_ne s t with rfl | hs <;> simp [b, u, *])
  have hm : mul u q = some p := by
    rw [mul, if_pos ⟨rfl, by simp [u, q]⟩]
    refine ofData_eq rfl rfl (funext fun s => by simp [u, q, PureElement.idem]) ?_
    simp [u, q, Finset.insert_erase ht]
  exact ⟨b, u, q, hb, hu, hm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- An exterior generator at a free interval is a first step. -/
theorem hasStep_of_gens (hns : ∀ t, ¬ IsStuck p t) {x : IdemState m k} (hx : p.left = x.compl)
    (ht : t ∈ p.gens) (hfree : ¬ (ind p.left.1 (t - 1) = 1 ∧ ind p.left.1 t = 1)) :
    HasStep p := by
  obtain ⟨b, u, q, hb, hu, hm, -, -, -, -, hl, hr, hW, hJ⟩ := exists_variable_step hx ht hfree
  refine ⟨b, u, q, hb, hu, hm, fun s hs => hns s ?_, size_lt_of_mul hu hm⟩
  refine hs.mono hl.symm hr.symm ?_ fun _ _ h => hW ▸ h
  simp only [PureElement.totalWeight, hW, hJ, Finset.mem_erase]
  split_ifs <;> simp_all

/-- The data behind a shift at `v`. -/
theorem exists_shift_step {x : IdemState m k} (hx : p.left = x.compl) (hv : 1 ≤ v) (hvm : v ≤ m)
    (hone : ind p.left.1 (v - 1) + ind p.left.1 v = 1) (hW : 1 ≤ p.weight v)
    (hmin : ∀ g, g = countFrom p.left.1 v - countFrom p.right.1 v + 1 - 2 * ind p.left.1 v →
      |g| + 1 ≤ p.weight v) :
    ∃ b u q, PureElement.IsLetter b ∧ b.partner = some u ∧ mul u q = some p ∧
      q.weight = Function.update p.weight v (p.weight v - 1) ∧ q.gens = p.gens ∧
      q.right = p.right ∧ (∀ s, s ≠ v → countFrom q.left.1 s = countFrom p.left.1 s) ∧
      countFrom q.left.1 v = countFrom p.left.1 v + 1 - 2 * ind p.left.1 v := by
  rw [hx] at hone hmin ⊢
  have e1 := x.ind_compl hvm
  have e2 := x.ind_compl (a := v - 1) (by omega)
  obtain ⟨y₀, hy₀, hcard, hoff, hon⟩ :=
    exists_moved (u := x.1) hv hvm x.le (by omega)
  let y : IdemState m k := ⟨y₀, Finset.mem_powersetCard.2 ⟨fun c hc => Finset.mem_range.2 (by
    have := hy₀ c hc; omega), hcard.trans x.card⟩⟩
  have ce : countFrom y.compl.1 v = countFrom x.compl.1 v + 1 - 2 * ind x.compl.1 v := by
    rw [IdemState.countFrom_compl, IdemState.countFrom_compl]
    show _ - countFrom y₀ v = _
    omega
  have coff : ∀ s, s ≠ v → countFrom y.compl.1 s = countFrom x.compl.1 s := fun s hs => by
    rw [IdemState.countFrom_compl, IdemState.countFrom_compl]
    show _ - countFrom y₀ s = _
    rw [hoff s hs]
  have hA := isAllowed_single_one (S := S) (x := x) (y := y) hv hvm (by omega) hoff hon
  have hA' := isAllowed_single_one (S := Finset.Icc 1 m \ S) (x := x.compl) (y := y.compl) hv hvm
    hone coff ce
  have hp : Admits m x.compl.1 p.right.1 p.weight := hx ▸ p.admits
  have hq : Admits m y.compl.1 p.right.1 (Function.update p.weight v (p.weight v - 1)) := by
    refine hp.down coff y.compl.le p.right.le
      (y.compl.card.trans p.right.card.symm) (fun s hs => by simp [hs]) (by simp; omega) ?_ ?_
    · have := hmin _ rfl
      simp only [Function.update_self]
      rw [ce]
      rcases abs_cases (countFrom x.compl.1 v - countFrom p.right.1 v + 1 - 2 * ind x.compl.1 v)
        with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      · rw [abs_le]
        omega
    · have := hp.parity v
      simp only [Function.update_self, Int.even_iff] at this ⊢
      rw [ce]
      omega
  let b : PureElement m k S :=
    ⟨x, y, Pi.single v 1, ∅, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2⟩
  let u : DualElement m k S :=
    ⟨x.compl, y.compl, Pi.single v 1, ∅, hA'.1, hA'.2.1, hA'.2.2.1, hA'.2.2.2.1, hA'.2.2.2.2⟩
  let q : DualElement m k S :=
    ⟨y.compl, p.right, Function.update p.weight v (p.weight v - 1), p.gens, hq.min_le, hq.parity,
      fun s hs => by simp [show s ≠ v by omega, p.support s hs], p.gens_subset, hq.not_vanishes⟩
  have hb : b.IsLetter := ⟨v, Or.inl (by simp [b, PureElement.totalWeight]), fun s hs => by
    simp [b, PureElement.totalWeight, hs]⟩
  have hu : b.partner = some u := partner_eq hb rfl rfl
    (funext fun s => by
      rcases eq_or_ne s v with rfl | hs <;> simp [b, u, PureElement.totalWeight, *])
    (by
      ext s
      rcases eq_or_ne s v with rfl | hs <;> simp [b, u, *])
  refine ⟨b, u, q, hb, hu, ?_, rfl, rfl, rfl, coff, ce⟩
  rw [mul, if_pos ⟨rfl, Finset.disjoint_empty_left _⟩]
  refine ofData_eq hx rfl (funext fun s => ?_) (by simp [u, q])
  rcases eq_or_ne s v with rfl | hs
  · simp [u, q]
    omega
  · simp [u, q, hs]

/-- A weight two over a gap zero beside a free interval is a first step. -/
theorem hasStep_of_excursion {x : IdemState m k} (hns : ∀ t, ¬ IsStuck p t)
    (hx : p.left = x.compl) (hv : 1 ≤ v) (hvm : v ≤ m)
    (hone : ind p.left.1 (v - 1) + ind p.left.1 v = 1) (hW : 2 ≤ p.weight v)
    (hgap : countFrom p.left.1 v = countFrom p.right.1 v) : HasStep p := by
  have hb0 := ind_le_one p.left.1 v
  obtain ⟨b, u, q, hb, hu, hm, hqW, hqJ, hqr, hqoff, hqon⟩ :=
    exists_shift_step hx hv hvm hone (by omega) fun g hg => by
      rcases abs_cases g with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  refine ⟨b, u, q, hb, hu, hm, fun t hs => hns t ?_, size_lt_of_mul hu hm⟩
  have hgv : countFrom q.left.1 v ≠ countFrom q.right.1 v := by rw [hqr]; omega
  have hfar : ∀ a, Connected m q.weight t a → a ≠ v ∧ a + 1 ≠ v := fun a ha =>
    ⟨fun e => hgv (e ▸ (hs.gap_eq ha).1), fun e => hgv (e ▸ (hs.gap_eq ha).2)⟩
  have htv : t ≠ v := fun e => hgv (e ▸ hs.gap)
  obtain ⟨ht1, htm⟩ := hs.bounds
  refine ⟨hs.mem, ?_, ?_, fun a ha => ?_⟩
  · have := hs.two_le
    simpa [PureElement.totalWeight, hqW, hqJ, htv] using this
  · rw [← hqr, ← hqoff t htv]
    exact hs.gap
  · have ha' : Connected m q.weight t a := by
      have hW' : ∀ s, s ≠ v → 2 ≤ p.weight s → 2 ≤ q.weight s := fun s hs' h => by
        simpa [hqW, hs'] using h
      refine ⟨ha.le, fun s s1 s2 => hW' s ?_ (ha.right s s1 s2),
        fun s s1 s2 => hW' s ?_ (ha.left s s1 s2)⟩
      · rintro rfl
        refine (hfar (s - 1) ⟨by omega, fun r r1 r2 => hW' r (by omega) (ha.right r r1 (by omega)),
          fun r r1 r2 => by omega⟩).2 (by omega)
      · rintro rfl
        exact (hfar s ⟨hvm, fun r r1 r2 => by omega,
          fun r r1 r2 => hW' r (by omega) (ha.left r (by omega) r2)⟩).1 rfl
    obtain ⟨h1, h2⟩ := hs.occupied a ha'
    rw [← ind_congr_of_agree (fun s hs' => hqoff s hs') (hfar a ha').1 (hfar a ha').2, ← hqr]
    exact ⟨h1, h2⟩

/-- Without the earlier steps a gap gives a first step. -/
theorem hasStep_of_gap {x : IdemState m k} (hns : ∀ t, ¬ IsStuck p t) (hx : p.left = x.compl)
    (hg : ∃ t, countFrom p.left.1 t ≠ countFrom p.right.1 t) : HasStep p := by
  classical
  by_cases hA : ∃ t ∈ p.gens, ¬ (ind p.left.1 (t - 1) = 1 ∧ ind p.left.1 t = 1)
  · obtain ⟨t, ht, hf⟩ := hA
    exact hasStep_of_gens hns hx ht hf
  by_cases hB : ∃ v, 1 ≤ v ∧ v ≤ m ∧ ind p.left.1 (v - 1) + ind p.left.1 v = 1 ∧
      2 ≤ p.weight v ∧ countFrom p.left.1 v = countFrom p.right.1 v
  · obtain ⟨v, h1, h2, h3, h4, h5⟩ := hB
    exact hasStep_of_excursion hns hx h1 h2 h3 h4 h5
  have hc := p.admits.close
  have hcard : ∀ t, t = 0 ∨ m < t → countFrom p.left.1 t = countFrom p.right.1 t := by
    rintro t (rfl | ht)
    · rw [countFrom_zero, countFrom_zero, p.left.card, p.right.card]
    · rw [countFrom_of_bound p.left.le ht, countFrom_of_bound p.right.le ht]
  have hex : ∃ v, 1 ≤ v ∧ v ≤ m ∧ countFrom p.left.1 v ≠ countFrom p.right.1 v ∧
      ind p.left.1 (v - 1) + ind p.left.1 v = 1 := by
    by_cases hpos : ∃ t, countFrom p.left.1 t = countFrom p.right.1 t + 1
    · have hv := Nat.find_spec hpos
      set v := Nat.find hpos with hv'
      have h1 : 1 ≤ v := by
        by_contra h0
        have := hcard v (by omega)
        omega
      have h2 : v ≤ m := by
        by_contra h0
        have := hcard v (by omega)
        omega
      have hmin := Nat.find_min hpos (show v - 1 < Nat.find hpos by omega)
      have := hc.ind_of_gap_eq_one h1 hv
      have hgp := abs_le.1 (hc.abs_gap_le (v - 1))
      have := countFrom_pred p.left.1 h1
      have := countFrom_pred p.right.1 h1
      have := ind_le_one p.left.1 (v - 1)
      exact ⟨v, h1, h2, by omega, by omega⟩
    · obtain ⟨t, ht⟩ := hg
      have hset : ∃ t, countFrom p.left.1 t + 1 = countFrom p.right.1 t ∧ t ≤ m := by
        refine ⟨t, ?_, ?_⟩
        · have := abs_le.1 (hc.abs_gap_le t)
          have : countFrom p.left.1 t ≠ countFrom p.right.1 t + 1 := fun h => hpos ⟨t, h⟩
          omega
        · by_contra h0
          exact ht (hcard t (by omega))
      obtain ⟨w, hw, hwm⟩ := hset
      set v := Nat.findGreatest
        (fun t => countFrom p.left.1 t + 1 = countFrom p.right.1 t) m with hv'
      have hv : countFrom p.left.1 v + 1 = countFrom p.right.1 v :=
        Nat.findGreatest_spec (P := fun t => countFrom p.left.1 t + 1 = countFrom p.right.1 t)
          hwm hw
      have h2 : v ≤ m := Nat.findGreatest_le m
      have h1 : 1 ≤ v := by
        by_contra h0
        have := hcard v (by omega)
        omega
      have hnext : countFrom p.left.1 (v + 1) + 1 ≠ countFrom p.right.1 (v + 1) := fun h => by
        rcases le_or_gt (v + 1) m with h' | h'
        · exact Nat.findGreatest_is_greatest (P := fun t =>
            countFrom p.left.1 t + 1 = countFrom p.right.1 t) (Nat.lt_succ_self v) h' h
        · have := hcard (v + 1) (Or.inr h')
          omega
      have := hc.symm.ind_of_gap_eq_one h1 (by omega)
      have hgp := abs_le.1 (hc.abs_gap_le (v + 1))
      have := countFrom_eq_succ_add_ind p.left.1 v
      have := countFrom_eq_succ_add_ind p.right.1 v
      have := ind_le_one p.left.1 v
      exact ⟨v, h1, h2, by omega, by omega⟩
  obtain ⟨v, hv, hvm, hgv, hone⟩ := hex
  have hgb := abs_le.1 (hc.abs_gap_le v)
  have hbv := ind_le_one p.left.1 v
  have hdir : countFrom p.left.1 v + 1 - 2 * ind p.left.1 v = countFrom p.right.1 v := by
    rcases (show countFrom p.left.1 v = countFrom p.right.1 v + 1 ∨
        countFrom p.right.1 v = countFrom p.left.1 v + 1 by omega) with h | h
    · have := hc.ind_of_gap_eq_one hv h
      omega
    · have := hc.symm.ind_of_gap_eq_one hv h
      omega
  have hW1 : 1 ≤ p.weight v ∧ p.weight v % 2 = 1 := by
    have h1 := p.parity v
    have h2 := p.min_le v
    rw [Int.even_iff] at h1
    rw [abs_le] at h2
    omega
  obtain ⟨b, u, q, hb, hu, hm, hqW, hqJ, hqr, hqoff, hqon⟩ :=
    exists_shift_step hx hv hvm hone hW1.1 fun g hg => by
      rw [show g = 0 by omega, abs_zero]
      omega
  refine ⟨b, u, q, hb, hu, hm, fun t hs => hns t ?_, size_lt_of_mul hu hm⟩
  have hWiff : ∀ s, 2 ≤ p.weight s ↔ 2 ≤ q.weight s := fun s => by
    rcases eq_or_ne s v with rfl | hs'
    · simp [*]
      omega
    · simp [*]
  have cq1 := countFrom_pred q.left.1 hv
  have cq2 := countFrom_eq_succ_add_ind q.left.1 v
  have cp1 := countFrom_pred p.left.1 hv
  have cp2 := countFrom_eq_succ_add_ind p.left.1 v
  have := hqoff (v - 1) (by omega)
  have := hqoff (v + 1) (by omega)
  have := ind_le_one q.left.1 v
  have := ind_le_one q.left.1 (v - 1)
  obtain ⟨ht1, htm⟩ := hs.bounds
  have htv : t ≠ v := by
    rintro rfl
    have := hs.adjacent
    omega
  have htot : q.totalWeight t = p.totalWeight t := by
    simp [PureElement.totalWeight, hqW, hqJ, htv]
  have h2le : 2 ≤ p.totalWeight t := htot ▸ hs.two_le
  refine ⟨hs.mem, h2le, ?_, fun a ha => ?_⟩
  · rw [← hqr, ← hqoff t htv]
    exact hs.gap
  have ha' : Connected m q.weight t a := ha.mono fun s _ h => (hWiff s).1 h
  obtain ⟨h1, h2⟩ := hs.occupied a ha'
  refine ⟨?_, hqr ▸ h2⟩
  by_contra hne
  -- the hole that the shift fills is reached: one of the earlier steps applies
  have hAB : ∀ s, 1 ≤ s → s ≤ m → (s ∈ p.gens ∨ 2 ≤ p.weight s) →
      countFrom p.left.1 s = countFrom p.right.1 s →
      ind p.left.1 (s - 1) + ind p.left.1 s = 1 → False := fun s s1 s2 h hgs hos => by
    rcases h with h | h
    · exact hA ⟨s, h, fun hh => by omega⟩
    · exact hB ⟨s, s1, s2, hos, h, hgs⟩
  have hpt : ∀ s, s = t → s ∈ p.gens ∨ 2 ≤ p.weight s := fun s e => by
    subst e
    by_cases hg : s ∈ p.gens
    · exact Or.inl hg
    · simp only [PureElement.totalWeight, hg, if_false, add_zero] at h2le
      exact Or.inr h2le
  rcases eq_or_ne a v with rfl | ha1
  · have hta : a < t := by
      by_contra hle
      have := (hs.occupied (a - 1) ⟨by omega, fun r r1 r2 => ha'.right r r1 (by omega),
        fun r r1 r2 => by omega⟩).1
      omega
    have := (hs.gap_eq ha').2
    have h3 : ind q.left.1 (a + 1) = 1 := (hs.occupied (a + 1)
      ⟨by omega, fun r r1 r2 => by omega, fun r r1 r2 => ha'.left r (by omega) r2⟩).1
    rw [ind_congr_of_agree (fun s hs' => hqoff s hs') (by omega) (by omega)] at h3
    refine hAB (a + 1) (by omega) (by omega) ?_ ?_ (by
      simp only [Nat.add_sub_cancel]
      omega)
    · rcases eq_or_ne (a + 1) t with e | e
      · exact hpt _ e
      · exact Or.inr (ha.left (a + 1) (by omega) (by omega))
    · rw [← hqr, ← hqoff (a + 1) (by omega)]
      assumption
  rcases eq_or_ne (a + 1) v with rfl | ha2
  · simp only [Nat.add_sub_cancel] at *
    have hta : t ≤ a := by
      by_contra hle
      have := (hs.occupied (a + 1) ⟨hvm, fun r r1 r2 => by omega,
        fun r r1 r2 => ha'.left r (by omega) r2⟩).1
      omega
    have := (hs.gap_eq ha').1
    have h3 : ind q.left.1 (a - 1) = 1 := by
      rcases eq_or_ne a t with rfl | e
      · exact hs.adjacent.1
      · exact (hs.occupied (a - 1) ⟨by omega, fun r r1 r2 => ha'.right r r1 (by omega),
          fun r r1 r2 => by omega⟩).1
    rw [ind_congr_of_agree (fun s hs' => hqoff s hs') (by omega) (by omega)] at h3
    refine hAB a (by omega) (by omega) ?_ ?_ ?_
    · rcases eq_or_ne a t with e | e
      · exact hpt _ e
      · exact Or.inr (ha.right a (by omega) le_rfl)
    · rw [← hqr, ← hqoff a (by omega)]
      assumption
    · have := ind_le_one p.left.1 a
      omega
  exact hne ((ind_congr_of_agree (fun s hs' => hqoff s hs') ha1 ha2) ▸ h1)

/-- Without a gap there is a first step unless the element has no weight. -/
theorem hasStep_of_no_gap {x : IdemState m k} (hns : ∀ t, ¬ IsStuck p t) (hx : p.left = x.compl)
    (hg : ∀ t, countFrom p.left.1 t = countFrom p.right.1 t) (hsize : p.size ≠ 0) :
    HasStep p := by
  classical
  by_cases hA : ∃ t ∈ p.gens, ¬ (ind p.left.1 (t - 1) = 1 ∧ ind p.left.1 t = 1)
  · obtain ⟨t, ht, hf⟩ := hA
    exact hasStep_of_gens hns hx ht hf
  by_cases hB : ∃ v, 1 ≤ v ∧ v ≤ m ∧ ind p.left.1 (v - 1) + ind p.left.1 v = 1 ∧
      2 ≤ p.weight v
  · obtain ⟨v, h1, h2, h3, h4⟩ := hB
    exact hasStep_of_excursion hns hx h1 h2 h3 h4 (hg v)
  have hlr : p.left.1 = p.right.1 := eq_of_countFrom_eq hg
  have hW : ∀ t, p.weight t % 2 = 0 := fun t => by
    have := p.parity t
    rw [hg t, Int.even_iff] at this
    omega
  have hfull : ∀ t, 1 ≤ t → t ≤ m → 2 ≤ p.totalWeight t →
      ind p.left.1 (t - 1) = 1 ∧ ind p.left.1 t = 1 := fun t h1 h2 h => by
    by_cases hgt : t ∈ p.gens
    · exact by_contra fun hh => hA ⟨t, hgt, hh⟩
    simp only [PureElement.totalWeight, hgt, if_false, add_zero] at h
    have := ind_le_one p.left.1 (t - 1)
    have := ind_le_one p.left.1 t
    have h3 : ¬ (ind p.left.1 t = 0 ∧ ind p.left.1 (t - 1) = 0) := fun hh => by
      have := p.admits.lt_two_of_free h1 h2 hh.1 hh.2
      omega
    have h4 : ¬ (ind p.left.1 (t - 1) + ind p.left.1 t = 1) := fun hh => hB ⟨t, h1, h2, hh, h⟩
    omega
  have hS : ∀ t, 1 ≤ t → t ≤ m → 2 ≤ p.totalWeight t → t ∈ S := fun t h1 h2 h => by
    by_contra hts
    refine hns t ⟨Finset.mem_sdiff.2 ⟨Finset.mem_Icc.2 ⟨h1, h2⟩, hts⟩, h, hg t, fun a ha => ?_⟩
    rw [← hlr, and_self]
    rcases lt_trichotomy a t with hlt | rfl | hlt
    · rcases eq_or_ne (a + 1) t with rfl | hne
      · simpa using (hfull (a + 1) h1 h2 h).1
      · have := hfull (a + 1) (by omega) (by omega)
          ((ha.left (a + 1) (by omega) (by omega)).trans (Nat.le_add_right _ _))
        simpa using this.1
    · exact (hfull a h1 h2 h).2
    · exact (hfull a (by omega) ha.le ((ha.right a hlt le_rfl).trans (Nat.le_add_right _ _))).2
  obtain ⟨s, hs, hs0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsize
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hs
  have h2le : 2 ≤ p.totalWeight s := by
    have := hW s
    simp only [PureElement.totalWeight] at hs0 ⊢
    by_cases hsg : s ∈ p.gens <;> simp only [hsg, if_true, if_false] at hs0 ⊢ <;> omega
  have hsS := hS s h1 h2 h2le
  have hsg : s ∉ p.gens := fun hg' =>
    (Finset.mem_sdiff.1 (Finset.mem_inter.1 (p.gens_subset hg')).1).2 hsS
  simp only [PureElement.totalWeight, hsg, if_false, add_zero] at h2le
  obtain ⟨f1, f2⟩ := hfull s h1 h2 (h2le.trans (Nat.le_add_right _ _))
  have hA' := isAllowed_single_two (S := Finset.Icc 1 m \ S) (s := p.left) h1 h2 (by omega)
  have hq : Admits m p.left.1 p.right.1 (Function.update p.weight s (p.weight s - 2)) := by
    refine p.admits.change (i := s) (fun r hr => by simp [hr]) ?_ ?_ (Or.inr ?_)
    · simp [hg s]
    · have := hW s
      simp only [Function.update_self, hg s, Int.even_iff]
      omega
    · simp only [Function.update_self]
      omega
  let b : PureElement m k S :=
    { PureElement.idem (S := S) x with
      gens := {s}
      gens_subset := by simp [hsS, h1, h2] }
  let u : DualElement m k S :=
    ⟨p.left, p.left, Pi.single s 2, ∅, hA'.1, hA'.2.1, hA'.2.2.1, hA'.2.2.2.1, hA'.2.2.2.2⟩
  let q : DualElement m k S :=
    ⟨p.left, p.right, Function.update p.weight s (p.weight s - 2), p.gens, hq.min_le, hq.parity,
      fun r hr => by simp [show r ≠ s by omega, p.support r hr], p.gens_subset, hq.not_vanishes⟩
  have hb : b.IsLetter := ⟨s, Or.inr (by simp [b, PureElement.totalWeight, PureElement.idem]),
    fun r hr => by simp [b, PureElement.totalWeight, PureElement.idem, hr]⟩
  have hu : b.partner = some u := partner_eq hb hx hx
    (funext fun r => by
      rcases eq_or_ne r s with rfl | hr <;>
        simp [b, u, PureElement.totalWeight, PureElement.idem, *])
    (by simp [b, u, PureElement.idem])
  have hm : mul u q = some p := by
    rw [mul, if_pos ⟨rfl, Finset.disjoint_empty_left _⟩]
    refine ofData_eq rfl rfl (funext fun r => ?_) (by simp [u, q])
    rcases eq_or_ne r s with rfl | hr
    · simp [u, q]
      omega
    · simp [u, q, hr]
  refine ⟨b, u, q, hb, hu, hm, fun t ht => ?_, size_lt_of_mul hu hm⟩
  obtain ⟨t1, t2⟩ := ht.bounds
  have htS := (Finset.mem_sdiff.1 ht.mem).2
  refine htS (hS t t1 t2 ?_)
  have hts : t ≠ s := fun e => htS (e ▸ hsS)
  simpa [q, PureElement.totalWeight, hts] using ht.two_le

/-- A pure element without a stuck point is a product of partners. -/
theorem exists_word_of_not_isStuck {x y : IdemState m k} (hl : p.left = x.compl)
    (hr : p.right = y.compl) (hns : ∀ t, ¬ IsStuck p t) :
    ∃ w, IsWord x w y ∧ coeff (wordMap w) p ≠ 0 := by
  classical
  induction hn : p.size using Nat.strong_induction_on generalizing p x with
  | _ n ih =>
    by_cases hsize : p.size = 0
    · have hp := size_eq_zero_iff.1 hsize
      have hxy : x = y := IdemState.compl_injective (by
        rw [← hl, ← hr, congrArg PureElement.right hp]
        rfl)
      refine ⟨[], ⟨hxy, by simp⟩, ?_⟩
      rw [wordMap, List.map_nil, List.prod_nil, one_def, coeff_eq, map_sum,
        Finsupp.finsetSum_apply, Finset.sum_eq_single p.left (fun s _ hs => ?_) (by simp),
        toFinsupp_basisElem, ← hp, Finsupp.single_eq_same]
      · exact one_ne_zero
      · rw [toFinsupp_basisElem, Finsupp.single_eq_of_ne]
        exact fun e => hs (congrArg PureElement.left e).symm
    obtain ⟨b, u, q, hb, hu, hm, hq, hlt⟩ : HasStep p := by
      by_cases hg : ∃ t, countFrom p.left.1 t ≠ countFrom p.right.1 t
      · exact hasStep_of_gap hns hl hg
      · exact hasStep_of_no_gap hns hl (fun t => by_contra fun h => hg ⟨t, h⟩) hsize
    obtain ⟨-, hul, hur, -, -⟩ := data_of_partner hu
    obtain ⟨huq, -, hpl, hpr, -, -⟩ := of_mul_eq_some hm
    obtain ⟨w, hw, hwc⟩ := ih q.size (hn ▸ hlt) (x := b.right) (huq ▸ hur) (hpr ▸ hr) hq rfl
    have hbx : b.left = x := IdemState.compl_injective (by rw [← hul, ← hpl, hl])
    refine ⟨b :: w, ⟨⟨hbx, hw.1⟩, fun c hc => ?_⟩, coeff_wordMap_cons hu hm hwc⟩
    rcases List.mem_cons.1 hc with rfl | hc
    · intro h0
      obtain ⟨t, ht⟩ := exists_totalWeight_ne_zero hb
      rw [size_eq_zero_iff.1 h0] at ht
      exact ht ((idem_gradings c.left).2.2 t)
    · exact hw.2 c hc

/-- The stuck points. -/
noncomputable def stuckPoints (p : DualElement m k S) : Finset ℕ :=
  haveI := Classical.decPred (IsStuck p)
  (Finset.Icc 1 m).filter (IsStuck p)

/-- Membership in the stuck points. -/
theorem mem_stuckPoints : t ∈ stuckPoints p ↔ IsStuck p t := by
  simp only [stuckPoints, Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  exact IsStuck.bounds

/-- The first stuck point, zero if there is none. -/
noncomputable def firstStuck (p : DualElement m k S) : ℕ :=
  if h : (stuckPoints p).Nonempty then (stuckPoints p).min' h else 0

/-- The first stuck point is stuck. -/
theorem isStuck_firstStuck (h : ∃ t, IsStuck p t) : IsStuck p (firstStuck p) := by
  have hne : (stuckPoints p).Nonempty := h.imp fun t ht => mem_stuckPoints.2 ht
  rw [firstStuck, dif_pos hne]
  exact mem_stuckPoints.1 (Finset.min'_mem _ hne)

/-- Equal stuck points have equal first ones. -/
theorem firstStuck_congr (h : stuckPoints q = stuckPoints p) : firstStuck q = firstStuck p := by
  simp only [firstStuck, h]

/-- The measure of an element with stuck points: it falls along derivatives away from the first. -/
noncomputable def stuckLevel (p : DualElement m k S) : ℕ :=
  (stuckPoints p).card * (m + 1) + (p.gens.erase (firstStuck p)).card

/-- Two elements that differ by the exterior generator at a stuck point of one. -/
theorem stuckPoints_eq (hs : IsStuck p v) (hl : q.left = p.left) (hr : q.right = p.right)
    (hW : ∀ u, u ≠ v → q.weight u = p.weight u) (hT : ∀ u, q.totalWeight u = p.totalWeight u) :
    stuckPoints q = stuckPoints p := by
  have key : ∀ {a b : DualElement m k S}, IsStuck a v → b.left = a.left → b.right = a.right →
      (∀ u, u ≠ v → b.weight u = a.weight u) → (∀ u, b.totalWeight u = a.totalWeight u) →
      ∀ t, IsStuck a t → IsStuck b t := by
    intro a b hv hl hr hW hT t ht
    refine ⟨ht.mem, (hT t).symm ▸ ht.two_le, by rw [hl, hr]; exact ht.gap, fun c hc => ?_⟩
    rw [hl, hr]
    by_cases hcross : (t < v ∧ v ≤ c) ∨ (c < v ∧ v < t)
    · refine hv.occupied c ⟨hc.le, fun u u1 u2 => ?_, fun u u1 u2 => ?_⟩
      · rw [← hW u (by omega)]
        exact hc.right u (by omega) u2
      · rw [← hW u (by omega)]
        exact hc.left u u1 (by omega)
    · refine ht.occupied c ⟨hc.le, fun u u1 u2 => ?_, fun u u1 u2 => ?_⟩
      · rw [← hW u (by omega)]
        exact hc.right u u1 u2
      · rw [← hW u (by omega)]
        exact hc.left u u1 u2
  have hq : IsStuck q v := hs.mono hl hr (hT v).ge fun u hu h => by rwa [← hW u hu]
  ext t
  rw [mem_stuckPoints, mem_stuckPoints]
  exact ⟨key hq hl.symm hr.symm (fun u hu => (hW u hu).symm) (fun u => (hT u).symm) t,
    key hs hl hr hW hT t⟩

/-- Exterior generators away from the first stuck point are no more than the points. -/
theorem stuckLevel_le (p : DualElement m k S) : stuckLevel p ≤ m * (m + 1) + m := by
  have h1 : (stuckPoints p).card ≤ m := by
    refine (Finset.card_le_card (t := Finset.Icc 1 m) fun t ht => ?_).trans_eq (by simp)
    exact Finset.mem_Icc.2 (mem_stuckPoints.1 ht).bounds
  have := card_erase_gens_le p (firstStuck p)
  have := Nat.mul_le_mul_right (m + 1) h1
  simp only [stuckLevel]
  omega

/-- A derivative away from the first stuck point lowers the level. -/
theorem stuckLevel_deriv_lt (h : deriv v p = some q) (hne : v ≠ firstStuck p) :
    stuckLevel q < stuckLevel p := by
  obtain ⟨hv, hl, hr, hW, hJ⟩ := data_of_deriv h
  have hsub : stuckPoints q ⊆ stuckPoints p := fun t ht => mem_stuckPoints.2
    ((mem_stuckPoints.1 ht).mono hl.symm hr.symm ((of_deriv_eq_some h).2.2 t).le
      fun u _ h2 => by
        rw [hW]
        unfold SlicePure.raise
        split <;> omega)
  rcases eq_or_ne (stuckPoints q) (stuckPoints p) with he | he
  · simp only [stuckLevel, he, firstStuck_congr he, hJ, Finset.erase_right_comm (a := v)]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne, hv⟩)]
    have := Finset.card_pos.2 ⟨v, Finset.mem_erase.2 ⟨hne, hv⟩⟩
    omega
  · have h1 := Finset.card_lt_card (hsub.ssubset_of_ne he)
    have := card_erase_gens_le q (firstStuck q)
    have := Nat.mul_le_mul_right (m + 1) (Nat.succ_le_of_lt h1)
    simp only [stuckLevel]
    rw [Nat.succ_mul] at this
    omega

/-- The element with the exterior generator at a stuck point, and the element without it. -/
theorem exists_toggle (hs : IsStuck p v) :
    (v ∈ p.gens → ∃ q, deriv v p = some q ∧ v ∉ q.gens ∧ stuckPoints q = stuckPoints p) ∧
    (v ∉ p.gens → ∃ q, deriv v q = some p ∧ v ∈ q.gens ∧ stuckPoints q = stuckPoints p ∧
      ofData p.left p.right (Function.update p.weight v (p.weight v - 2)) (insert v p.gens) =
        some q) := by
  obtain ⟨h1, h2⟩ := hs.bounds
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · have hall : IsAllowed m (Finset.Icc 1 m \ S) p.left.1 p.right.1 (SlicePure.raise v p.weight)
        (p.gens.erase v) := by
      refine ⟨fun t => (p.min_le t).trans (by unfold SlicePure.raise; split <;> omega),
        fun t => ?_, fun t ht => ?_, (Finset.erase_subset _ _).trans p.gens_subset, ?_⟩
      · have := p.parity t
        unfold SlicePure.raise
        rw [Int.even_iff] at this ⊢
        split <;> push_cast <;> omega
      · simp [SlicePure.raise, show t ≠ v by omega, p.support t ht]
      · rintro (hc | ⟨l, j, hlj, hjm, hl, hj, hrun⟩)
        · exact hc p.admits.close
        by_cases hin : l < v ∧ v ≤ j
        · have hl' := hs.occupied l ⟨by omega, fun u u1 u2 => by omega, fun u u1 u2 => by
            have := (hrun u u1 (by omega)).2
            simpa [SlicePure.raise, show u ≠ v by omega] using this⟩
          exact hl (mem_inter_iff_ind.2 hl')
        · refine p.not_vanishes (Or.inr ⟨l, j, hlj, hjm, hl, hj, fun u u1 u2 => ?_⟩)
          obtain ⟨e1, e2⟩ := hrun u u1 u2
          exact ⟨e1, by simpa [SlicePure.raise, show u ≠ v from fun e => hin ⟨e ▸ u1, e ▸ u2⟩]
            using e2⟩
    obtain ⟨q, hq⟩ : ∃ q, deriv v p = some q := by
      rw [deriv, if_pos hv, ofData, dif_pos hall]
      exact ⟨_, rfl⟩
    obtain ⟨-, el, er, eW, eJ⟩ := data_of_deriv hq
    exact ⟨q, hq, by simp [eJ], stuckPoints_eq hs el er
      (fun u hu => by simp [eW, SlicePure.raise, hu]) (of_deriv_eq_some hq).2.2⟩
  · have h2le := hs.two_le
    simp only [PureElement.totalWeight, hv, if_false, add_zero] at h2le
    have hA : Admits m p.left.1 p.right.1 (Function.update p.weight v (p.weight v - 2)) := by
      refine p.admits.change (i := v) (fun u hu => by simp [hu]) ?_ ?_ (Or.inr ?_)
      · simp [hs.gap]
      · have := p.parity v
        simp only [Function.update_self, hs.gap, Int.even_iff] at this ⊢
        omega
      · simp only [Function.update_self]
        omega
    let q : DualElement m k S := ⟨p.left, p.right, Function.update p.weight v (p.weight v - 2),
      insert v p.gens, hA.min_le, hA.parity,
      fun u hu => by simp [show u ≠ v by omega, p.support u hu],
      Finset.insert_subset (Finset.mem_inter.2 ⟨hs.mem, (Finset.mem_sdiff.1 hs.mem).1⟩)
        p.gens_subset, hA.not_vanishes⟩
    have hd : deriv v q = some p := by
      rw [deriv, if_pos (Finset.mem_insert_self _ _)]
      refine ofData_eq rfl rfl (funext fun u => ?_) (by simp [q, hv])
      rcases eq_or_ne u v with rfl | hu
      · simp [q, SlicePure.raise]
        omega
      · simp [q, SlicePure.raise, hu]
    exact ⟨q, hd, Finset.mem_insert_self _ _, stuckPoints_eq hs rfl rfl
      (fun u hu => by simp [q, hu]) (fun u => ((of_deriv_eq_some hd).2.2 u).symm),
      ofData_eq rfl rfl rfl rfl⟩

/-- A functional on the elements with stuck points that kills boundaries is the coboundary of
one of the same kind. -/
theorem exists_stuck_primitive {P : DualElement m k S → Prop}
    (hP : ∀ {v p q}, deriv v p = some q → (P p ↔ P q))
    (ψ : DualAlgebra m k S →ₗ[ZMod 2] ZMod 2)
    (hψ : ∀ p, ψ (basisElem p) ≠ 0 → P p ∧ ∃ t, IsStuck p t) (hd : ψ ∘ₗ differential = 0) :
    ∃ j : DualAlgebra m k S →ₗ[ZMod 2] ZMod 2,
      (∀ p, j (basisElem p) ≠ 0 → P p ∧ ∃ t, IsStuck p t) ∧ j ∘ₗ differential = ψ := by
  classical
  suffices ∀ d n, n + d = m * (m + 1) + m + 1 → ∀ ψ : DualAlgebra m k S →ₗ[ZMod 2] ZMod 2,
      (∀ p, ψ (basisElem p) ≠ 0 → (P p ∧ ∃ t, IsStuck p t) ∧ n ≤ stuckLevel p) →
      ψ ∘ₗ differential = 0 → ∃ j : DualAlgebra m k S →ₗ[ZMod 2] ZMod 2,
        (∀ p, j (basisElem p) ≠ 0 → P p ∧ ∃ t, IsStuck p t) ∧ j ∘ₗ differential = ψ from
    this _ 0 (Nat.zero_add _) ψ (fun p hp => ⟨hψ p hp, Nat.zero_le _⟩) hd
  intro d
  induction d with
  | zero =>
    intro n hn ψ hψ _
    refine ⟨0, fun p hp => absurd rfl hp, (ext_basisElem fun p => ?_).symm⟩
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    by_contra h
    have := (hψ p h).2
    have := stuckLevel_le p
    omega
  | succ d ih =>
    intro n hn ψ hψ hd
    let j : DualAlgebra m k S →ₗ[ZMod 2] ZMod 2 := extend fun p =>
      if (∃ t, IsStuck p t) ∧ stuckLevel p = n ∧ firstStuck p ∉ p.gens then
        ψ (ofOption (ofData p.left p.right
          (Function.update p.weight (firstStuck p) (p.weight (firstStuck p) - 2))
          (insert (firstStuck p) p.gens)))
      else 0
    have hj : ∀ p, j (basisElem p) ≠ 0 → (∃ t, IsStuck p t) ∧ stuckLevel p = n ∧
        firstStuck p ∉ p.gens ∧ ∃ q, deriv (firstStuck p) q = some p ∧ P q := by
      intro p hp
      simp only [j, extend_basisElem] at hp
      split_ifs at hp with h
      · obtain ⟨q, hq, -, -, hdata⟩ := (exists_toggle (isStuck_firstStuck h.1)).2 h.2.2
        rw [hdata, ofOption] at hp
        exact ⟨h.1, h.2.1, h.2.2, q, hq, (hψ q hp).1.1⟩
      · exact absurd rfl hp
    have hjlow : ∀ p, stuckLevel p < n → j (basisElem p) = 0 := fun p hp =>
      by_contra fun h => by have := (hj p h).2.1; omega
    have hjs : ∀ p, j (basisElem p) ≠ 0 → P p ∧ ∃ t, IsStuck p t := fun p hp => by
      obtain ⟨h1, -, -, q, hq, hPq⟩ := hj p hp
      exact ⟨(hP hq).1 hPq, h1⟩
    -- the coboundary agrees with the functional up to this level
    have hagree : ∀ p, ψ (basisElem p) + j (differential (basisElem p)) ≠ 0 →
        (P p ∧ ∃ t, IsStuck p t) ∧ n + 1 ≤ stuckLevel p := by
      intro p hp
      have hterm : ∀ v ∈ p.gens, j (ofOption (deriv v p)) ≠ 0 → (P p ∧ ∃ t, IsStuck p t) ∧
          n ≤ stuckLevel p := by
        intro v hv hne
        cases hq : deriv v p with
        | none => simp [hq, ofOption] at hne
        | some q =>
          rw [hq, ofOption] at hne
          obtain ⟨hq1, hq2, -, -⟩ := hj q hne
          obtain ⟨-, el, er, eW, -⟩ := data_of_deriv hq
          have hst : IsStuck p (firstStuck q) := (isStuck_firstStuck hq1).mono el.symm er.symm
            ((of_deriv_eq_some hq).2.2 _).le fun u _ h2 => by
              rw [eW]
              unfold SlicePure.raise
              split <;> omega
          refine ⟨⟨(hP hq).2 (hjs q hne).1, _, hst⟩, ?_⟩
          rcases eq_or_ne v (firstStuck p) with rfl | hne'
          · obtain ⟨q', hq', hv', hsame⟩ := (exists_toggle (isStuck_firstStuck ⟨_, hst⟩)).1 hv
            rw [hq] at hq'
            obtain rfl := Option.some_injective _ hq'
            simp only [stuckLevel, hsame, firstStuck_congr hsame, (data_of_deriv hq).2.2.2.2,
              Finset.erase_idem] at hq2 ⊢
            omega
          · have := stuckLevel_deriv_lt hq hne'
            omega
      have hP' : (P p ∧ ∃ t, IsStuck p t) ∧ n ≤ stuckLevel p := by
        by_cases h0 : ψ (basisElem p) = 0
        · rw [h0, zero_add, differential_basisElem, map_sum] at hp
          obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
          exact hterm v hv hne
        · exact hψ p h0
      obtain ⟨⟨hPp, hst⟩, hle⟩ := hP'
      refine ⟨⟨hPp, hst⟩, ?_⟩
      by_contra hlt
      have hlev : stuckLevel p = n := by omega
      refine hp ?_
      rw [differential_basisElem, map_sum]
      have hs := isStuck_firstStuck hst
      by_cases hf : firstStuck p ∈ p.gens
      · obtain ⟨q, hq, hqf, hsame⟩ := (exists_toggle hs).1 hf
        rw [Finset.sum_eq_single (firstStuck p) (fun v hv hne => ?_) (fun h => absurd hf h), hq,
          ofOption]
        · have hq' : (∃ t, IsStuck q t) ∧ stuckLevel q = n ∧ firstStuck q ∉ q.gens :=
            ⟨⟨firstStuck p, mem_stuckPoints.1 (hsame ▸ mem_stuckPoints.2 hs)⟩, by
              simp only [stuckLevel, hsame, firstStuck_congr hsame, (data_of_deriv hq).2.2.2.2,
                Finset.erase_idem] at hlev ⊢
              omega, by rwa [firstStuck_congr hsame]⟩
          obtain ⟨-, el, er, eW, eJ⟩ := data_of_deriv hq
          have hval : j (basisElem q) = ψ (basisElem p) := by
            simp only [j, extend_basisElem, if_pos hq']
            rw [ofData_eq (p := p) el.symm er.symm, ofOption]
            · rw [firstStuck_congr hsame, eW]
              funext u
              rcases eq_or_ne u (firstStuck p) with rfl | hu <;> simp [SlicePure.raise, *]
            · rw [firstStuck_congr hsame, eJ, Finset.insert_erase hf]
          rw [hval]
          exact ZModModule.add_self _
        · cases hq' : deriv v p with
          | none => simp [ofOption]
          | some r =>
            rw [ofOption]
            exact hjlow r (hlev ▸ stuckLevel_deriv_lt hq' hne)
      · obtain ⟨q, hq, hqf, hsame, -⟩ := (exists_toggle hs).2 hf
        have hzero : ∑ v ∈ p.gens, j (ofOption (deriv v p)) = 0 := Finset.sum_eq_zero fun v hv => by
          cases hq' : deriv v p with
          | none => simp [ofOption]
          | some r =>
            rw [ofOption]
            exact hjlow r (hlev ▸ stuckLevel_deriv_lt hq' fun e => hf (e ▸ hv))
        have hcyc : ψ (differential (basisElem q)) = 0 := LinearMap.congr_fun hd _
        rw [differential_basisElem, map_sum, Finset.sum_eq_single (firstStuck p)
          (fun v hv hne => ?_) (fun h => absurd hqf h), hq, ofOption] at hcyc
        · rw [hcyc, hzero, add_zero]
        · cases hq' : deriv v q with
          | none => simp [ofOption]
          | some r =>
            rw [ofOption]
            by_contra h
            have hql : stuckLevel q = n := by
              obtain ⟨-, -, -, -, eJ⟩ := data_of_deriv hq
              simp only [stuckLevel, hsame, firstStuck_congr hsame, eJ,
                Finset.erase_idem] at hlev ⊢
              omega
            have := stuckLevel_deriv_lt hq' (by rwa [firstStuck_congr hsame])
            have := (hψ r h).2
            omega
    obtain ⟨j', hj', hd'⟩ := ih (n + 1) (by omega) (ψ + j ∘ₗ differential)
      (fun p hp => hagree p hp) (by
        refine LinearMap.ext fun e => ?_
        simp only [LinearMap.comp_apply, LinearMap.add_apply, differential_differential, map_zero,
          add_zero]
        exact LinearMap.congr_fun hd e)
    refine ⟨j' + j, fun p hp => ?_, ?_⟩
    · rw [LinearMap.add_apply] at hp
      by_cases h : j' (basisElem p) = 0
      · rw [h, zero_add] at hp
        exact hjs p hp
      · exact hj' p h
    · rw [LinearMap.add_comp, hd', add_assoc]
      refine LinearMap.ext fun e => ?_
      simp [ZModModule.add_self]

end BorderedKnot.Duality
