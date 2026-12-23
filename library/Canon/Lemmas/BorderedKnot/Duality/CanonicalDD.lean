/-
The canonical bimodule of two slice algebras with complementary states.
-/
import Canon.Lemmas.BorderedKnot.Duality.SliceFlip
import Canon.Lemmas.BorderedKnot.SliceAlgebraLaws
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic

/-!
# The canonical bimodule of two slice algebras with complementary states

The algebra `B(m, m + 1 - k, S')`, with `S'` the points outside `S`, is dual to `B(m, k, S)`.  The
letters of `B(m, k, S)`, the pure elements with all their weight at one point and there at most
one, go to letters of the other algebra: a shift to the shift between the complementary states,
an exterior generator to a variable and a variable at a point outside `S` to an exterior
generator.  That this is the structure map of a type DD bimodule is the Maurer–Cartan equation
`BorderedKnot.SliceAlgebra.differential_letterMap`.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.IdemState.compl`: the complementary state.
* `BorderedKnot.PureElement.IsLetter`, `BorderedKnot.PureElement.letters`: letters.
* `BorderedKnot.SliceAlgebra.letterMap`: the partner of a pure element.
* `BorderedKnot.SliceAlgebra.differential_letterMap`: the Maurer–Cartan equation.
-/

namespace BorderedKnot

open SliceState

variable {m k : ℕ} {S : Finset ℕ}

/-- The complementary state: the intervals that are free. -/
def IdemState.compl (x : IdemState m k) : IdemState m (m + 1 - k) :=
  ⟨Finset.range (m + 1) \ x.1, Finset.mem_powersetCard.2 ⟨Finset.sdiff_subset, by
    rw [Finset.card_sdiff_of_subset (Finset.mem_powersetCard.1 x.2).1, Finset.card_range, x.card]⟩⟩

/-- The counts of the complementary state. -/
theorem IdemState.countFrom_compl (x : IdemState m k) (t : ℕ) :
    countFrom x.compl.1 t = ((m + 1 - t : ℕ) : ℤ) - countFrom x.1 t := by
  rcases le_or_gt t (m + 1) with ht | ht
  · have := countFrom_sdiff (u := x.1) x.le ht
    simp only [IdemState.compl]
    omega
  · rw [countFrom_of_bound x.le (by omega), countFrom_of_bound x.compl.le (by omega)]
    omega

/-- The indicators of the complementary state. -/
theorem IdemState.ind_compl (x : IdemState m k) {a : ℕ} (ha : a ≤ m) :
    ind x.compl.1 a = 1 - ind x.1 a := by
  have := ind_sdiff (u := x.1) ha
  simp only [IdemState.compl]
  omega

/-- A state is determined by its complement. -/
theorem IdemState.compl_injective :
    Function.Injective (IdemState.compl : IdemState m k → IdemState m (m + 1 - k)) := by
  intro x y h
  refine Subtype.ext (eq_of_countFrom_eq fun t => ?_)
  have := congrArg (fun z => countFrom z.1 t) h
  simp only [countFrom_compl] at this
  omega

/-- A state is determined by its counts. -/
theorem IdemState.ext_countFrom {x y : IdemState m k}
    (h : ∀ t, countFrom x.1 t = countFrom y.1 t) : x = y :=
  Subtype.ext (eq_of_countFrom_eq h)

namespace PureElement

/-- The weight of a pure element survives. -/
theorem admits (p : PureElement m k S) : Admits m p.left.1 p.right.1 p.weight :=
  ⟨p.min_le, p.parity, p.not_vanishes⟩

/-- A pure element is given by its data. -/
theorem ofData_eq {p : PureElement m k S} {x y : IdemState m k} {W : ℕ → ℕ} {J : Finset ℕ}
    (hx : p.left = x) (hy : p.right = y) (hW : p.weight = W) (hJ : p.gens = J) :
    ofData x y W J = some p := by
  subst hx hy hW hJ
  exact ofData_self p

/-- The data of a pure element that is given by them. -/
theorem data_of_ofData {p : PureElement m k S} {x y : IdemState m k} {W : ℕ → ℕ} {J : Finset ℕ}
    (h : ofData x y W J = some p) :
    p.left = x ∧ p.right = y ∧ p.weight = W ∧ p.gens = J := by
  unfold ofData at h
  split at h <;> cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A letter: all the weight is at one point and is there a half or one. -/
def IsLetter (p : PureElement m k S) : Prop :=
  ∃ i, (p.totalWeight i = 1 ∨ p.totalWeight i = 2) ∧ ∀ t, t ≠ i → p.totalWeight t = 0

/-- Finitely many pure elements have weights below a bound. -/
theorem finite_setOf_weight_le (B : ℕ) :
    {p : PureElement m k S | ∀ t, p.weight t ≤ B}.Finite := by
  let f : PureElement m k S → IdemState m k × IdemState m k × (Fin (m + 1) → Fin (B + 1)) ×
      {J : Finset ℕ // J ∈ (Finset.Icc 1 m).powerset} := fun p =>
    (p.left, p.right, fun t => ⟨min (p.weight t) B, by omega⟩,
      ⟨p.gens, Finset.mem_powerset.2 fun _ h => (Finset.mem_inter.1 (p.gens_subset h)).2⟩)
  refine Set.Finite.of_finite_image (f := f) (Set.toFinite _) fun p hp q hq e => ?_
  simp only [f, Prod.mk.injEq, Subtype.mk.injEq, funext_iff, Fin.mk.injEq] at e
  refine PureElement.ext e.1 e.2.1 (funext fun t => ?_) e.2.2.2
  rcases le_or_gt t m with ht | ht
  · have := e.2.2.1 ⟨t, by omega⟩
    have := hp t
    have := hq t
    simp only at *
    omega
  · rw [p.support t (Or.inr ht), q.support t (Or.inr ht)]

/-- There are finitely many letters. -/
theorem finite_setOf_isLetter : {p : PureElement m k S | p.IsLetter}.Finite := by
  refine (finite_setOf_weight_le 2).subset fun p ⟨i, h, h0⟩ t => ?_
  have : p.weight t ≤ p.totalWeight t := Nat.le_add_right _ _
  rcases eq_or_ne t i with rfl | ht
  · omega
  · have := h0 t ht
    omega

/-- The letters. -/
noncomputable def letters : Finset (PureElement m k S) :=
  (finite_setOf_isLetter (m := m) (k := k) (S := S)).toFinset

/-- Membership in the letters. -/
theorem mem_letters {p : PureElement m k S} : p ∈ letters ↔ p.IsLetter :=
  Set.Finite.mem_toFinset _

/-- The shape of a letter: one shift, one variable or one exterior generator. -/
theorem IsLetter.shape {p : PureElement m k S} (h : p.IsLetter) :
    ∃ i, 1 ≤ i ∧ i ≤ m ∧ ((p.weight = Pi.single i 1 ∧ p.gens = ∅) ∨
      (p.weight = Pi.single i 2 ∧ p.gens = ∅) ∨ (p.weight = Pi.single i 0 ∧ p.gens = {i})) := by
  classical
  obtain ⟨i, hi, h0⟩ := h
  have hoff : ∀ t, t ≠ i → p.weight t = 0 ∧ t ∉ p.gens := fun t ht => by
    have := h0 t ht
    simp only [totalWeight] at this
    split at this <;> first | omega | exact ⟨by omega, by assumption⟩
  have hgens : ∀ t, t ∈ p.gens → t = i := fun t ht => by_contra fun h' => (hoff t h').2 ht
  have hw : ∀ c, p.weight i = c → p.weight = Pi.single i c := fun c hc => funext fun t => by
    rcases eq_or_ne t i with rfl | ht
    · simp [hc]
    · simp [(hoff t ht).1, ht]
  by_cases hg : i ∈ p.gens
  · have h1 := Finset.mem_Icc.1 (Finset.mem_inter.1 (p.gens_subset hg)).2
    simp only [totalWeight, hg, if_true] at hi
    exact ⟨i, h1.1, h1.2, Or.inr (Or.inr ⟨hw 0 (by omega), Finset.eq_singleton_iff_unique_mem.2
      ⟨hg, hgens⟩⟩)⟩
  · have he : p.gens = ∅ := Finset.eq_empty_of_forall_notMem fun t ht => hg (hgens t ht ▸ ht)
    simp only [totalWeight, hg, if_false, add_zero] at hi
    have h1 : 1 ≤ i ∧ i ≤ m := by
      by_contra h'
      have := p.support i (by omega)
      omega
    rcases hi with hi | hi
    exacts [⟨i, h1.1, h1.2, Or.inl ⟨hw 1 hi, he⟩⟩, ⟨i, h1.1, h1.2, Or.inr (Or.inl ⟨hw 2 hi, he⟩)⟩]

/-- The partner of a letter in the algebra of the complementary states; there is none for a
variable at a point of `S` and for an element that is no letter. -/
noncomputable def partner (p : PureElement m k S) :
    Option (PureElement m (m + 1 - k) (Finset.Icc 1 m \ S)) :=
  haveI := Classical.dec p.IsLetter
  if p.IsLetter then
    ofData p.left.compl p.right.compl (fun t => if p.weight t = 2 then 0 else p.totalWeight t)
      ((Finset.Icc 1 m).filter (p.weight · = 2))
  else none

/-- The data of a partner. -/
theorem data_of_partner {p : PureElement m k S}
    {u : PureElement m (m + 1 - k) (Finset.Icc 1 m \ S)} (h : p.partner = some u) :
    p.IsLetter ∧ u.left = p.left.compl ∧ u.right = p.right.compl ∧
      u.weight = (fun t => if p.weight t = 2 then 0 else p.totalWeight t) ∧
      u.gens = (Finset.Icc 1 m).filter (p.weight · = 2) := by
  unfold partner at h
  split at h
  · exact ⟨by assumption, data_of_ofData h⟩
  · cases h

/-- The partner of a letter is known from data. -/
theorem partner_eq {p : PureElement m k S} {u : PureElement m (m + 1 - k) (Finset.Icc 1 m \ S)}
    (hp : p.IsLetter) (hl : u.left = p.left.compl) (hr : u.right = p.right.compl)
    (hW : u.weight = fun t => if p.weight t = 2 then 0 else p.totalWeight t)
    (hJ : u.gens = (Finset.Icc 1 m).filter (p.weight · = 2)) : p.partner = some u := by
  unfold partner
  rw [if_pos hp]
  exact ofData_eq hl hr hW hJ

/-- A partner has the same total weights. -/
theorem totalWeight_partner {p : PureElement m k S}
    {u : PureElement m (m + 1 - k) (Finset.Icc 1 m \ S)} (h : p.partner = some u) (t : ℕ) :
    u.totalWeight t = p.totalWeight t := by
  obtain ⟨hp, -, -, hW, hJ⟩ := data_of_partner h
  obtain ⟨i, hi, him, ⟨hw, hg⟩ | ⟨hw, hg⟩ | ⟨hw, hg⟩⟩ := hp.shape
  all_goals
    rcases eq_or_ne t i with rfl | ht
    · simp [totalWeight, hW, hJ, hw, hg, hi, him]
    · simp [totalWeight, hW, hJ, hw, hg, ht]

/-- Two factors of a product may be exchanged when the intermediate state may be moved. -/
theorem exists_swap {a b c : PureElement m k S} (h : mul b c = some a) (y : IdemState m k)
    (hy : ∀ t, countFrom y.1 t =
      countFrom a.left.1 t - (countFrom c.left.1 t - countFrom c.right.1 t)) :
    ∃ c' b' : PureElement m k S, mul c' b' = some a ∧
      c'.left = a.left ∧ c'.right = y ∧ c'.weight = c.weight ∧ c'.gens = c.gens ∧
      b'.left = y ∧ b'.right = a.right ∧ b'.weight = b.weight ∧ b'.gens = b.gens := by
  obtain ⟨hbc, hd, hl, hr, hw, hg⟩ := of_mul_eq_some h
  have g : ∀ t, countFrom a.left.1 t - countFrom y.1 t =
      countFrom c.left.1 t - countFrom c.right.1 t := fun t => by rw [hy t]; ring
  have g' : ∀ t, countFrom y.1 t - countFrom a.right.1 t =
      countFrom b.left.1 t - countFrom b.right.1 t := fun t => by
    rw [hy t, hl, hr, ← hbc]; ring
  have hp : SlicePure.IsPure m ⟨a.left.1, y.1, c.weight, c.gens⟩ :=
    ⟨a.left.le, y.le, a.left.card.trans y.card.symm, fun t => g t ▸ c.min_le t⟩
  have hq : SlicePure.IsPure m ⟨y.1, a.right.1, b.weight, b.gens⟩ :=
    ⟨y.le, a.right.le, y.card.trans a.right.card.symm, fun t => g' t ▸ b.min_le t⟩
  have hsum : (fun t => c.weight t + b.weight t) = a.weight := by
    rw [hw]; funext t; ring
  let c' : PureElement m k S := ⟨a.left, y, c.weight, c.gens, hp.min_le,
    fun t => g t ▸ c.parity t, c.support, c.gens_subset, fun v => a.not_vanishes (hsum ▸
      SlicePure.vanishes_comp_left hp hq rfl v)⟩
  let b' : PureElement m k S := ⟨y, a.right, b.weight, b.gens, hq.min_le,
    fun t => g' t ▸ b.parity t, b.support, b.gens_subset, fun v => a.not_vanishes (hsum ▸
      SlicePure.vanishes_comp_right hp hq rfl v)⟩
  refine ⟨c', b', ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [mul, if_pos ⟨rfl, hd.symm⟩]
  exact ofData_eq rfl rfl hsum.symm (by rw [hg, Finset.union_comm])

/-- With two close pairs of states a count may be moved across a gap. -/
theorem exists_intermediate {x z : IdemState m k} {e : ℕ → ℤ} {j : ℕ} (hc : Close x.1 z.1)
    (hc' : Close x.compl.1 z.compl.1) (he : ∀ t, t ≠ j → e t = 0)
    (hj : e j = 0 ∨ (1 ≤ j ∧ j ≤ m ∧ e j = countFrom x.1 j - countFrom z.1 j)) :
    ∃ y : IdemState m k, ∀ t, countFrom y.1 t = countFrom x.1 t - e t := by
  rcases eq_or_ne (e j) 0 with h0 | h0
  · refine ⟨x, fun t => ?_⟩
    rcases eq_or_ne t j with rfl | ht <;> [rw [h0]; rw [he t ht]] <;> ring
  obtain ⟨hj1, hjm, hj⟩ := hj.resolve_left h0
  have hx := x.ind_compl (a := j - 1) (by omega)
  have hz := z.ind_compl hjm
  have hz' := z.ind_compl (a := j - 1) (by omega)
  have hx' := x.ind_compl hjm
  have hcx := x.countFrom_compl j
  have hcz := z.countFrom_compl j
  have hb := abs_le.1 (hc.abs_gap_le j)
  have hsum : ind x.1 (j - 1) + ind x.1 j = 1 ∧ e j = 2 * ind x.1 j - 1 := by
    rcases (show e j = 1 ∨ e j = -1 by omega) with h1 | h1
    · have := hc.ind_of_gap_eq_one hj1 (by omega)
      have := hc'.symm.ind_of_gap_eq_one hj1 (by omega)
      omega
    · have := hc.symm.ind_of_gap_eq_one hj1 (by omega)
      have := hc'.ind_of_gap_eq_one hj1 (by omega)
      omega
  obtain ⟨y, hy, hcard, hoff, hon⟩ := exists_moved hj1 hjm x.le hsum.1
  refine ⟨⟨y, Finset.mem_powersetCard.2 ⟨fun a ha => Finset.mem_range.2 (by
    have := hy a ha; omega), hcard.trans x.card⟩⟩, fun t => ?_⟩
  rcases eq_or_ne t j with rfl | ht
  · show countFrom y t = _
    omega
  · show countFrom y t = _
    rw [hoff t ht, he t ht, sub_zero]

/-- Two states that differ by one move are joined by a weight of a half. -/
theorem isAllowed_single_one {x y : IdemState m k} {i : ℕ} (hi : 1 ≤ i) (him : i ≤ m)
    (hx : ind x.1 (i - 1) + ind x.1 i = 1)
    (hoff : ∀ t, t ≠ i → countFrom y.1 t = countFrom x.1 t)
    (hon : countFrom y.1 i = countFrom x.1 i + 1 - 2 * ind x.1 i) :
    IsAllowed m S x.1 y.1 (Pi.single i 1) ∅ := by
  have hb := ind_le_one x.1 i
  have hc : Close x.1 y.1 := by
    intro a
    have := countFrom_eq_succ_add_ind x.1 a
    have := countFrom_eq_succ_add_ind y.1 a
    have := ind_le_one x.1 a
    have := ind_le_one y.1 a
    have := countFrom_pred x.1 hi
    have := countFrom_eq_succ_add_ind x.1 i
    rcases eq_or_ne a i with rfl | ha
    · have := hoff (a + 1) (by omega)
      omega
    rcases eq_or_ne (a + 1) i with rfl | ha'
    · have := hoff a ha
      simp only [Nat.add_sub_cancel] at *
      omega
    · have := hoff a ha
      have := hoff (a + 1) ha'
      omega
  refine ⟨fun t => ?_, fun t => ?_, fun t ht => ?_, Finset.empty_subset _, ?_⟩
  · rcases eq_or_ne t i with rfl | ht
    · simp only [Pi.single_eq_same, Nat.cast_one, abs_le]; omega
    · simp [hoff t ht, ht]
  · rcases eq_or_ne t i with rfl | ht
    · simp only [Pi.single_eq_same, Nat.cast_one, Int.even_iff]; omega
    · simp [hoff t ht, ht]
  · exact Pi.single_eq_of_ne (by omega) _
  · rintro (h | ⟨l, j, hlj, -, -, -, hrun⟩)
    · exact h hc
    · have := (hrun j hlj le_rfl).2
      rcases eq_or_ne j i with rfl | hj <;> simp [*] at this

end PureElement

namespace SliceAlgebra

open PureElement

/-- The partner of a pure element as an element of the complementary algebra. -/
noncomputable def letterMap (p : PureElement m k S) :
    SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S) :=
  ofOption p.partner

/-- The partner of an element that is no letter is zero. -/
theorem letterMap_of_not_isLetter {p : PureElement m k S} (h : ¬ p.IsLetter) :
    letterMap p = 0 := by
  simp [letterMap, partner, h, ofOption]

/-- The coefficient of an element that is pure or zero. -/
theorem coeff_ofOption_eq_one {o : Option (PureElement m k S)} {p : PureElement m k S}
    (h : coeff (ofOption o) p ≠ 0) : coeff (ofOption o) p = 1 ∧ o = some p := by
  cases o with
  | none => exact absurd (by simp [ofOption, coeff_eq]) h
  | some q =>
    rw [ofOption, coeff_eq, toFinsupp_basisElem] at h ⊢
    obtain rfl : q = p := by_contra fun e => h (Finsupp.single_eq_of_ne (Ne.symm e))
    exact ⟨Finsupp.single_eq_same, rfl⟩

/-- The terms of the second sum of the Maurer–Cartan equation that are not zero. -/
private theorem term_ne_zero {a : PureElement m k S}
    {p : PureElement m k S × PureElement m k S}
    (h : coeff (basisElem p.1 * basisElem p.2) a • (letterMap p.1 * letterMap p.2) ≠ 0) :
    coeff (basisElem p.1 * basisElem p.2) a = 1 ∧ mul p.1 p.2 = some a ∧
      ∃ u v w, p.1.partner = some u ∧ p.2.partner = some v ∧ mul u v = some w := by
  have hm : basisElem p.1 * basisElem p.2 = ofOption (mul p.1 p.2) := mulHom_basisElem _ _
  rw [hm] at h ⊢
  obtain ⟨h1, h2⟩ := coeff_ofOption_eq_one (left_ne_zero_of_smul h)
  have h3 := right_ne_zero_of_smul h
  simp only [letterMap, ofOption_mul_ofOption] at h3
  cases hu : p.1.partner with
  | none => simp [hu, ofOption] at h3
  | some u =>
    cases hv : p.2.partner with
    | none => simp [hu, hv, ofOption] at h3
    | some v =>
      cases hw : mul u v with
      | none => simp [hu, hv, hw, ofOption] at h3
      | some w => exact ⟨h1, h2, u, v, w, rfl, rfl, hw⟩

/-- The value of such a term. -/
private theorem term_eq {a : PureElement m k S} {b c : PureElement m k S}
    {u v w : PureElement m (m + 1 - k) (Finset.Icc 1 m \ S)}
    (h : mul b c = some a) (hu : b.partner = some u) (hv : c.partner = some v)
    (hw : mul u v = some w) :
    coeff (basisElem b * basisElem c) a • (letterMap b * letterMap c) = basisElem w := by
  rw [mul_def, mulHom_basisElem, h, ofOption, coeff_eq, toFinsupp_basisElem,
    Finsupp.single_eq_same, one_smul, letterMap, letterMap, ofOption_mul_ofOption, hu, hv,
    Option.bind_some, Option.bind_some, hw, ofOption]

/-- The two factors change places: the relation behind the cancellation in the Maurer–Cartan
equation. -/
private def Swapped (a : PureElement m k S) (p p' : PureElement m k S × PureElement m k S) :
    Prop :=
  p'.1.left = a.left ∧ p'.1.weight = p.2.weight ∧ p'.1.gens = p.2.gens ∧
    p'.2.left = p'.1.right ∧ p'.2.right = a.right ∧ p'.2.weight = p.1.weight ∧
    p'.2.gens = p.1.gens ∧ ∀ t, countFrom p'.1.right.1 t =
      countFrom a.left.1 t - (countFrom p.2.left.1 t - countFrom p.2.right.1 t)

/-- Exchanging the factors is symmetric and unique. -/
private theorem Swapped.unique {a : PureElement m k S}
    {p p' q : PureElement m k S × PureElement m k S} (hp : mul p.1 p.2 = some a)
    (h : Swapped a p p') (h' : Swapped a p' q) : q = p := by
  obtain ⟨hbc, -, hl, hr, -, -⟩ := of_mul_eq_some hp
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h'
  have hy : q.1.right = p.1.right := IdemState.ext_countFrom fun t => by
    rw [b8 t, a4, a5, a8 t, hl, hr, ← hbc]; ring
  refine Prod.ext (PureElement.ext (b1.trans hl) hy (b2.trans a6) (b3.trans a7))
    (PureElement.ext ?_ (b5.trans hr) (b6.trans a2) (b7.trans a3))
  rw [b4, hy, hbc]

/-- The case of the Maurer–Cartan equation at a variable. -/
private theorem differential_letterMap_variable {a : PureElement m k S} {i : ℕ}
    (hw : a.weight = Pi.single i 2) (hg : a.gens = ∅) :
    differential (letterMap a) =
      ∑ b ∈ letters, coeff (differential (basisElem b)) a • letterMap b +
        ∑ p ∈ letters ×ˢ letters,
          coeff (basisElem p.1 * basisElem p.2) a • (letterMap p.1 * letterMap p.2) := by
  classical
  have hi : 1 ≤ i ∧ i ≤ m := by
    by_contra h'
    have := a.support i (by omega)
    simp [hw] at this
  have hlr : a.left = a.right := IdemState.ext_countFrom fun t => by
    have h1 := a.min_le t
    have h2 := abs_le.1 (a.admits.close.abs_gap_le t)
    have h3 := a.parity t
    rcases eq_or_ne t i with rfl | ht
    · simp only [hw, Pi.single_eq_same, Int.even_iff] at h3
      omega
    · simp only [hw, Pi.single_eq_of_ne ht, Nat.cast_zero, abs_nonpos_iff] at h1
      omega
  have haL : a.IsLetter := ⟨i, Or.inr (by simp [PureElement.totalWeight, hw, hg]), fun t ht => by
    simp [PureElement.totalWeight, hw, hg, ht]⟩
  set x := a.left with hx
  set v₀ : Option (PureElement m (m + 1 - k) (Finset.Icc 1 m \ S)) :=
    ofData x.compl x.compl (Pi.single i 2) ∅ with hv₀
  have hfilter : ∀ w : ℕ, (Finset.Icc 1 m).filter (fun t => (Pi.single i w : ℕ → ℕ) t = 2) =
      if w = 2 then {i} else ∅ := by
    intro w
    ext t
    rcases eq_or_ne t i with rfl | ht <;> split <;> simp [*]
  -- the left side
  have hL : differential (letterMap a) = if i ∈ S then 0 else ofOption v₀ := by
    have hW : (fun t => if a.weight t = 2 then 0 else a.totalWeight t) = fun _ => 0 :=
      funext fun t => by
        rcases eq_or_ne t i with rfl | ht <;> simp [PureElement.totalWeight, *]
    by_cases hiS : i ∈ S
    · have : a.partner = none := by
        unfold PureElement.partner PureElement.ofData
        rw [if_pos haL, dif_neg]
        rintro ⟨-, -, -, hJ, -⟩
        rw [hw, hfilter, if_pos rfl] at hJ
        have := hJ (Finset.mem_singleton_self i)
        simp [hiS] at this
      simp [letterMap, this, hiS, ofOption]
    · let u : PureElement m (m + 1 - k) (Finset.Icc 1 m \ S) :=
        { PureElement.idem (S := Finset.Icc 1 m \ S) x.compl with
          gens := {i}
          gens_subset := by simp [hiS, hi] }
      have : a.partner = some u := partner_eq haL rfl (by rw [← hlr]; rfl) hW.symm
        (by rw [hw, hfilter, if_pos rfl])
      rw [letterMap, this, ofOption, differential_basisElem, if_neg hiS]
      simp only [u, Finset.sum_singleton, PureElement.deriv, Finset.mem_singleton, if_true,
        Finset.erase_singleton]
      congr 2
      funext t
      rcases eq_or_ne t i with rfl | ht <;> simp [SlicePure.raise, PureElement.idem, *]
  -- the exterior generator
  have hD : ∑ b ∈ letters, coeff (differential (basisElem b)) a • letterMap b =
      if i ∈ S then ofOption v₀ else 0 := by
    have hC : ∀ b : PureElement m k S, b ∈ letters →
        coeff (differential (basisElem b)) a • letterMap b ≠ 0 →
        i ∈ S ∧ b.left = x ∧ b.right = x ∧ b.weight = (fun _ => 0) ∧ b.gens = {i} := by
      intro b hb hne
      have hne' := left_ne_zero_of_smul hne
      obtain ⟨j, hj, him, ⟨-, hbg⟩ | ⟨-, hbg⟩ | ⟨hbw, hbg⟩⟩ := (mem_letters.1 hb).shape
      iterate 2
        rw [differential_basisElem, hbg, Finset.sum_empty] at hne'
        exact absurd (by simp [coeff_eq]) hne'
      rw [differential_basisElem, hbg, Finset.sum_singleton] at hne'
      obtain ⟨-, hd⟩ := coeff_ofOption_eq_one hne'
      rw [PureElement.deriv, hbg, if_pos (Finset.mem_singleton_self j)] at hd
      obtain ⟨hl, hr, hW, -⟩ := data_of_ofData hd
      have hji : j = i := by
        by_contra hne
        have := congrFun hW j
        simp [hw, hbw, SlicePure.raise, hne] at this
      subst hji
      exact ⟨(Finset.mem_inter.1 (b.gens_subset (by simp [hbg]))).1, hl.symm,
        by rw [← hr, ← hlr], by rw [hbw, Pi.single_zero]; rfl, hbg⟩
    by_cases hiS : i ∈ S
    · let b : PureElement m k S :=
        { PureElement.idem (S := S) x with
          gens := {i}
          gens_subset := by simp [hiS, hi] }
      have hbL : b.IsLetter := ⟨i, Or.inr (by simp [b, PureElement.totalWeight, PureElement.idem]),
        fun t ht => by simp [b, PureElement.totalWeight, PureElement.idem, ht]⟩
      rw [Finset.sum_eq_single b (fun b' hb' hne => by_contra fun h => by
          obtain ⟨-, h1, h2, h3, h4⟩ := hC b' hb' h
          exact hne (PureElement.ext h1 h2 h3 h4))
        (fun h => absurd (mem_letters.2 hbL) h), if_pos hiS]
      have hd : PureElement.deriv i b = some a := by
        rw [PureElement.deriv, if_pos (Finset.mem_singleton_self i)]
        refine ofData_eq rfl hlr.symm (hw.trans (funext fun t => ?_)) (by simp [b, hg])
        rcases eq_or_ne t i with rfl | ht <;> simp [b, SlicePure.raise, PureElement.idem, *]
      rw [differential_basisElem, show b.gens = {i} from rfl, Finset.sum_singleton, hd, ofOption,
        coeff_eq, toFinsupp_basisElem, Finsupp.single_eq_same, one_smul, letterMap]
      congr 1
      rw [PureElement.partner, if_pos hbL, hv₀]
      congr 1
      · funext t
        rcases eq_or_ne t i with rfl | ht <;>
          simp [b, PureElement.totalWeight, PureElement.idem, *]
      · simp [b, PureElement.idem]
    · rw [if_neg hiS]
      exact Finset.sum_eq_zero fun b hb => by_contra fun h => hiS (hC b hb h).1
  -- the two shifts
  have hP : ∑ p ∈ letters ×ˢ letters,
      coeff (basisElem p.1 * basisElem p.2) a • (letterMap p.1 * letterMap p.2) = ofOption v₀ := by
    have hshape : ∀ p : PureElement m k S × PureElement m k S, p ∈ letters ×ˢ letters →
        coeff (basisElem p.1 * basisElem p.2) a • (letterMap p.1 * letterMap p.2) ≠ 0 →
        p.1.left = x ∧ p.1.weight = Pi.single i 1 ∧ p.1.gens = ∅ ∧ p.2.left = p.1.right ∧
          p.2.right = x ∧ p.2.weight = Pi.single i 1 ∧ p.2.gens = ∅ := by
      rintro ⟨b, c⟩ hp hne
      rw [Finset.mem_product, mem_letters, mem_letters] at hp
      obtain ⟨-, hm, -⟩ := term_ne_zero hne
      obtain ⟨hbc, -, hl, hr, hW, hG⟩ := of_mul_eq_some hm
      simp only at hp hbc hl hr hW hG ⊢
      rw [hg, eq_comm, Finset.union_eq_empty] at hG
      obtain ⟨j, -, -, hb⟩ := hp.1.shape
      obtain ⟨l, -, -, hc⟩ := hp.2.shape
      simp only [hG.1, hG.2, Finset.singleton_ne_empty, eq_comm (a := (∅ : Finset ℕ)), and_false,
        and_true, or_false] at hb hc
      rw [hw] at hW
      have hj := congrFun hW j
      have hl' := congrFun hW l
      have hji : j = i := by
        by_contra e
        rcases hb with hb | hb <;> simp [hb, e] at hj <;> omega
      have hli : l = i := by
        by_contra e
        rcases hc with hc | hc <;> simp [hc, e] at hl'
      subst hji hli
      refine ⟨hl.symm, ?_, hG.1, hbc.symm, by rw [← hr, ← hlr], ?_, hG.2⟩
      all_goals rcases hb with hb | hb <;> rcases hc with hc | hc <;> simp [hb, hc] at hj ⊢
    cases hv : v₀ with
    | none =>
      refine Finset.sum_eq_zero fun p hp => by_contra fun hne => ?_
      obtain ⟨-, -, u, v, w, hu, hv', hw'⟩ := term_ne_zero hne
      obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hshape p hp hne
      obtain ⟨-, -, hl, hr, hW, hG⟩ := of_mul_eq_some hw'
      obtain ⟨-, hul, -, huW, huJ⟩ := data_of_partner hu
      obtain ⟨-, -, hvr, hvW, hvJ⟩ := data_of_partner hv'
      have : v₀ = some w := by
        refine ofData_eq (by rw [hl, hul, e1]) (by rw [hr, hvr, e5]) ?_ ?_
        · rw [hW, huW, hvW]
          funext t
          rcases eq_or_ne t i with rfl | ht <;>
            simp [PureElement.totalWeight, *]
        · rw [hG, huJ, hvJ, e2, e6, hfilter]
          simp
      rw [hv] at this
      cases this
    | some w =>
      obtain ⟨hwl, hwr, hwW, hwJ⟩ := data_of_ofData hv
      have hx1 : ind x.1 (i - 1) + ind x.1 i = 1 := by
        have := ind_le_one x.1 (i - 1)
        have := ind_le_one x.1 i
        have hA : ¬ (ind x.1 i = 0 ∧ ind x.1 (i - 1) = 0) := fun h => by
          have := a.admits.lt_two_of_free hi.1 hi.2 h.1 h.2
          simp [hw] at this
        have hB : ¬ (ind x.1 i = 1 ∧ ind x.1 (i - 1) = 1) := fun h => by
          have h1 := x.ind_compl hi.2
          have h2 := x.ind_compl (a := i - 1) (by omega)
          have := w.admits.lt_two_of_free hi.1 hi.2 (by rw [hwl]; omega) (by rw [hwl]; omega)
          simp [hwW] at this
        omega
      obtain ⟨y₀, hy₀, hcard, hoff, hon⟩ := exists_moved hi.1 hi.2 x.le hx1
      let y : IdemState m k := ⟨y₀, Finset.mem_powersetCard.2 ⟨fun a ha => Finset.mem_range.2 (by
        have := hy₀ a ha; omega), hcard.trans x.card⟩⟩
      have h1 := isAllowed_single_one (S := S) (x := x) (y := y) hi.1 hi.2 hx1 hoff hon
      let b : PureElement m k S :=
        ⟨x, y, Pi.single i 1, ∅, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2⟩
      have hbL : ∀ q : PureElement m k S, q.weight = Pi.single i 1 → q.gens = ∅ → q.IsLetter :=
        fun q h h' => ⟨i, Or.inl (by simp [PureElement.totalWeight, h, h']), fun t ht => by
          simp [PureElement.totalWeight, h, h', ht]⟩
      have h2 := isAllowed_single_one (S := Finset.Icc 1 m \ S) (x := x.compl) (y := y.compl)
        hi.1 hi.2 (by rw [x.ind_compl hi.2, x.ind_compl (a := i - 1) (by omega)]; omega)
        (fun t ht => by
          rw [IdemState.countFrom_compl, IdemState.countFrom_compl]
          have := hoff t ht
          show _ - countFrom y₀ t = _
          omega)
        (by
          rw [IdemState.countFrom_compl, IdemState.countFrom_compl, x.ind_compl hi.2]
          show _ - countFrom y₀ i = _
          omega)
      let u : PureElement m (m + 1 - k) (Finset.Icc 1 m \ S) :=
        ⟨x.compl, y.compl, Pi.single i 1, ∅, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2⟩
      have hsh : (fun t => if (Pi.single i 1 : ℕ → ℕ) t = 2 then 0 else
          (Pi.single i 1 : ℕ → ℕ) t) = Pi.single i 1 := funext fun t => by
        rcases eq_or_ne t i with rfl | ht <;> simp [*]
      have hu : b.partner = some u := partner_eq (hbL b rfl rfl) rfl rfl
        (by simpa [b, PureElement.totalWeight] using hsh.symm)
        ((if_neg (show ¬ (1 : ℕ) = 2 by omega)).symm.trans (hfilter 1).symm)
      have hv' : b.opposite.partner = some u.opposite := partner_eq (hbL _ rfl rfl) rfl rfl
        (by simpa [b, PureElement.opposite, PureElement.totalWeight] using hsh.symm)
        ((if_neg (show ¬ (1 : ℕ) = 2 by omega)).symm.trans (hfilter 1).symm)
      have h11 : (fun t => (Pi.single i 1 : ℕ → ℕ) t + (Pi.single i 1 : ℕ → ℕ) t) =
          Pi.single i 2 := funext fun t => by
        rcases eq_or_ne t i with rfl | ht <;> simp [*]
      have hm : mul b b.opposite = some a := by
        rw [PureElement.mul, if_pos ⟨rfl, Finset.disjoint_empty_left _⟩]
        exact ofData_eq rfl hlr.symm (hw.trans h11.symm) (by simp [b, PureElement.opposite, hg])
      have hm' : mul u u.opposite = some w := by
        rw [PureElement.mul, if_pos ⟨rfl, Finset.disjoint_empty_left _⟩]
        exact ofData_eq hwl hwr (hwW.trans h11.symm) (by simp [u, PureElement.opposite, hwJ])
      rw [Finset.sum_eq_single (b, b.opposite) (fun p hp hne => by_contra fun h => by
          obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := hshape p hp h
          have hy : p.1.right = y := by
            refine IdemState.ext_countFrom fun t => ?_
            have hmn := p.1.min_le t
            have hpar := p.1.parity t
            rw [e1] at hmn hpar
            show _ = countFrom y₀ t
            rcases eq_or_ne t i with rfl | ht
            · rw [e2, Pi.single_eq_same, Nat.cast_one] at hmn hpar
              rw [Int.even_iff] at hpar
              rw [abs_le] at hmn
              have hcl : Close x.1 p.1.right.1 := e1 ▸ p.1.admits.close
              rcases (show countFrom x.1 t - countFrom p.1.right.1 t = 1 ∨
                  countFrom x.1 t - countFrom p.1.right.1 t = -1 by omega) with hg1 | hg1
              · have := hcl.ind_of_gap_eq_one hi.1 (by omega)
                omega
              · have := hcl.symm.ind_of_gap_eq_one hi.1 (by omega)
                omega
            · rw [e2, Pi.single_eq_of_ne ht, Nat.cast_zero, abs_nonpos_iff] at hmn
              have := hoff t ht
              omega
          refine hne (Prod.ext (PureElement.ext e1 hy e2 e3)
            (PureElement.ext (e4.trans hy) e5 e6 e7)))
        (fun h => absurd (Finset.mem_product.2 ⟨mem_letters.2 (hbL b rfl rfl),
          mem_letters.2 (hbL _ rfl rfl)⟩) h), term_eq hm hu hv' hm', ofOption]
  rw [hL, hD, hP]
  split
  · exact (ZModModule.add_self _).symm
  · exact (zero_add _).symm

/-- The Maurer–Cartan equation of the canonical bimodule: the differential of a partner is the
sum of the partners of the letters whose differential contains the element and of the products
of the partners of two letters whose product contains it. -/
theorem differential_letterMap (a : PureElement m k S) :
    differential (letterMap a) =
      ∑ b ∈ letters, coeff (differential (basisElem b)) a • letterMap b +
        ∑ p ∈ letters ×ˢ letters,
          coeff (basisElem p.1 * basisElem p.2) a • (letterMap p.1 * letterMap p.2) := by
  classical
  by_cases hA : ∃ i, a.weight = Pi.single i 2 ∧ a.gens = ∅
  · obtain ⟨i, hw, hg⟩ := hA
    exact differential_letterMap_variable hw hg
  push Not at hA
  have hL : differential (letterMap a) = 0 := by
    cases hu : a.partner with
    | none => simp [letterMap, hu, ofOption]
    | some u =>
      obtain ⟨ha, -, -, -, huJ⟩ := data_of_partner hu
      rw [letterMap, hu, ofOption, differential_basisElem, huJ]
      refine Finset.sum_eq_zero fun j hj => absurd (Finset.mem_filter.1 hj).2 ?_
      obtain ⟨i, -, -, ⟨hw, -⟩ | ⟨hw, hg⟩ | ⟨hw, -⟩⟩ := ha.shape
      · rcases eq_or_ne j i with rfl | e <;> simp [*]
      · exact absurd hg (hA i hw).ne_empty
      · rcases eq_or_ne j i with rfl | e <;> simp [*]
  have hD : ∑ b ∈ letters, coeff (differential (basisElem b)) a • letterMap b = 0 := by
    refine Finset.sum_eq_zero fun b hb => by_contra fun hne => ?_
    have hne' := left_ne_zero_of_smul hne
    obtain ⟨j, -, -, ⟨-, hbg⟩ | ⟨-, hbg⟩ | ⟨hbw, hbg⟩⟩ := (mem_letters.1 hb).shape
    iterate 2
      rw [differential_basisElem, hbg, Finset.sum_empty] at hne'
      exact hne' (by simp [coeff_eq])
    rw [differential_basisElem, hbg, Finset.sum_singleton] at hne'
    obtain ⟨-, hd⟩ := coeff_ofOption_eq_one hne'
    rw [PureElement.deriv, hbg, if_pos (Finset.mem_singleton_self j)] at hd
    obtain ⟨-, -, hW, hG⟩ := data_of_ofData hd
    refine (hA j (hW.trans (funext fun t => ?_))).ne_empty (by simp [hG])
    rcases eq_or_ne t j with rfl | e <;> simp [SlicePure.raise, *]
  rw [hL, hD, zero_add]
  -- pairs with a nonzero term, exchanged
  set f : PureElement m k S × PureElement m k S →
      SliceAlgebra m (m + 1 - k) (Finset.Icc 1 m \ S) := fun p =>
    coeff (basisElem p.1 * basisElem p.2) a • (letterMap p.1 * letterMap p.2) with hf
  have key : ∀ p ∈ (letters ×ˢ letters).filter (f · ≠ 0),
      ∃ p' ∈ (letters ×ˢ letters).filter (f · ≠ 0), Swapped a p p' ∧ f p' = f p ∧ p' ≠ p := by
    rintro ⟨b, c⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, mem_letters, mem_letters] at hp
    obtain ⟨⟨(hb : b.IsLetter), (hc : c.IsLetter)⟩, hne⟩ := hp
    obtain ⟨-, (hm : mul b c = some a), u, v, w, (hu : b.partner = some u),
      (hv : c.partner = some v), huv⟩ := term_ne_zero hne
    obtain ⟨hbc, hd, hl, hr, hW, hG⟩ := of_mul_eq_some hm
    obtain ⟨-, hul, hur, huW, huJ⟩ := data_of_partner hu
    obtain ⟨-, hvl, hvr, hvW, hvJ⟩ := data_of_partner hv
    obtain ⟨-, hd', hl', hr', -, -⟩ := of_mul_eq_some huv
    obtain ⟨i, hi, him, hbs⟩ := hb.shape
    obtain ⟨j, hj, hjm, hcs⟩ := hc.shape
    have hbz : ∀ t, t ≠ i → countFrom b.left.1 t = countFrom b.right.1 t := fun t ht => by
      have h1 := b.min_le t
      rcases hbs with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
        rw [e, Pi.single_eq_of_ne ht, Nat.cast_zero, abs_nonpos_iff] at h1 <;> omega
    have hcz : ∀ t, t ≠ j → countFrom c.left.1 t = countFrom c.right.1 t := fun t ht => by
      have h1 := c.min_le t
      rcases hcs with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;>
        rw [e, Pi.single_eq_of_ne ht, Nat.cast_zero, abs_nonpos_iff] at h1 <;> omega
    have hsame : i = j → c.weight = Pi.single j 1 → b.weight ≠ Pi.single j 1 := by
      rintro rfl hc1 hb1
      have hbg : b.gens = ∅ := by
        rcases hbs with ⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩
        exacts [e, e, absurd (congrFun (hb1.symm.trans e) i) (by simp)]
      have hcg : c.gens = ∅ := by
        rcases hcs with ⟨-, e⟩ | ⟨-, e⟩ | ⟨e, -⟩
        exacts [e, e, absurd (congrFun (hc1.symm.trans e) i) (by simp)]
      refine (hA i (hW.trans (funext fun t => ?_))).ne_empty (by simp [hG, hbg, hcg])
      rcases eq_or_ne t i with rfl | e <;> simp [*]
    have hgap : countFrom c.left.1 j - countFrom c.right.1 j = 0 ∨
        (1 ≤ j ∧ j ≤ m ∧ countFrom c.left.1 j - countFrom c.right.1 j =
          countFrom a.left.1 j - countFrom a.right.1 j) := by
      by_cases h0 : countFrom c.left.1 j = countFrom c.right.1 j
      · exact Or.inl (by omega)
      refine Or.inr ⟨hj, hjm, ?_⟩
      have hc1 : c.weight = Pi.single j 1 := by
        have h1 := c.min_le j
        have h2 := c.parity j
        have h3 := abs_le.1 (c.admits.close.abs_gap_le j)
        rcases hcs with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
        · exact e
        all_goals
          rw [e, Pi.single_eq_same, Int.even_iff] at h2
          push_cast at h2
          omega
      have hbj : countFrom b.left.1 j = countFrom b.right.1 j := by
        rcases eq_or_ne i j with rfl | e
        · have hb1 := hsame rfl hc1
          have h2 := b.parity i
          have h3 := abs_le.1 (b.admits.close.abs_gap_le i)
          rcases hbs with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
          · exact absurd e hb1
          all_goals
            rw [e, Pi.single_eq_same, Int.even_iff] at h2
            push_cast at h2
            omega
        · exact hbz j (Ne.symm e)
      rw [hl, hr, hbj, hbc]
    have hclose' : Close a.left.compl.1 a.right.compl.1 := by
      have := w.admits.close
      rwa [hl', hr', hul, hvr, ← hl, ← hr] at this
    obtain ⟨y, hy⟩ := exists_intermediate
      (e := fun t => countFrom c.left.1 t - countFrom c.right.1 t) a.admits.close hclose'
      (fun t ht => by rw [hcz t ht, sub_self]) hgap
    obtain ⟨c', b', hm', e1, e2, e3, e4, e5, e6, e7, e8⟩ := exists_swap hm y hy
    obtain ⟨v', u', hm'', f1, f2, f3, f4, f5, f6, f7, f8⟩ := exists_swap huv y.compl fun t => by
      rw [hl', hul, hvl, hvr, IdemState.countFrom_compl, IdemState.countFrom_compl,
        IdemState.countFrom_compl, IdemState.countFrom_compl, hy t, hl]
      ring
    have hT : ∀ (p q : PureElement m k S), p.weight = q.weight → p.gens = q.gens →
        q.IsLetter → p.IsLetter := fun p q h h' hq => by
      have : p.totalWeight = q.totalWeight := funext fun t => by
        simp [PureElement.totalWeight, h, h']
      simpa only [PureElement.IsLetter, this] using hq
    have hcL : c'.IsLetter := hT c' c e3 e4 hc
    have hbL : b'.IsLetter := hT b' b e7 e8 hb
    have hv' : c'.partner = some v' := partner_eq hcL
      (by rw [f1, hl', hul, e1, hl]) (by rw [f2, e2])
      (by rw [f3, hvW]; funext t; simp [PureElement.totalWeight, e3, e4])
      (by rw [f4, hvJ, e3])
    have hu' : b'.partner = some u' := partner_eq hbL
      (by rw [f5, e5]) (by rw [f6, hr', hvr, e6, hr])
      (by rw [f7, huW]; funext t; simp [PureElement.totalWeight, e7, e8])
      (by rw [f8, huJ, e7])
    have hfe : f (c', b') = f (b, c) := by
      rw [hf]
      exact (term_eq hm' hv' hu' hm'').trans (term_eq hm hu hv huv).symm
    refine ⟨(c', b'), ?_, ?_, hfe, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_product, mem_letters, mem_letters]
      exact ⟨⟨hcL, hbL⟩, hfe ▸ hne⟩
    · exact ⟨e1, e3, e4, e5.trans e2.symm, e6, e7, e8, fun t => by rw [e2]; exact hy t⟩
    · intro e
      rw [Prod.mk.injEq] at e
      have h3 : c.weight = b.weight := by rw [← e3, e.1]
      have h4 : c.gens = b.gens := by rw [← e4, e.1]
      rcases hbs with ⟨e', g'⟩ | ⟨e', g'⟩ | ⟨e', g'⟩
      · have hij : i = j := by
          rcases hcs with ⟨e'', -⟩ | ⟨e'', -⟩ | ⟨e'', -⟩
          all_goals
            by_contra hne
            have := congrFun ((h3.symm.trans e'').symm.trans e') i
            simp [hne] at this
        exact hsame hij (hij ▸ h3.trans e') (hij ▸ e')
      · -- two variables have partners with a common generator
        exact Finset.disjoint_left.1 hd'
          (show i ∈ u.gens by rw [huJ]; simp [e', hi, him])
          (show i ∈ v.gens by rw [hvJ, h3]; simp [e', hi, him])
      · exact Finset.disjoint_left.1 hd (show i ∈ b.gens by simp [g'])
          (show i ∈ c.gens by simp [h4, g'])
  choose g hg1 hg2 hg3 hg4 using key
  rw [← Finset.sum_filter_ne_zero]
  symm
  refine Finset.sum_involution g (fun p hp => ?_) (fun p hp _ => hg4 p hp)
    (fun p hp => hg1 p hp) fun p hp => ?_
  · show f p + f (g p hp) = 0
    rw [hg3 p hp]
    exact ZModModule.add_self _
  · obtain ⟨-, hm, -⟩ := term_ne_zero (Finset.mem_filter.1 hp).2
    exact Swapped.unique hm (hg2 p hp) (hg2 _ (hg1 p hp))

end SliceAlgebra

end BorderedKnot
