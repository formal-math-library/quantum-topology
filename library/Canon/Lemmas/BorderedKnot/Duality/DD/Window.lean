/-
Elements supported in a window of a slice.
-/
import Canon.Lemmas.BorderedKnot.Duality.DD.LocalModel
import Canon.Lemmas.BorderedKnot.Duality.DD.Tensor

/-!
# A window of a slice

The window of `w` points after the first `o` points of a slice sees a state as `w + 1` bits.  Two
states that agree outside it are joined by an element with weights in the window exactly when
the data are pure in the window, and such elements multiply and differentiate as their data do.

This file contains lemmas and auxiliary definitions for them only.

## Main results

* `BorderedKnot.DDWindow.place_ne_zero`, `BorderedKnot.DDWindow.place_eq_zero`: data that are
  pure in the window, and data that are not.
* `BorderedKnot.DDWindow.place_mul_place`: products.
-/

namespace BorderedKnot.DDWindow

open SliceState SliceAlgebra

/-- The bits of a state in the window after `o` points. -/
def bitsAt (o w : ℕ) (u : Finset ℕ) : List Bool :=
  (List.range (w + 1)).map fun a => decide (o + a ∈ u)

/-- The upward points of a slice in the window. -/
def upAt (o w : ℕ) (S : Finset ℕ) : List Bool :=
  (List.range w).map fun s => decide (o + s + 1 ∈ S)

/-- Two states agree outside the window. -/
def SameOutside (o w : ℕ) (x y : Finset ℕ) : Prop :=
  ∀ a, a < o ∨ o + w < a → (a ∈ x ↔ a ∈ y)

/-- Weights in the window as weights of the slice. -/
def spreadWt (o w : ℕ) (T : List ℕ) (t : ℕ) : ℕ :=
  if o < t ∧ t ≤ o + w then wtAt T (t - o) else 0

/-- A set in the window as a set of points of the slice. -/
def spreadGens (o w : ℕ) (J : List Bool) : Finset ℕ :=
  (Finset.Icc (o + 1) (o + w)).filter fun t => genAt J (t - o)

/-- The element between two states with data in the window. -/
noncomputable def place {m k : ℕ} {S : Finset ℕ} (o w : ℕ) (x y : IdemState m k) (T : List ℕ)
    (J : List Bool) : SliceAlgebra m k S :=
  elemOf x y (spreadWt o w T) (spreadGens o w J)

variable {m k o w : ℕ} {S : Finset ℕ}

theorem bit_bitsAt (u : Finset ℕ) (a : ℕ) :
    bit (bitsAt o w u) a = decide (a ≤ w ∧ o + a ∈ u) := by
  by_cases h : a ≤ w
  · simp [bit, bitsAt, List.getD_eq_getElem?_getD, h, Nat.lt_succ_of_le h]
  · simp [bit, bitsAt, List.getD_eq_getElem?_getD, h, Nat.not_lt.2 (not_le.1 h)]

theorem genAt_map_range (f : ℕ → Bool) {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ w) :
    genAt ((List.range w).map f) t = f (t - 1) := by
  simp [genAt, List.getD_eq_getElem?_getD, show t - 1 < w by omega, show t ≠ 0 by omega]

theorem wtAt_map_range (f : ℕ → ℕ) {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ w) :
    wtAt ((List.range w).map f) t = f (t - 1) := by
  simp [wtAt, List.getD_eq_getElem?_getD, show t - 1 < w by omega, show t ≠ 0 by omega]

theorem genAt_upAt {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ w) :
    genAt (upAt o w S) t = decide (o + t ∈ S) := by
  rw [upAt, genAt_map_range _ h1 h2, show o + (t - 1) + 1 = o + t by omega]

theorem mem_spreadGens {J : List Bool} {t : ℕ} :
    t ∈ spreadGens o w J ↔ o < t ∧ t ≤ o + w ∧ genAt J (t - o) = true := by
  simp [spreadGens, and_assoc]

/-- The number of occupied intervals of a window from one of them on. -/
theorem count_bitsAt (u : Finset ℕ) (a : ℕ) :
    count w (bitsAt o w u) a = (u.filter fun t => o + a ≤ t ∧ t ≤ o + w).card := by
  have h : count w (bitsAt o w u) a =
      ((Finset.range (w + 1)).filter fun t => a ≤ t ∧ o + t ∈ u).card := by
    rw [count, ← List.toFinset_range, ← List.toFinset_card_of_nodup
      (List.nodup_range.filter _), List.toFinset_filter]
    refine congrArg Finset.card (Finset.filter_congr fun t ht => ?_)
    rw [List.mem_toFinset, List.mem_range] at ht
    simp [bit_bitsAt, Nat.le_of_lt_succ ht]
  rw [h]
  refine Finset.card_nbij' (o + ·) (· - o) (fun t ht => ?_) (fun t ht => ?_) (fun t _ => ?_)
    fun t ht => ?_
  all_goals simp only [Finset.mem_range, Finset.coe_filter, Set.mem_ofPred_eq] at *
  · exact ⟨ht.2.2, by omega, by omega⟩
  · exact ⟨by omega, by omega, by rw [Nat.add_sub_cancel' (by omega)]; exact ht.1⟩
  · omega
  · omega

/-- The counts of a state in the window. -/
theorem countFrom_add (u : Finset ℕ) {a : ℕ} (ha : a ≤ w + 1) :
    countFrom u (o + a) = count w (bitsAt o w u) a + countFrom u (o + w + 1) := by
  rw [count_bitsAt, countFrom, countFrom, ← Nat.cast_add]
  norm_cast
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_union]
    by_cases htu : t ∈ u <;> simp [htu]
    omega
  · rw [Finset.disjoint_left]
    simp only [Finset.mem_filter]
    intro t h1 h2
    omega

/-- States that agree outside a window count alike above it. -/
theorem SameOutside.countFrom_above {x y : Finset ℕ} (h : SameOutside o w x y) {t : ℕ}
    (ht : o + w < t) : countFrom x t = countFrom y t := by
  have : x.filter (t ≤ ·) = y.filter (t ≤ ·) := by
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun e => ⟨(h a (Or.inr (by omega))).1 e.1, e.2⟩,
      fun e => ⟨(h a (Or.inr (by omega))).2 e.1, e.2⟩⟩
  rw [countFrom, countFrom, this]

variable {x y : IdemState m k}

/-- States that agree outside a window count alike below it. -/
theorem SameOutside.countFrom_below (h : SameOutside o w x.1 y.1) {t : ℕ} (ht : t ≤ o) :
    countFrom x.1 t = countFrom y.1 t := by
  have key : x.1.filter (¬ t ≤ ·) = y.1.filter (¬ t ≤ ·) := by
    ext a
    simp only [Finset.mem_filter]
    exact ⟨fun e => ⟨(h a (Or.inl (by omega))).1 e.1, e.2⟩,
      fun e => ⟨(h a (Or.inl (by omega))).2 e.1, e.2⟩⟩
  have hx := Finset.card_filter_add_card_filter_not (s := x.1) (t ≤ ·)
  have hy := Finset.card_filter_add_card_filter_not (s := y.1) (t ≤ ·)
  rw [key, x.card] at hx
  rw [y.card] at hy
  simp only [countFrom]
  omega

/-- States that agree outside a window have equally many intervals in it. -/
theorem SameOutside.count_zero (h : SameOutside o w x.1 y.1) :
    count w (bitsAt o w x.1) 0 = count w (bitsAt o w y.1) 0 := by
  have h1 := countFrom_add (o := o) (w := w) x.1 (Nat.zero_le _)
  have h2 := countFrom_add (o := o) (w := w) y.1 (Nat.zero_le _)
  rw [add_zero, h.countFrom_below le_rfl, h.countFrom_above (show o + w < o + w + 1 by omega)]
    at h1
  rw [add_zero] at h2
  omega

/-- The gap of two states that agree outside a window, inside it. -/
theorem SameOutside.gap_eq (h : SameOutside o w x.1 y.1) {a : ℕ} (ha : a ≤ w + 1) :
    countFrom x.1 (o + a) - countFrom y.1 (o + a) =
      (count w (bitsAt o w x.1) a : ℤ) - count w (bitsAt o w y.1) a := by
  rw [countFrom_add x.1 ha, countFrom_add y.1 ha,
    h.countFrom_above (show o + w < o + w + 1 by omega)]
  ring

/-- Closeness is seen in the window. -/
theorem SameOutside.close_iff (h : SameOutside o w x.1 y.1) :
    Close x.1 y.1 ↔ isClose w (bitsAt o w x.1) (bitsAt o w y.1) = true := by
  simp only [isClose, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Close]
  constructor
  · intro hc a ha
    have hab := h.countFrom_above (show o + w < o + w + 1 by omega)
    have h1 := hc (o + a)
    rw [add_assoc, countFrom_add x.1 (show a + 1 ≤ w + 1 by omega),
      countFrom_add y.1 (show a + 1 ≤ w + 1 by omega), countFrom_add x.1 ha.le,
      countFrom_add y.1 ha.le, hab] at h1
    omega
  · intro hc a
    have hmono : ∀ u : Finset ℕ, countFrom u (a + 1) ≤ countFrom u a := fun u => by
      have := countFrom_eq_succ_add_ind u a
      have : 0 ≤ ind u a := by unfold ind; split <;> omega
      omega
    by_cases h1 : a + 1 ≤ o
    · rw [h.countFrom_below h1, h.countFrom_below (show a ≤ o by omega)]
      exact ⟨hmono _, hmono _⟩
    by_cases h2 : o + w < a
    · rw [h.countFrom_above h2, h.countFrom_above (show o + w < a + 1 by omega)]
      exact ⟨hmono _, hmono _⟩
    obtain ⟨b, rfl⟩ : ∃ b, a = o + b := ⟨a - o, by omega⟩
    have hb := hc b (by omega)
    have hab := h.countFrom_above (show o + w < o + w + 1 by omega)
    rw [add_assoc, countFrom_add x.1 (show b + 1 ≤ w + 1 by omega),
      countFrom_add y.1 (show b + 1 ≤ w + 1 by omega), countFrom_add x.1 (show b ≤ w + 1 by omega),
      countFrom_add y.1 (show b ≤ w + 1 by omega), hab]
    omega

/-- Runs of full weights are seen in the window. -/
theorem SameOutside.vanishes_iff (h : SameOutside o w x.1 y.1) (hw : o + w ≤ m) (T : List ℕ)
    (J : List Bool) :
    Vanishes m x.1 y.1 (fun t => spreadWt o w T t - if t ∈ spreadGens o w J then 2 else 0) ↔
      isClose w (bitsAt o w x.1) (bitsAt o w y.1) = false ∨
        hasRun w (bitsAt o w x.1) (bitsAt o w y.1) T J = true := by
  rw [Vanishes, h.close_iff, Bool.not_eq_true]
  refine or_congr_right ?_
  have hgen : ∀ a, 1 ≤ a → a ≤ w → (o + a ∈ spreadGens o w J ↔ genAt J a = true) :=
    fun a h1 h2 => by
      rw [mem_spreadGens, Nat.add_sub_cancel_left]
      exact ⟨fun e => e.2.2, fun e => ⟨by omega, by omega, e⟩⟩
  simp only [hasRun, List.any_eq_true, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, Bool.and_eq_false_imp,
    decide_eq_false_iff_not, bit_bitsAt, Finset.mem_inter]
  constructor
  · rintro ⟨i, j, hij, hjm, hi, hj, hrun⟩
    have hpos : ∀ t, i < t → t ≤ j → o < t ∧ t ≤ o + w := fun t h1 h2 => by
      by_contra hc
      have := (hrun t h1 h2).2
      simp [spreadWt, hc] at this
    have h1 := hpos (i + 1) (by omega) (by omega)
    have h2 := hpos j hij le_rfl
    obtain ⟨a, rfl⟩ : ∃ a, i = o + a := ⟨i - o, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, j = o + b := ⟨j - o, by omega⟩
    refine ⟨a, by omega, b, by omega, ⟨⟨by omega, fun e1 e2 => hi ⟨e1.2, e2.2⟩⟩,
      fun e1 e2 => hj ⟨e1.2, e2.2⟩⟩, fun t ht => ?_⟩
    by_cases hd : a < t ∧ t ≤ b
    · obtain ⟨he, hW⟩ := hrun (o + t) (by omega) (by omega)
      have hg := h.gap_eq (show t ≤ w + 1 by omega)
      simp only [spreadWt, show o < o + t ∧ o + t ≤ o + w by omega, and_self, if_true,
        Nat.add_sub_cancel_left, hgen t (by omega) (by omega)] at hW
      exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl fun e => fun e' => hd ⟨e, e'⟩
  · rintro ⟨a, ha, b, hb, ⟨⟨hab, hi⟩, hj⟩, hrun⟩
    refine ⟨o + a, o + b, by omega, by omega,
      fun e => hi ⟨by omega, e.1⟩ ⟨by omega, e.2⟩,
      fun e => hj ⟨by omega, e.1⟩ ⟨by omega, e.2⟩, fun t h1 h2 => ?_⟩
    obtain ⟨c, rfl⟩ : ∃ c, t = o + c := ⟨t - o, by omega⟩
    rcases hrun c (by omega) with hn | ⟨he, hW⟩
    · exact absurd (show c ≤ b by omega) (hn (by omega))
    have hg := h.gap_eq (show c ≤ w + 1 by omega)
    refine ⟨by omega, ?_⟩
    simp only [spreadWt, show o < o + c ∧ o + c ≤ o + w by omega, and_self, if_true,
      Nat.add_sub_cancel_left, hgen c (by omega) (by omega)]
    omega

/-- Whether data fit two states of a window, vanishing or not. -/
def fitsData (w : ℕ) (up x y : List Bool) (T : List ℕ) (J : List Bool) : Bool :=
  (List.range w).all fun s =>
    let t := s + 1
    let c := if genAt J t then 2 else 0
    let g := ((count w x t : ℤ) - count w y t).natAbs
    decide (c + g ≤ wtAt T t) && decide ((wtAt T t - c - g) % 2 = 0) &&
      (!genAt J t || genAt up t)

/-- Data fit in the window exactly when they fit in the slice. -/
theorem SameOutside.isData_iff (h : SameOutside o w x.1 y.1) (hw : o + w ≤ m) (T : List ℕ)
    (J : List Bool) :
    IsData S x y (spreadWt o w T) (spreadGens o w J) ↔
      fitsData w (upAt o w S) (bitsAt o w x.1) (bitsAt o w y.1) T J = true := by
  simp only [fitsData, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro hd s hs
    have hg := h.gap_eq (show s + 1 ≤ w + 1 by omega)
    have h1 := hd.min_le (o + (s + 1))
    have h2 := hd.parity (o + (s + 1))
    simp only [spreadWt, mem_spreadGens, show o < o + (s + 1) by omega,
      show o + (s + 1) ≤ o + w by omega, true_and, and_self, if_true, Nat.add_sub_cancel_left,
      hg] at h1 h2
    rw [Int.abs_eq_natAbs] at h1
    rw [Int.even_iff] at h2
    refine ⟨⟨by split_ifs at h1 ⊢ <;> omega, by split_ifs at h1 ⊢ <;> omega⟩, ?_⟩
    by_cases hJ : genAt J (s + 1) = true
    · have := Finset.mem_inter.1 (hd.gens_subset (mem_spreadGens.2 ⟨show o < o + (s + 1) by omega,
        by omega, by rwa [Nat.add_sub_cancel_left]⟩))
      exact Or.inr (by rw [genAt_upAt (by omega) (by omega)]; exact decide_eq_true this.1)
    · exact Or.inl (Bool.eq_false_iff.2 hJ)
  · intro hd
    have hzero : ∀ t, ¬ (o < t ∧ t ≤ o + w) → countFrom x.1 t = countFrom y.1 t := fun t ht => by
      by_cases h1 : t ≤ o
      · exact h.countFrom_below h1
      · exact h.countFrom_above (by omega)
    refine ⟨fun t => ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
    rotate_left 2
    · simp [spreadWt, show ¬ (o < t ∧ t ≤ o + w) by omega]
    · obtain ⟨h1, h2, h3⟩ := mem_spreadGens.1 ht
      obtain ⟨s, rfl⟩ : ∃ s, t = o + (s + 1) := ⟨t - o - 1, by omega⟩
      rw [Nat.add_sub_cancel_left] at h3
      have := (hd s (by omega)).2
      rw [h3, genAt_upAt (by omega) (by omega)] at this
      exact Finset.mem_inter.2 ⟨by simpa using this, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
    all_goals by_cases hin : o < t ∧ t ≤ o + w
    · obtain ⟨s, rfl⟩ : ∃ s, t = o + (s + 1) := ⟨t - o - 1, by omega⟩
      have := (hd s (by omega)).1.1
      simp only [spreadWt, mem_spreadGens, hin.1, hin.2, true_and, and_self, if_true,
        Nat.add_sub_cancel_left, h.gap_eq (show s + 1 ≤ w + 1 by omega), Int.abs_eq_natAbs]
      split_ifs at this ⊢ <;> omega
    · rw [hzero t hin, sub_self, abs_zero,
        if_neg fun e => hin ⟨(mem_spreadGens.1 e).1, (mem_spreadGens.1 e).2.1⟩]
      simp
    · obtain ⟨s, rfl⟩ : ∃ s, t = o + (s + 1) := ⟨t - o - 1, by omega⟩
      have := (hd s (by omega)).1
      simp only [spreadWt, hin, and_self, if_true, Nat.add_sub_cancel_left,
        h.gap_eq (show s + 1 ≤ w + 1 by omega), Int.even_iff]
      split_ifs at this <;> omega
    · simp [spreadWt, hin, hzero t hin]

/-- Data that are pure in the window. -/
theorem isPure_iff (up a b : List Bool) (T : List ℕ) (J : List Bool) :
    isPure w up a b T J = true ↔ count w a 0 = count w b 0 ∧ isClose w a b = true ∧
      fitsData w up a b T J = true ∧ hasRun w a b T J = false := by
  simp [isPure, fitsData, and_assoc]

/-- Data that are pure in the window give a pure element. -/
theorem place_ne_zero (h : SameOutside o w x.1 y.1) (hw : o + w ≤ m) {T : List ℕ} {J : List Bool}
    (hp : isPure w (upAt o w S) (bitsAt o w x.1) (bitsAt o w y.1) T J = true) :
    IsData S x y (spreadWt o w T) (spreadGens o w J) ∧
      ∃ p : PureElement m k S, place o w x y T J = basisElem p ∧ p.left = x ∧ p.right = y ∧
        p.totalWeight = spreadWt o w T ∧ p.gens = spreadGens o w J := by
  obtain ⟨-, hc, hf, hr⟩ := (isPure_iff _ _ _ _ _).1 hp
  have hd := (h.isData_iff hw T J).2 hf
  obtain ⟨m1, p1, s1⟩ := hd.monomial
  have hv : ¬ Vanishes m x.1 y.1
      (fun t => spreadWt o w T t - if t ∈ spreadGens o w J then 2 else 0) := by
    rw [h.vanishes_iff hw, hc, hr]
    simp
  refine ⟨hd, ⟨x, y, _, spreadGens o w J, m1, p1, s1, hd.gens_subset, hv⟩, ?_, rfl, rfl,
    funext fun t => ?_, rfl⟩
  · rw [place, elemOf, PureElement.ofData, dif_pos ⟨m1, p1, s1, hd.gens_subset, hv⟩]
    rfl
  · have := hd.min_le t
    have := abs_nonneg (countFrom x.1 t - countFrom y.1 t)
    simp only [PureElement.totalWeight]
    split_ifs <;> split_ifs at * <;> omega

/-- Data that fit and are not pure in the window give zero. -/
theorem place_eq_zero (h : SameOutside o w x.1 y.1) (hw : o + w ≤ m) {T : List ℕ} {J : List Bool}
    (hd : IsData S x y (spreadWt o w T) (spreadGens o w J))
    (hp : isPure w (upAt o w S) (bitsAt o w x.1) (bitsAt o w y.1) T J = false) :
    (place o w x y T J : SliceAlgebra m k S) = 0 := by
  classical
  rw [place, elemOf, PureElement.ofData, dif_neg]
  · rfl
  intro ha
  refine ha.2.2.2.2 ((h.vanishes_iff hw T J).2 ?_)
  by_contra hn
  simp only [not_or, Bool.not_eq_false, Bool.not_eq_true] at hn
  rw [(isPure_iff _ _ _ _ _).2 ⟨h.count_zero, hn.1, (h.isData_iff hw T J).1 hd, hn.2⟩] at hp
  cases hp

/-- Data that do not give a surviving element in the window give zero in the slice. -/
theorem place_eq_zero_of_not_isPure (h : SameOutside o w x.1 y.1) (hw : o + w ≤ m) {T : List ℕ}
    {J : List Bool}
    (hJ : ∀ t, (if t ∈ spreadGens o w J then 2 else 0) ≤ spreadWt o w T t)
    (hp : isPure w (upAt o w S) (bitsAt o w x.1) (bitsAt o w y.1) T J = false) :
    (place o w x y T J : SliceAlgebra m k S) = 0 := by
  classical
  by_cases ha : PureElement.IsAllowed m S x.1 y.1
      (fun t => spreadWt o w T t - if t ∈ spreadGens o w J then 2 else 0) (spreadGens o w J)
  · obtain ⟨h1, h2, h3, h4, -⟩ := ha
    refine place_eq_zero h hw ⟨fun t => ?_, fun t => ?_, fun t ht => ?_, h4⟩ hp
    all_goals have h0 := hJ t
    · have h := h1 t
      by_cases e : t ∈ spreadGens o w J
      all_goals simp only [e, if_true, if_false] at h h0 ⊢
      all_goals omega
    · have h := h2 t
      rw [Int.even_iff] at h ⊢
      by_cases e : t ∈ spreadGens o w J
      all_goals simp only [e, if_true, if_false] at h h0 ⊢
      all_goals omega
    · have := h3 t ht
      have hn : t ∉ spreadGens o w J := fun e => by
        have := Finset.mem_Icc.1 (Finset.mem_inter.1 (h4 e)).2
        omega
      simpa [hn] using this
  · rw [place, elemOf, PureElement.ofData, dif_neg ha]
    rfl

/-- An idempotent is given by zero data. -/
theorem place_zero (u : IdemState m k) :
    (place o w u u (List.replicate w 0) (noGens w) : SliceAlgebra m k S) =
      basisElem (PureElement.idem u) := by
  have h1 : spreadWt o w (List.replicate w 0) = fun _ => 0 := funext fun t => by
    simp [spreadWt, wtAt, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> simp
  have h2 : spreadGens o w (noGens w) = ∅ := Finset.eq_empty_of_forall_notMem fun t ht => by
    have := (mem_spreadGens.1 ht).2.2
    simp [noGens, genAt, List.getD_eq_getElem?_getD, List.getElem?_replicate] at this
    split_ifs at this <;> simp at this
  rw [place, elemOf, h1, h2]
  simp only [Finset.notMem_empty, if_false, Nat.sub_zero]
  exact congrArg ofOption (PureElement.ofData_self (PureElement.idem u))

/-- Turning an element with data round exchanges the states. -/
theorem opposite_place (T : List ℕ) (J : List Bool) :
    opposite (place o w x y T J : SliceAlgebra m k S) = place o w y x T J := by
  classical
  have hflip : ∀ {u v : IdemState m k}, PureElement.IsAllowed m S u.1 v.1
      (fun t => spreadWt o w T t - if t ∈ spreadGens o w J then 2 else 0) (spreadGens o w J) →
      PureElement.IsAllowed m S v.1 u.1
        (fun t => spreadWt o w T t - if t ∈ spreadGens o w J then 2 else 0) (spreadGens o w J) :=
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨fun t => abs_sub_comm (countFrom _ t) (countFrom _ t) ▸ h1 t,
      fun t => by have h := h2 t; rw [Int.even_iff] at h ⊢; omega, h3, h4, fun e => h5 e.symm⟩
  simp only [place, elemOf, PureElement.ofData]
  by_cases ha : PureElement.IsAllowed m S x.1 y.1
      (fun t => spreadWt o w T t - if t ∈ spreadGens o w J then 2 else 0) (spreadGens o w J)
  · rw [dif_pos ha, dif_pos (hflip ha)]
    exact extend_basisElem _ _
  · rw [dif_neg ha, dif_neg fun hb => ha (hflip hb)]
    exact map_zero opposite

theorem spreadWt_addWt (T T' : List ℕ) (t : ℕ) :
    spreadWt o w (addWt w T T') t = spreadWt o w T t + spreadWt o w T' t := by
  by_cases h : o < t ∧ t ≤ o + w
  · simp only [spreadWt, h, and_self, if_true]
    rw [addWt, wtAt_map_range _ (by omega) (by omega), Nat.sub_add_cancel (by omega)]
  · simp [spreadWt, h]

theorem spreadGens_unionGens (J J' : List Bool) :
    spreadGens o w (unionGens w J J') = spreadGens o w J ∪ spreadGens o w J' := by
  ext t
  by_cases h : o < t ∧ t ≤ o + w
  · simp only [Finset.mem_union, mem_spreadGens, h.1, h.2, true_and]
    rw [unionGens, genAt_map_range _ (by omega) (by omega), Nat.sub_add_cancel (by omega)]
    simp
  · simp only [Finset.mem_union, mem_spreadGens]
    exact ⟨fun e => absurd ⟨e.1, e.2.1⟩ h,
      fun e => e.elim (fun e => absurd ⟨e.1, e.2.1⟩ h) fun e => absurd ⟨e.1, e.2.1⟩ h⟩

theorem disjointGens_iff (J J' : List Bool) :
    disjointGens w J J' = true ↔ Disjoint (spreadGens o w J) (spreadGens o w J') := by
  rw [disjointGens, List.all_eq_true, Finset.disjoint_left]
  simp only [mem_spreadGens, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_imp]
  constructor
  · rintro hd t ⟨h1, h2, h3⟩ ⟨-, -, h4⟩
    have := hd (t - o - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    rw [this h3] at h4
    cases h4
  · intro hd s hs h1
    by_contra h2
    exact hd (a := o + (s + 1)) ⟨by omega, by omega, by rwa [Nat.add_sub_cancel_left]⟩
      ⟨by omega, by omega, by rw [Nat.add_sub_cancel_left]; simpa using h2⟩

variable {z : IdemState m k}

/-- Elements with data in the window multiply as their data do. -/
theorem place_mul_place {T T' : List ℕ} {J J' : List Bool}
    (h : IsData S x y (spreadWt o w T) (spreadGens o w J))
    (h' : IsData S y z (spreadWt o w T') (spreadGens o w J')) :
    (place o w x y T J * place o w y z T' J' : SliceAlgebra m k S) =
      if disjointGens w J J' then place o w x z (addWt w T T') (unionGens w J J') else 0 := by
  rw [place, place, h.elemOf_mul h']
  by_cases hd : disjointGens w J J' = true
  · rw [if_pos hd, if_pos ((disjointGens_iff J J').1 hd), place, spreadGens_unionGens,
      funext (spreadWt_addWt T T')]
  · rw [if_neg hd, if_neg fun e => hd ((disjointGens_iff J J').2 e)]

/-- The complementary bits. -/
theorem bitsAt_compl {u : Finset ℕ} (hw : o + w ≤ m) :
    bitsAt o w (Finset.range (m + 1) \ u) = complBits w (bitsAt o w u) := by
  refine List.map_congr_left fun a ha => ?_
  rw [List.mem_range] at ha
  simp [bit_bitsAt, show a ≤ w by omega, show o + a < m + 1 by omega]

end BorderedKnot.DDWindow
