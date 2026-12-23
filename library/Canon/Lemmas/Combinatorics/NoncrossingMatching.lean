import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting non-crossing perfect matchings

A non-crossing perfect matching of a finite linearly ordered set is a fixed-point-free involution
`g` with no two pairs interlaced: there are no `x < y < g x < g y`.  The number of such matchings
of a set with `2 n` elements is the Catalan number `catalan n`, and a set with an odd number of
elements has none.

The proof splits the matchings of a set with least element `a` according to the partner `b` of
`a`: the points strictly between `a` and `b` are matched among themselves, and so are the points
beyond `b`.

## Main results

* `NoncrossingMatching.splitEquiv`: the splitting, as an equivalence.
* `NoncrossingMatching.card_eq_count`: the number of matchings depends only on the number of
  points.
* `NoncrossingMatching.count_eq`: the count.
* `NoncrossingMatching.natCard_of_numbering`: the same count for the matchings of any finite type
  that are non-crossing with respect to a numbering of its points.
-/

namespace NoncrossingMatching

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- A map of a linearly ordered set to itself is a non-crossing perfect matching when it is an
involution without fixed points and no two of its pairs interlace. -/
def IsNoncrossing (g : α → α) : Prop :=
  (∀ x, g (g x) = x) ∧ (∀ x, g x ≠ x) ∧ ∀ x y, x < y → y < g x → g x < g y → False

/-- Conjugation by an order isomorphism preserves non-crossing perfect matchings. -/
theorem IsNoncrossing.conj {g : α → α} (hg : IsNoncrossing g) (e : α ≃o β) :
    IsNoncrossing (fun y => e (g (e.symm y))) := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨fun y => by simp [h1], fun y h => h2 (e.symm y) ?_, fun x y hxy hy hxy' => ?_⟩
  · simpa using congrArg e.symm h
  · refine h3 (e.symm x) (e.symm y) (e.symm.lt_iff_lt.mpr hxy) ?_ ?_
    · have := e.symm.lt_iff_lt.mpr hy
      simpa using this
    · have := e.symm.lt_iff_lt.mpr hxy'
      simpa using this

/-- The non-crossing perfect matchings of two order-isomorphic sets correspond. -/
def congr (e : α ≃o β) : {g : α → α // IsNoncrossing g} ≃ {g : β → β // IsNoncrossing g} where
  toFun g := ⟨fun y => e (g.1 (e.symm y)), g.2.conj e⟩
  invFun g := ⟨fun x => e.symm (g.1 (e x)), by simpa using g.2.conj e.symm⟩
  left_inv g := by ext x; simp
  right_inv g := by ext y; simp

section Split

variable {a b : α}

/-- If the least point `a` is matched with `b`, a point strictly between them is matched with
a point strictly between them. -/
theorem IsNoncrossing.mem_Ioo {g : α → α} (hg : IsNoncrossing g) (ha : ∀ x, a ≤ x)
    (hab : g a = b) {x : α} (hx : x ∈ Set.Ioo a b) : g x ∈ Set.Ioo a b := by
  obtain ⟨h1, h2, h3⟩ := hg
  have hba : g b = a := by rw [← hab, h1]
  have hxa : g x ≠ a := fun h => by
    have : x = b := by rw [← h1 x, h, hab]
    exact absurd hx.2 (by rw [this]; exact lt_irrefl _)
  have hxb : g x ≠ b := fun h => by
    have : x = a := by rw [← h1 x, h, hba]
    exact absurd hx.1 (by rw [this]; exact lt_irrefl _)
  refine ⟨lt_of_le_of_ne (ha _) (Ne.symm hxa), ?_⟩
  by_contra hlt
  have hgt : b < g x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxb)
  exact h3 a x hx.1 (by rw [hab]; exact hx.2) (by rw [hab]; exact hgt)

/-- If the least point `a` is matched with `b`, a point beyond `b` is matched with a point
beyond `b`. -/
theorem IsNoncrossing.mem_Ioi {g : α → α} (hg : IsNoncrossing g) (ha : ∀ x, a ≤ x)
    (hab : g a = b) {x : α} (hx : x ∈ Set.Ioi b) : g x ∈ Set.Ioi b := by
  have h1 := hg.1
  have hba : g b = a := by rw [← hab, h1]
  have hx' : b < x := hx
  have hxa : g x ≠ a := fun h => by
    have : x = b := by rw [← h1 x, h, hab]
    exact absurd hx' (by rw [this]; exact lt_irrefl _)
  have hxb : g x ≠ b := fun h => by
    have : x = a := by rw [← h1 x, h, hba]
    exact absurd (lt_of_le_of_lt (ha b) hx') (by rw [this]; exact lt_irrefl _)
  by_contra hlt
  have hlt' : g x < b := lt_of_le_of_ne (not_lt.mp hlt) hxb
  have hmem : g x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne (ha _) (Ne.symm hxa), hlt'⟩
  have := (hg.mem_Ioo ha hab hmem).2
  rw [h1] at this
  exact absurd this (not_lt.mpr hx'.le)

/-- The matching that joins `a` with `b` and is given by `g₁` between them and by `g₂` beyond
`b`. -/
def glue (a b : α) (g₁ : Set.Ioo a b → Set.Ioo a b) (g₂ : Set.Ioi b → Set.Ioi b) : α → α :=
  fun x => if x = a then b else if x = b then a else
    if h : x ∈ Set.Ioo a b then (g₁ ⟨x, h⟩ : α) else
      if h' : x ∈ Set.Ioi b then (g₂ ⟨x, h'⟩ : α) else x

variable (g₁ : Set.Ioo a b → Set.Ioo a b) (g₂ : Set.Ioi b → Set.Ioi b)

/-- The glued matching sends `a` to `b`. -/
theorem glue_left : glue a b g₁ g₂ a = b := by simp [glue]

/-- The glued matching sends `b` to `a`. -/
theorem glue_right (hab : a < b) : glue a b g₁ g₂ b = a := by simp [glue, hab.ne']

/-- Strictly between `a` and `b` the glued matching is `g₁`. -/
theorem glue_of_mem_Ioo {x : α} (h : x ∈ Set.Ioo a b) : glue a b g₁ g₂ x = g₁ ⟨x, h⟩ := by
  simp [glue, h.1.ne', h.2.ne, h]

/-- Beyond `b` the glued matching is `g₂`. -/
theorem glue_of_mem_Ioi (hab : a < b) {x : α} (h : x ∈ Set.Ioi b) :
    glue a b g₁ g₂ x = g₂ ⟨x, h⟩ := by
  have h' : b < x := h
  have h1 : x ≠ a := (hab.trans h').ne'
  have h2 : x ≠ b := h'.ne'
  have h3 : x ∉ Set.Ioo a b := fun hx => absurd hx.2 (not_lt.mpr h'.le)
  simp [glue, h1, h2, h3, h]

/-- If `a` is the least point, every point is `a`, is `b`, lies strictly between them, or lies
beyond `b`. -/
theorem cases_of_least (ha : ∀ x, a ≤ x) (x : α) :
    x = a ∨ x = b ∨ x ∈ Set.Ioo a b ∨ x ∈ Set.Ioi b := by
  rcases eq_or_lt_of_le (ha x) with h | h
  · exact Or.inl h.symm
  · rcases lt_trichotomy x b with h' | h' | h'
    · exact Or.inr (Or.inr (Or.inl ⟨h, h'⟩))
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr (Or.inr h'))

/-- Gluing two non-crossing perfect matchings, of the points between the least point `a` and
`b` and of the points beyond `b`, gives a non-crossing perfect matching. -/
theorem isNoncrossing_glue (ha : ∀ x, a ≤ x) (hab : a < b) (h₁ : IsNoncrossing g₁)
    (h₂ : IsNoncrossing g₂) : IsNoncrossing (glue a b g₁ g₂) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x y hxy hy hxy' => ?_⟩
  · rcases cases_of_least (b := b) ha x with rfl | rfl | h | h
    · rw [glue_left, glue_right _ _ hab]
    · rw [glue_right _ _ hab, glue_left]
    · rw [glue_of_mem_Ioo _ _ h, glue_of_mem_Ioo _ _ (g₁ ⟨x, h⟩).2, Subtype.coe_eta, h₁.1]
    · rw [glue_of_mem_Ioi _ _ hab h, glue_of_mem_Ioi _ _ hab (g₂ ⟨x, h⟩).2, Subtype.coe_eta,
        h₂.1]
  · rcases cases_of_least (b := b) ha x with rfl | rfl | h | h
    · rw [glue_left]; exact hab.ne'
    · rw [glue_right _ _ hab]; exact hab.ne
    · rw [glue_of_mem_Ioo _ _ h]
      exact fun h' => h₁.2.1 ⟨x, h⟩ (Subtype.ext h')
    · rw [glue_of_mem_Ioi _ _ hab h]
      exact fun h' => h₂.2.1 ⟨x, h⟩ (Subtype.ext h')
  · rcases cases_of_least (b := b) ha x with rfl | rfl | h | h
    · rw [glue_left] at hy hxy'
      have hy' : y ∈ Set.Ioo x b := ⟨hxy, hy⟩
      rw [glue_of_mem_Ioo _ _ hy'] at hxy'
      exact absurd (g₁ ⟨y, hy'⟩).2.2 (not_lt.mpr hxy'.le)
    · rw [glue_right _ _ hab] at hy
      exact absurd hy (not_lt.mpr (ha y))
    · rw [glue_of_mem_Ioo _ _ h] at hy hxy'
      have hy' : y ∈ Set.Ioo a b := ⟨h.1.trans hxy, hy.trans (g₁ ⟨x, h⟩).2.2⟩
      rw [glue_of_mem_Ioo _ _ hy'] at hxy'
      exact h₁.2.2 ⟨x, h⟩ ⟨y, hy'⟩ hxy hy hxy'
    · rw [glue_of_mem_Ioi _ _ hab h] at hy hxy'
      have hy' : y ∈ Set.Ioi b := lt_trans (show b < x from h) hxy
      rw [glue_of_mem_Ioi _ _ hab hy'] at hxy'
      exact h₂.2.2 ⟨x, h⟩ ⟨y, hy'⟩ hxy hy hxy'

/-- A non-crossing perfect matching that joins the least point `a` with `b` amounts to a
non-crossing perfect matching of the points strictly between `a` and `b` and one of the points
beyond `b`. -/
def splitEquiv (ha : ∀ x, a ≤ x) (hab : a < b) :
    {g : {g : α → α // IsNoncrossing g} // g.1 a = b} ≃
      {g : Set.Ioo a b → Set.Ioo a b // IsNoncrossing g} ×
        {g : Set.Ioi b → Set.Ioi b // IsNoncrossing g} where
  toFun g :=
    (⟨fun x => ⟨g.1.1 x, g.1.2.mem_Ioo ha g.2 x.2⟩,
        fun x => Subtype.ext (g.1.2.1 x), fun x h => g.1.2.2.1 x (congrArg Subtype.val h),
        fun x y hxy hy hxy' => g.1.2.2.2 x y hxy hy hxy'⟩,
      ⟨fun x => ⟨g.1.1 x, g.1.2.mem_Ioi ha g.2 x.2⟩,
        fun x => Subtype.ext (g.1.2.1 x), fun x h => g.1.2.2.1 x (congrArg Subtype.val h),
        fun x y hxy hy hxy' => g.1.2.2.2 x y hxy hy hxy'⟩)
  invFun p := ⟨⟨glue a b p.1.1 p.2.1, isNoncrossing_glue _ _ ha hab p.1.2 p.2.2⟩, glue_left _ _⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    show glue a b _ _ x = g.1.1 x
    rcases cases_of_least (b := b) ha x with h | h | h | h
    · rw [h, glue_left, g.2]
    · have hb : g.1.1 b = a := by
        have := g.1.2.1 a
        rwa [g.2] at this
      rw [h, glue_right _ _ hab, hb]
    · rw [glue_of_mem_Ioo _ _ h]
    · rw [glue_of_mem_Ioi _ _ hab h]
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      funext x
      apply Subtype.ext
      show glue a b p.1.1 p.2.1 x = p.1.1 x
      rw [glue_of_mem_Ioo _ _ x.2]
    · apply Subtype.ext
      funext x
      apply Subtype.ext
      show glue a b p.1.1 p.2.1 x = p.2.1 x
      rw [glue_of_mem_Ioi _ _ hab x.2]

end Split

section Count

/-- On a finite set it is decidable whether a map is a non-crossing perfect matching. -/
instance decidableIsNoncrossing [Fintype α] (g : α → α) : Decidable (IsNoncrossing g) := by
  unfold IsNoncrossing
  infer_instance

/-- The number of non-crossing perfect matchings of `n` points on a line. -/
def count (n : ℕ) : ℕ :=
  Fintype.card {g : Fin n → Fin n // IsNoncrossing g}

/-- The number of non-crossing perfect matchings of a finite linearly ordered set depends only
on its number of elements. -/
theorem card_eq_count [Fintype α] [Fintype {g : α → α // IsNoncrossing g}] :
    Fintype.card {g : α → α // IsNoncrossing g} = count (Fintype.card α) :=
  Fintype.card_congr (congr (Fintype.orderIsoFinOfCardEq α rfl).symm)

/-- The empty set has exactly one matching. -/
theorem count_zero : count 0 = 1 := by
  unfold count
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨fun x => x, fun x => x.elim0, fun x => x.elim0, fun x => x.elim0⟩, fun g => ?_⟩
  apply Subtype.ext
  funext x
  exact x.elim0

/-- The number of matchings of `n + 1` points, split by the partner `b` of the first point:
`b - 1` points lie between them and `n - b` points beyond. -/
theorem count_succ_fin (n : ℕ) :
    count (n + 1) = ∑ b : Fin (n + 1), if b = 0 then 0 else count (b - 1) * count (n - b) := by
  show Fintype.card {g : Fin (n + 1) → Fin (n + 1) // IsNoncrossing g} = _
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv
    (fun g : {g : Fin (n + 1) → Fin (n + 1) // IsNoncrossing g} => g.1 0)).symm,
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun g => g.1.2.2.1 0 (g.2.trans hb)⟩
  · have hb' : (0 : Fin (n + 1)) < b := Fin.pos_iff_ne_zero.mpr hb
    rw [Fintype.card_congr (splitEquiv (fun x => Fin.zero_le x) hb'), Fintype.card_prod,
      card_eq_count, card_eq_count]
    have h1 : Fintype.card (Set.Ioo (0 : Fin (n + 1)) b) = b - 1 := by
      rw [← Set.toFinset_card, Set.toFinset_Ioo, Fin.card_Ioo]
      simp
    have h2 : Fintype.card (Set.Ioi b) = n - b := by
      rw [← Set.toFinset_card, Set.toFinset_Ioi, Fin.card_Ioi]
      simp
    rw [h1, h2]

/-- The recursion for the number of non-crossing perfect matchings. -/
theorem count_succ (n : ℕ) :
    count (n + 1) = ∑ i ∈ Finset.range n, count i * count (n - 1 - i) := by
  rw [count_succ_fin, Fin.sum_univ_succ, Finset.sum_range]
  simp only [if_true, zero_add, Fin.succ_ne_zero, if_false, Fin.val_succ]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  omega

/-- A sum over `0, …, 2 k` whose odd terms vanish is the sum of its even terms. -/
theorem sum_range_even (g : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ Finset.range (2 * k + 1), (if Even i then g (i / 2) else 0) =
      ∑ t ∈ Finset.range (k + 1), g t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 from rfl, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ _ (k + 1)]
    have h1 : ¬ Even (2 * k + 1) := by
      rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k
    have h2 : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
    have h3 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [if_neg h1, if_pos h2, h3, add_zero]

/-- The number of non-crossing perfect matchings of `n` points is the Catalan number
`catalan (n / 2)` when `n` is even and zero when `n` is odd. -/
theorem count_eq (n : ℕ) : count n = if Even n then catalan (n / 2) else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [count_zero]
    rw [count_succ]
    rcases Nat.even_or_odd n with hn | hn
    · -- `n + 1` is odd
      have hodd : ¬ Even (n + 1) := by
        rw [Nat.not_even_iff_odd]; exact hn.add_one
      rw [if_neg hodd]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i < n := Finset.mem_range.mp hi
      rw [ih i (by omega), ih (n - 1 - i) (by omega)]
      rcases Nat.even_or_odd i with hie | hio
      · have : ¬ Even (n - 1 - i) := by
          rw [Nat.not_even_iff_odd]
          obtain ⟨a, ha⟩ := hn
          obtain ⟨c, hc⟩ := hie
          exact ⟨a - c - 1, by omega⟩
        rw [if_neg this, mul_zero]
      · rw [if_neg (Nat.not_even_iff_odd.mpr hio), zero_mul]
    · -- `n + 1` is even
      obtain ⟨k, rfl⟩ := hn
      have heven : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
      rw [if_pos heven, show (2 * k + 1 + 1) / 2 = k + 1 by omega, catalan_succ,
        ← Finset.sum_range fun i => catalan i * catalan (k - i),
        ← sum_range_even (fun t => catalan t * catalan (k - t)) k]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i < 2 * k + 1 := Finset.mem_range.mp hi
      rw [ih i (by omega), ih (2 * k + 1 - 1 - i) (by omega)]
      rcases Nat.even_or_odd i with hie | hio
      · have h2 : Even (2 * k + 1 - 1 - i) := by
          obtain ⟨c, hc⟩ := hie
          exact ⟨k - c, by omega⟩
        have h3 : (2 * k + 1 - 1 - i) / 2 = k - i / 2 := by
          obtain ⟨c, hc⟩ := hie
          omega
        rw [if_pos hie, if_pos h2, if_pos hie, h3]
      · rw [if_neg (Nat.not_even_iff_odd.mpr hio), if_neg (Nat.not_even_iff_odd.mpr hio),
          zero_mul]

end Count

section Numbering

variable {W : Type*}

/-- A perfect matching of a finite type whose points are numbered `0, …, N - 1` by an injective
map `pos`, non-crossing with respect to that numbering: transported along the numbering it is a
non-crossing perfect matching of `Fin N`. -/
theorem natCard_of_numbering [Fintype W] (pos : W → ℕ) (hinj : Function.Injective pos)
    (hlt : ∀ w, pos w < Fintype.card W) :
    Nat.card {f : W → W // (∀ x, f (f x) = x) ∧ (∀ x, f x ≠ x) ∧
      ∀ x y, pos x < pos y → pos y < pos (f x) → pos (f x) < pos (f y) → False} =
      count (Fintype.card W) := by
  classical
  have hbij : Function.Bijective fun w : W => (⟨pos w, hlt w⟩ : Fin (Fintype.card W)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => hinj (by simpa using h), by simp⟩
  let e : W ≃ Fin (Fintype.card W) := Equiv.ofBijective _ hbij
  have he : ∀ w, (e w : ℕ) = pos w := fun w => rfl
  have hlt' : ∀ x y, e x < e y ↔ pos x < pos y := fun x y => by rw [Fin.lt_def, he, he]
  have key : ∀ f : W → W, ((∀ x, f (f x) = x) ∧ (∀ x, f x ≠ x) ∧
      ∀ x y, pos x < pos y → pos y < pos (f x) → pos (f x) < pos (f y) → False) ↔
      IsNoncrossing fun i => e (f (e.symm i)) := by
    intro f
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun i => by simp [h1], fun i h => h2 (e.symm i) ?_, fun i j hij hj hij' =>
        h3 (e.symm i) (e.symm j) ?_ ?_ ?_⟩
      · simpa using congrArg e.symm h
      · rw [← hlt']; simpa using hij
      · rw [← hlt']; simpa using hj
      · rw [← hlt']; simpa using hij'
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun x => ?_, fun x h => h2 (e x) (by simp [h]), fun x y hxy hy hxy' =>
        h3 (e x) (e y) ?_ ?_ ?_⟩
      · have := h1 (e x)
        simpa using this
      · rw [hlt']; exact hxy
      · simp only [Equiv.symm_apply_apply]; rw [hlt']; exact hy
      · simp only [Equiv.symm_apply_apply]; rw [hlt']; exact hxy'
  rw [count, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr
    { toFun := fun d => ⟨fun i => e (d.1 (e.symm i)), (key d.1).mp d.2⟩
      invFun := fun g => ⟨fun x => e.symm (g.1 (e x)),
        (key fun x => e.symm (g.1 (e x))).mpr (by simpa using g.2)⟩
      left_inv := fun d => by
        apply Subtype.ext
        funext x
        simp
      right_inv := fun g => by
        apply Subtype.ext
        funext i
        simp }

end Numbering

end NoncrossingMatching
