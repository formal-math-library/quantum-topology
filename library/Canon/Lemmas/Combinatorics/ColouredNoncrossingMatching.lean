/-
Non-crossing perfect matchings that respect a colouring of the points, and the Fuss–Catalan
count for the periodic colouring `a b b a`.
-/
import Canon.Lemmas.Combinatorics.NoncrossingMatching
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Counting coloured non-crossing matchings

A non-crossing perfect matching of a coloured line of points respects the colours when each pair
has one colour.  For the colouring `a b b a a b b a …` with period four the number of such
matchings of `4 n` points is the Fuss–Catalan number `(3 n).choose n / (2 n + 1)`.

The proof splits at the partner of the first point.  With `A n`, `B n`, `C n` the numbers for
the words `(a b b a) ^ n`, `(b b a a) ^ n b b` and `(a a b b) ^ n`, the splitting gives
`B = A * C` and `A (n + 1) = (B * A) n = C (n + 1)`, so that the generating series of `A`
satisfies `A = 1 + X * A ^ 3`, and the powers of such a series have the coefficients
`r / (3 n + r) * (3 n + r).choose n`.

## Main results

* `NoncrossingMatching.countColoured_succ`: the recursion for any colouring.
* `NoncrossingMatching.coeff_pow_of_eq_one_add_X_mul_pow_three`: the powers of a series with
  `A = 1 + X * A ^ 3`.
* `NoncrossingMatching.countColoured_abbaColour`: the Fuss–Catalan count.
-/

namespace NoncrossingMatching

variable {α β κ : Type*} [LinearOrder α] [LinearOrder β] [DecidableEq κ]

section Coloured

/-- A non-crossing perfect matching of a coloured set of points that pairs points of one
colour. -/
def IsColouredMatching (c : α → κ) (g : α → α) : Prop :=
  IsNoncrossing g ∧ ∀ x, c (g x) = c x

/-- On a finite set it is decidable whether a map is a coloured non-crossing matching. -/
instance decidableIsColouredMatching [Fintype α] (c : α → κ) (g : α → α) :
    Decidable (IsColouredMatching c g) := by
  unfold IsColouredMatching
  infer_instance

/-- The coloured matchings of two order-isomorphic coloured sets correspond. -/
def colouredCongr (e : α ≃o β) (c : α → κ) (d : β → κ) (h : ∀ x, d (e x) = c x) :
    {g : α → α // IsColouredMatching c g} ≃ {g : β → β // IsColouredMatching d g} where
  toFun g := ⟨fun y => e (g.1 (e.symm y)), g.2.1.conj e, fun y => by
    rw [h, g.2.2, ← h, e.apply_symm_apply]⟩
  invFun g := ⟨fun x => e.symm (g.1 (e x)), by simpa using g.2.1.conj e.symm, fun x => by
    rw [← h, e.apply_symm_apply, g.2.2, h]⟩
  left_inv g := by ext x; simp
  right_inv g := by ext y; simp

variable {a b : α}

/-- A coloured matching that joins the least point `a` with a point `b` of its colour amounts to
a coloured matching of the points between them and one of the points beyond `b`. -/
def colouredSplitEquiv (c : α → κ) (ha : ∀ x, a ≤ x) (hab : a < b) (hc : c b = c a) :
    {g : {g : α → α // IsColouredMatching c g} // g.1 a = b} ≃
      {g : Set.Ioo a b → Set.Ioo a b // IsColouredMatching (fun x : Set.Ioo a b => c x) g} ×
        {g : Set.Ioi b → Set.Ioi b // IsColouredMatching (fun x : Set.Ioi b => c x) g} where
  toFun g :=
    (⟨((splitEquiv ha hab) ⟨⟨g.1.1, g.1.2.1⟩, g.2⟩).1.1,
        ((splitEquiv ha hab) ⟨⟨g.1.1, g.1.2.1⟩, g.2⟩).1.2, fun x => g.1.2.2 x⟩,
      ⟨((splitEquiv ha hab) ⟨⟨g.1.1, g.1.2.1⟩, g.2⟩).2.1,
        ((splitEquiv ha hab) ⟨⟨g.1.1, g.1.2.1⟩, g.2⟩).2.2, fun x => g.1.2.2 x⟩)
  invFun p :=
    ⟨⟨glue a b p.1.1 p.2.1, isNoncrossing_glue _ _ ha hab p.1.2.1 p.2.2.1, fun x => by
      rcases cases_of_least (b := b) ha x with rfl | rfl | h | h
      · rw [glue_left, hc]
      · rw [glue_right _ _ hab, hc]
      · rw [glue_of_mem_Ioo _ _ h]
        exact p.1.2.2 ⟨x, h⟩
      · rw [glue_of_mem_Ioi _ _ hab h]
        exact p.2.2.2 ⟨x, h⟩⟩, glue_left _ _⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun q => q.1.1) ((splitEquiv ha hab).left_inv ⟨⟨g.1.1, g.1.2.1⟩, g.2⟩)
  right_inv p := by
    have := (splitEquiv ha hab).right_inv (⟨p.1.1, p.1.2.1⟩, ⟨p.2.1, p.2.2.1⟩)
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg (fun q => q.1.1) this
    · exact congrArg (fun q => q.2.1) this

/-- The number of coloured matchings of `N` points on a line with the colours `c 0, c 1, …`. -/
def countColoured (c : ℕ → κ) (N : ℕ) : ℕ :=
  Fintype.card {g : Fin N → Fin N // IsColouredMatching (fun i : Fin N => c i) g}

/-- A coloured set with the colours of an initial segment of `c` has that number of coloured
matchings. -/
theorem card_eq_countColoured [Fintype α] (d : α → κ) (c : ℕ → κ) (pos : α → ℕ) {N : ℕ}
    (hN : Fintype.card α = N) (hmono : StrictMono pos) (hlt : ∀ x, pos x < N)
    (hd : ∀ x, d x = c (pos x)) [Fintype {g : α → α // IsColouredMatching d g}] :
    Fintype.card {g : α → α // IsColouredMatching d g} = countColoured c N := by
  have hinj : Function.Injective fun x => (⟨pos x, hlt x⟩ : Fin N) := fun x y h =>
    hmono.injective (Fin.mk.inj_iff.mp h)
  have hsurj : Function.Surjective fun x => (⟨pos x, hlt x⟩ : Fin N) :=
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by simp [hN]⟩).2
  exact Fintype.card_congr (colouredCongr
    (StrictMono.orderIsoOfSurjective (fun x => (⟨pos x, hlt x⟩ : Fin N))
      (fun x y h => hmono h) hsurj) d _ fun x => (hd x).symm)

/-- Colourings that agree on the first `N` points have the same number of coloured matchings. -/
theorem countColoured_congr {c d : ℕ → κ} {N : ℕ} (h : ∀ t < N, c t = d t) :
    countColoured c N = countColoured d N :=
  card_eq_countColoured (fun i : Fin N => c i) d (fun i => i) (Fintype.card_fin N)
    (fun _ _ h => h) (fun i => i.2) fun i => h i i.2

/-- Renaming the colours injectively keeps the number of coloured matchings. -/
theorem countColoured_comp {ν : Type*} [DecidableEq ν] {f : κ → ν} (hf : Function.Injective f)
    (c : ℕ → κ) (N : ℕ) : countColoured (fun t => f (c t)) N = countColoured c N :=
  Fintype.card_congr (Equiv.subtypeEquivRight fun _ =>
    and_congr_right fun _ => forall_congr' fun _ => hf.eq_iff)

/-- The empty line has exactly one coloured matching. -/
theorem countColoured_zero (c : ℕ → κ) : countColoured c 0 = 1 := by
  unfold countColoured
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨fun x => x, ⟨fun x => x.elim0, fun x => x.elim0, fun x => x.elim0⟩, fun x => x.elim0⟩,
    fun g => Subtype.ext (funext fun x => x.elim0)⟩

/-- An odd number of points has no coloured matching. -/
theorem countColoured_eq_zero_of_odd (c : ℕ → κ) {N : ℕ} (hN : Odd N) : countColoured c N = 0 := by
  have h0 : count N = 0 := by rw [count_eq, if_neg (Nat.not_even_iff_odd.mpr hN)]
  have hle : countColoured c N ≤ count N :=
    Fintype.card_subtype_mono _ _ fun g hg => hg.1
  omega

/-- The recursion for coloured matchings: the first point is joined to a point of its colour. -/
theorem countColoured_succ (c : ℕ → κ) (N : ℕ) :
    countColoured c (N + 1) = ∑ i ∈ Finset.range N, if c (i + 1) = c 0 then
      countColoured (fun t => c (t + 1)) i * countColoured (fun t => c (t + (i + 2))) (N - 1 - i)
      else 0 := by
  unfold countColoured
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv
    (fun g : {g : Fin (N + 1) → Fin (N + 1) //
      IsColouredMatching (fun i : Fin (N + 1) => c i) g} => g.1 0)).symm,
    Fintype.card_sigma, Fin.sum_univ_succ]
  rw [(Fintype.card_eq_zero_iff (α := {g : {g : Fin (N + 1) → Fin (N + 1) //
      IsColouredMatching (fun i : Fin (N + 1) => c i) g} // g.1 0 = 0})).mpr
    ⟨fun g => g.1.2.1.2.1 0 g.2⟩, zero_add, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hc
  · have hi : (0 : Fin (N + 1)) < i.succ := Fin.succ_pos i
    rw [Fintype.card_congr (colouredSplitEquiv (fun j : Fin (N + 1) => c j)
      (fun x => Fin.zero_le x) hi (by simpa using hc)), Fintype.card_prod]
    congr 1
    · refine card_eq_countColoured _ (fun t => c (t + 1)) 
        (fun x : Set.Ioo (0 : Fin (N + 1)) i.succ => (x : Fin (N + 1)).val - 1)
        ?_ ?_ ?_ ?_
      · rw [← Set.toFinset_card, Set.toFinset_Ioo, Fin.card_Ioo]
        simp
      · intro x y h
        have h' : (x : Fin (N + 1)).val < (y : Fin (N + 1)).val := h
        have : 0 < (x : Fin (N + 1)).val := x.2.1
        show _ - 1 < _ - 1
        omega
      · intro x
        have h1 : 0 < (x : Fin (N + 1)).val := x.2.1
        have h2 : (x : Fin (N + 1)).val < i.val + 1 := x.2.2
        show _ - 1 < i.val
        omega
      · intro x
        have h1 : 0 < (x : Fin (N + 1)).val := x.2.1
        rw [Nat.sub_add_cancel h1]
    · refine card_eq_countColoured _ (fun t => c (t + (i.val + 2)))
        (fun x : Set.Ioi i.succ => (x : Fin (N + 1)).val - (i.val + 2)) ?_ ?_ ?_ ?_
      · rw [← Set.toFinset_card, Set.toFinset_Ioi, Fin.card_Ioi]
        simp only [Fin.val_succ]
        omega
      · intro x y h
        have h' : (x : Fin (N + 1)).val < (y : Fin (N + 1)).val := h
        have : i.val + 1 < (x : Fin (N + 1)).val := x.2
        show _ - (i.val + 2) < _ - (i.val + 2)
        omega
      · intro x
        have h1 : i.val + 1 < (x : Fin (N + 1)).val := x.2
        have h2 := (x : Fin (N + 1)).isLt
        show _ - (i.val + 2) < N - 1 - i.val
        omega
      · intro x
        have h1 : i.val + 1 < (x : Fin (N + 1)).val := x.2
        rw [Nat.sub_add_cancel h1]
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun g => hc ?_⟩
    have := g.1.2.2 0
    rw [g.2] at this
    simpa using this

end Coloured

/-- The sum of a function that vanishes outside one residue class modulo four. -/
theorem sum_range_four_mul_add (g : ℕ → ℕ) {N M r : ℕ} (hN : 4 * M + r < N)
    (hN' : N ≤ 4 * (M + 1) + r) (h0 : ∀ i < N, i % 4 ≠ r → g i = 0) :
    ∑ i ∈ Finset.range N, g i = ∑ k ∈ Finset.range (M + 1), g (4 * k + r) := by
  have hinj : Set.InjOn (fun k => 4 * k + r) (Finset.range (M + 1) : Set ℕ) :=
    fun x _ y _ h => by simpa using h
  rw [← Finset.sum_image hinj]
  refine (Finset.sum_subset (fun x hx => ?_) fun x hx hx' => h0 x (Finset.mem_range.mp hx)
    fun hm => hx' ?_).symm
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hk ⊢
    omega
  · rw [Finset.mem_range] at hx
    exact Finset.mem_image.mpr ⟨x / 4, Finset.mem_range.mpr (by omega), by omega⟩

section Ternary

open PowerSeries

/-- The coefficients of the powers of a series with `A = 1 + X * A ^ 3`: the coefficient of
`X ^ n` in `A ^ r` is `r / (3 n + r) * (3 n + r).choose n`. -/
theorem coeff_pow_of_eq_one_add_X_mul_pow_three {A : PowerSeries ℕ} (hA : A = 1 + X * A ^ 3)
    (n : ℕ) : ∀ r : ℕ, (3 * n + r) * coeff n (A ^ r) = r * (3 * n + r).choose n := by
  induction n with
  | zero =>
    intro r
    have h0 : constantCoeff A = 1 := by rw [hA]; simp
    simp [coeff_zero_eq_constantCoeff, h0]
  | succ n ih =>
    intro r
    induction r with
    | zero => simp
    | succ r ihr =>
      have hrec : A ^ (r + 1) = A ^ r + X * A ^ (r + 3) := by
        conv_lhs => rw [pow_succ, hA, mul_add, mul_one, ← hA]
        ring
      rw [hrec, map_add, coeff_succ_X_mul]
      have hY := ih (r + 3)
      obtain ⟨M, hM⟩ : ∃ M, M = 3 * n + (r + 3) := ⟨_, rfl⟩
      rw [show 3 * (n + 1) + r = M by omega] at ihr
      rw [← hM] at hY
      rw [show 3 * (n + 1) + (r + 1) = M + 1 by omega, Nat.choose_succ_succ M n]
      have hC := Nat.choose_succ_right_eq M n
      obtain ⟨L, hL⟩ : ∃ L, L = M - n := ⟨_, rfl⟩
      rw [← hL] at hC
      have hpos : 0 < M * (n + 1) := Nat.mul_pos (by omega) n.succ_pos
      refine Nat.eq_of_mul_eq_mul_left hpos ?_
      have e1 : (M : ℤ) = 3 * n + (r + 3) := by exact_mod_cast hM
      have e2 : (L : ℤ) = M - n := by omega
      simp only [Nat.succ_eq_add_one] at hC ⊢
      zify at ihr hY hC ⊢
      linear_combination ((M : ℤ) + 1) * ((n : ℤ) + 1) * ihr
        + ((M : ℤ) + 1) * ((n : ℤ) + 1) * hY
        + (((M : ℤ) + 1) * r - ((r : ℤ) + 1) * M) * hC
        + ((M : ℤ) + 1) * r * (Nat.choose M n : ℤ) * e2
        - ((r : ℤ) + 1) * M * (Nat.choose M n : ℤ) * e2
        - (Nat.choose M n : ℤ) * ((M : ℤ) + 1) * e1

end Ternary

section FussCatalan

/-- The colouring `a b b a a b b a …` of a line, `false` for `a` and `true` for `b`. -/
def abbaColour (t : ℕ) : Bool :=
  decide (t % 4 = 1 ∨ t % 4 = 2)

/-- The number of coloured matchings of `N` points coloured as the places `r, r + 1, …` of the
line `a b b a a b b a …`. -/
def abbaCount (r N : ℕ) : ℕ :=
  countColoured (fun t => abbaColour (t + r)) N

/-- A shift by two places exchanges the colours. -/
theorem abbaCount_add_two (r N : ℕ) : abbaCount (r + 2) N = abbaCount r N := by
  rw [abbaCount, abbaCount, ← countColoured_comp (f := not) (fun a b h => by simpa using h)
    (fun t => abbaColour (t + r))]
  refine countColoured_congr fun t _ => ?_
  show abbaColour (t + (r + 2)) = !abbaColour (t + r)
  unfold abbaColour
  rw [← decide_not]
  exact decide_eq_decide.mpr (by omega)

/-- The recursion with the partner of the first point restricted to its residue class. -/
theorem abbaCount_succ {r N M s : ℕ} (hs : s < 4) (hN : 4 * M + s < N)
    (hN' : N ≤ 4 * (M + 1) + s)
    (hcol : ∀ i, i % 2 = 0 → (abbaColour (i + 1 + r) = abbaColour r ↔ i % 4 = s))
    (hs2 : s % 2 = 0) :
    abbaCount r (N + 1) = ∑ k ∈ Finset.range (M + 1),
      abbaCount ((r + 1) % 4) (4 * k + s) *
        abbaCount ((r + s + 2) % 4) (N - 1 - (4 * k + s)) := by
  rw [abbaCount, countColoured_succ, sum_range_four_mul_add _ hN hN']
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [if_pos (by rw [Nat.zero_add]; exact (hcol _ (by omega)).mpr (by omega))]
    unfold abbaCount
    congr 1
    · exact countColoured_congr fun t _ => by
        unfold abbaColour
        rw [show (t + (r + 1) % 4) % 4 = (t + 1 + r) % 4 by omega]
    · exact countColoured_congr fun t _ => by
        unfold abbaColour
        rw [show (t + (r + s + 2) % 4) % 4 = (t + (4 * k + s + 2) + r) % 4 by omega]
  · intro i _ hi
    split_ifs with hc
    · rcases Nat.even_or_odd i with he | ho
      · rw [Nat.zero_add] at hc
        exact absurd ((hcol i (Nat.even_iff.mp he)).mp hc) hi
      · rw [countColoured_eq_zero_of_odd _ ho, zero_mul]
    · rfl

/-- The word `(a b b a) ^ (j + 1)` splits at the partner of its first point. -/
theorem abbaCount_zero_succ (j : ℕ) : abbaCount 0 (4 * (j + 1)) =
    ∑ k ∈ Finset.range (j + 1), abbaCount 1 (4 * k + 2) * abbaCount 0 (4 * (j - k)) := by
  rw [show 4 * (j + 1) = 4 * j + 3 + 1 by omega,
    abbaCount_succ (M := j) (s := 2) (by omega) (by omega) (by omega)
      (fun i hi => by unfold abbaColour; rw [decide_eq_decide]; omega) (by omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [show 4 * j + 3 - 1 - (4 * k + 2) = 4 * (j - k) by omega]

/-- The word `(a a b b) ^ (j + 1)` splits at the partner of its first point. -/
theorem abbaCount_three_succ (j : ℕ) : abbaCount 3 (4 * (j + 1)) =
    ∑ k ∈ Finset.range (j + 1), abbaCount 0 (4 * k) * abbaCount 1 (4 * (j - k) + 2) := by
  rw [show 4 * (j + 1) = 4 * j + 3 + 1 by omega,
    abbaCount_succ (M := j) (s := 0) (by omega) (by omega) (by omega)
      (fun i hi => by unfold abbaColour; rw [decide_eq_decide]; omega) (by omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod]
  rw [show 4 * j + 3 - 1 - 4 * k = 4 * (j - k) + 2 by omega]

/-- The word `(b b a a) ^ i b b` splits at the partner of its first point. -/
theorem abbaCount_one (i : ℕ) : abbaCount 1 (4 * i + 2) =
    ∑ k ∈ Finset.range (i + 1), abbaCount 0 (4 * k) * abbaCount 3 (4 * (i - k)) := by
  rw [show 4 * i + 2 = 4 * i + 1 + 1 by omega,
    abbaCount_succ (M := i) (s := 0) (by omega) (by omega) (by omega)
      (fun t ht => by unfold abbaColour; rw [decide_eq_decide]; omega) (by omega)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  simp only [Nat.add_zero, Nat.reduceAdd, Nat.reduceMod]
  rw [show 4 * i + 1 - 1 - 4 * k = 4 * (i - k) by omega, ← abbaCount_add_two 0 (4 * k)]

/-- The words `(a a b b) ^ j` and `(a b b a) ^ j` have equally many coloured matchings. -/
theorem abbaCount_three (j : ℕ) : abbaCount 3 (4 * j) = abbaCount 0 (4 * j) := by
  rcases j with _ | j
  · rw [abbaCount, abbaCount, countColoured_zero, countColoured_zero]
  · rw [abbaCount_three_succ, abbaCount_zero_succ, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [show j + 1 - 1 - k = j - k by omega, show j - (j - k) = k by omega, mul_comm]

open PowerSeries in
/-- The generating series of the coloured matchings of `(a b b a) ^ n`. -/
theorem mk_abbaCount_eq :
    (mk fun n => abbaCount 0 (4 * n)) =
      1 + X * (mk fun n => abbaCount 0 (4 * n)) ^ 3 := by
  ext n
  rcases n with _ | j
  · simp [abbaCount, countColoured_zero]
  · rw [map_add, coeff_succ_X_mul, coeff_one, if_neg (Nat.succ_ne_zero j), zero_add, coeff_mk,
      abbaCount_zero_succ, pow_succ, pow_two, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun p q => coeff p ((mk fun n => abbaCount 0 (4 * n)) *
          (mk fun n => abbaCount 0 (4 * n))) * coeff q (mk fun n => abbaCount 0 (4 * n))) j]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_mk, coeff_mul, abbaCount_one,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun p q => coeff p (mk fun n => abbaCount 0 (4 * n)) *
          coeff q (mk fun n => abbaCount 0 (4 * n))) k]
    simp only [coeff_mk, abbaCount_three]

/-- **The Fuss–Catalan count.**  The line `a b b a a b b a …` of `4 n` points has
`(3 n).choose n / (2 n + 1)` non-crossing matchings that pair points of one colour. -/
theorem countColoured_abbaColour (n : ℕ) :
    (2 * n + 1) * countColoured abbaColour (4 * n) = (3 * n).choose n := by
  have h := coeff_pow_of_eq_one_add_X_mul_pow_three mk_abbaCount_eq n 1
  rw [pow_one, PowerSeries.coeff_mk, one_mul] at h
  have h2 := Nat.choose_mul_succ_eq (3 * n) n
  rw [show 3 * n + 1 - n = 2 * n + 1 by omega] at h2
  have h3 : abbaCount 0 (4 * n) = countColoured abbaColour (4 * n) := rfl
  rw [← h3]
  refine Nat.eq_of_mul_eq_mul_left (show 0 < 3 * n + 1 by omega) ?_
  rw [← mul_assoc, mul_comm (3 * n + 1) (2 * n + 1), mul_assoc, h, mul_comm, ← h2, mul_comm]

end FussCatalan

end NoncrossingMatching
