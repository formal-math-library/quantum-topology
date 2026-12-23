import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Computability.Encoding
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Bits

/-!
# Words with separators, binary digits and sorted supports

Lemmas over Mathlib alone that the string codes of `Canon/Complexity/Encoding.lean` rest on:

* a word is cut in one way only at the first occurrence of a separator, so that writing the
  members of a list one after the other, each followed by a separator, loses nothing
  (`List.eq_and_eq_of_append_cons_eq_append_cons`, `List.flatMap_append_singleton_injective`);
* the entries of a list of pairs written out flat (`List.getElem?_flatMap_pair`);
* Mathlib's binary code `Computability.encodeNat` is the list `Nat.bits`
  (`Computability.encodeNat_eq_bits`);
* a sum of monomials with distinct exponents in a monoid algebra: its coefficients, its
  support sorted by a total order, the polynomial as the sum of its monomials, and the same
  for a polynomial in two variables taken as a polynomial over polynomials
  (`AddMonoidAlgebra.coeff_sum_map_single`, `AddMonoidAlgebra.sort_support_sum_map_single`,
  `AddMonoidAlgebra.sum_map_single_sort_support`,
  `AddMonoidAlgebra.flatMap_sort_support_sum_map_single`).
-/

namespace List

variable {α β : Type*}

/-- Two words that agree up to and including a first occurrence of the letter `a` agree before
it and after it. -/
theorem eq_and_eq_of_append_cons_eq_append_cons {a : α} {s t u v : List α} (hs : a ∉ s) (ht : a ∉ t)
    (h : s ++ a :: u = t ++ a :: v) : s = t ∧ u = v := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => simpa using h
    | cons b t =>
      simp only [nil_append, cons_append, cons.injEq] at h
      exact absurd (h.1 ▸ mem_cons_self) ht
  | cons c s ih =>
    cases t with
    | nil =>
      simp only [nil_append, cons_append, cons.injEq] at h
      exact absurd (h.1 ▸ mem_cons_self) hs
    | cons b t =>
      simp only [cons_append, cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ih (fun h' => hs (mem_cons_of_mem _ h'))
        (fun h' => ht (mem_cons_of_mem _ h')) h
      exact ⟨rfl, rfl⟩

/-- Writing each member of a list by an injective code that never uses the letter `a`, with
the letter `a` after each member, is an injective code of lists. -/
theorem flatMap_append_singleton_injective (c : β → List α) (a : α)
    (hc : Function.Injective c) (hfree : ∀ b, a ∉ c b) :
    Function.Injective fun l : List β => l.flatMap fun b => c b ++ [a] := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons b l₂ => simp at h
  | cons b₁ l₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp at h
    | cons b₂ l₂ =>
      simp only [flatMap_cons, append_assoc, singleton_append] at h
      obtain ⟨h1, h2⟩ := eq_and_eq_of_append_cons_eq_append_cons (hfree b₁) (hfree b₂) h
      rw [hc h1, ih h2]

/-- The entries of the list `f a₀, g a₀, f a₁, g a₁, …` at the places `2 i` and `2 i + 1`. -/
theorem getElem?_flatMap_pair (f g : β → α) (l : List β) (i : ℕ) :
    (l.flatMap fun b => [f b, g b])[2 * i]? = l[i]?.map f ∧
      (l.flatMap fun b => [f b, g b])[2 * i + 1]? = l[i]?.map g := by
  induction l generalizing i with
  | nil => simp
  | cons b l ih =>
    cases i with
    | zero => simp
    | succ i =>
      have h1 : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
      rw [h1]
      simpa using ih i

end List

namespace Computability

/-- Mathlib's binary code of `2 m`, for `m ≠ 0`, is the bit `0` followed by the code of `m`. -/
theorem encodeNat_two_mul {m : ℕ} (h : m ≠ 0) :
    encodeNat (2 * m) = false :: encodeNat m := by
  unfold encodeNat
  have h1 : ((2 * m : ℕ) : Num) = Num.bit0 (m : Num) := by
    have : 2 * m = Nat.bit false m := by simp [Nat.bit]
    rw [this]
    exact Num.ofNat'_bit false m
  rw [h1]
  cases hm : (m : Num) with
  | zero =>
    exfalso
    apply h
    have := congrArg (fun x : Num => (x : ℕ)) hm
    simpa using this
  | pos p => rfl

/-- Mathlib's binary code of `2 m + 1` is the bit `1` followed by the code of `m`. -/
theorem encodeNat_two_mul_add_one (m : ℕ) :
    encodeNat (2 * m + 1) = true :: encodeNat m := by
  unfold encodeNat
  have h1 : ((2 * m + 1 : ℕ) : Num) = Num.bit1 (m : Num) := by
    have : 2 * m + 1 = Nat.bit true m := by simp [Nat.bit]
    rw [this]
    exact Num.ofNat'_bit true m
  rw [h1]
  cases hm : (m : Num) with
  | zero => rfl
  | pos p => rfl

/-- Mathlib's binary code `Computability.encodeNat` lists the bits of a natural number from the
least significant one: it is `Nat.bits`. -/
theorem encodeNat_eq_bits (n : ℕ) : encodeNat n = n.bits := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rfl
    · obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
      · have hm : m ≠ 0 := by omega
        rw [encodeNat_two_mul hm, Nat.bit0_bits m hm, ih m (by omega)]
      · rw [encodeNat_two_mul_add_one, Nat.bit1_bits, ih m (by omega)]

end Computability

namespace AddMonoidAlgebra

variable {R M N : Type*} [Semiring R]

/-- The coefficients of a sum of monomials `cₖ X^(mₖ)` with pairwise distinct exponents `mₖ`:
the coefficient at `mₖ` is `cₖ`, and the coefficient at any other place is zero. -/
theorem coeff_sum_map_single (L : List (M × R)) (hn : (L.map Prod.fst).Nodup) :
    (∀ m ∈ L, (L.map fun m => single m.1 m.2).sum.coeff m.1 = m.2) ∧
      ∀ k, k ∉ L.map Prod.fst → (L.map fun m => single m.1 m.2).sum.coeff k = 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.nodup_cons] at hn
    obtain ⟨ih1, ih2⟩ := ih hn.2
    constructor
    · intro m hm
      simp only [List.map_cons, List.sum_cons, coeff_add, coeff_single, Finsupp.add_apply]
      rcases List.mem_cons.1 hm with rfl | hm
      · rw [ih2 _ hn.1]; simp
      · have hne : a.1 ≠ m.1 := fun h => hn.1 (h ▸ List.mem_map_of_mem hm)
        rw [ih1 m hm, Finsupp.single_eq_of_ne hne.symm]; simp
    · intro k hk
      simp only [List.map_cons, List.mem_cons, not_or] at hk
      simp only [List.map_cons, List.sum_cons, coeff_add, coeff_single, Finsupp.add_apply]
      rw [ih2 k hk.2, Finsupp.single_eq_of_ne hk.1]; simp

variable [DecidableEq M]

/-- The support of a sum of monomials `cₖ X^(mₖ)` with non-zero coefficients, sorted by a total
order `r` on the exponents, is the list of the `mₖ` as soon as that list is sorted by `r` and
has no repetition. -/
theorem sort_support_sum_map_single (r : M → M → Prop) [DecidableRel r]
    [IsTrans M r] [Std.Antisymm r] [Std.Total r] (L : List (M × R))
    (hs : (L.map Prod.fst).Pairwise r) (hn : (L.map Prod.fst).Nodup)
    (hc : ∀ m ∈ L, m.2 ≠ 0) :
    (L.map fun m => single m.1 m.2).sum.coeff.support.sort r = L.map Prod.fst := by
  obtain ⟨h1, h2⟩ := coeff_sum_map_single L hn
  have hsupp : (L.map fun m => single m.1 m.2).sum.coeff.support = (L.map Prod.fst).toFinset := by
    ext k
    simp only [Finsupp.mem_support_iff, List.mem_toFinset]
    constructor
    · intro ha
      by_contra hcon
      exact ha (h2 k hcon)
    · intro hk
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hk
      rw [h1 m hm]; exact hc m hm
  rw [hsupp]
  exact (List.toFinset_sort r hn).2 hs

/-- A polynomial is the sum of its monomials, taken along its support sorted by any total
order `r` on the exponents. -/
theorem sum_map_single_sort_support (r : M → M → Prop) [DecidableRel r]
    [IsTrans M r] [Std.Antisymm r] [Std.Total r] (p : AddMonoidAlgebra R M) :
    ((p.coeff.support.sort r).map fun m => single m (p.coeff m)).sum = p := by
  rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  simpa [Finsupp.sum] using sum_coeff_single p

variable [DecidableEq N] [AddMonoid N]

/-- The monomials of a polynomial in two variables, given as a polynomial in an outer variable
whose coefficients are polynomials in an inner one, listed along the sorted supports: when the
polynomial is a sum of `dⱼ X^(mⱼ)` with distinct sorted outer exponents `mⱼ` and each `dⱼ` is a
non-empty sum of `cᵢ Y^(nᵢ)` with distinct sorted inner exponents and non-zero coefficients,
the list consists of the terms `(mⱼ, nᵢ, cᵢ)` in the order in which they are given. -/
theorem flatMap_sort_support_sum_map_single {γ : Type*} (r : M → M → Prop) [DecidableRel r]
    [IsTrans M r] [Std.Antisymm r] [Std.Total r] (s : N → N → Prop) [DecidableRel s]
    [IsTrans N s] [Std.Antisymm s] [Std.Total s] (f : M → N → R → List γ)
    (L : List (M × List (N × R)))
    (hr : (L.map Prod.fst).Pairwise r) (hn : (L.map Prod.fst).Nodup)
    (hs : ∀ q ∈ L, (q.2.map Prod.fst).Pairwise s) (hsn : ∀ q ∈ L, (q.2.map Prod.fst).Nodup)
    (hc : ∀ q ∈ L, ∀ m ∈ q.2, m.2 ≠ 0) (hne : ∀ q ∈ L, q.2 ≠ []) :
    (((L.map fun q => single q.1 (q.2.map fun m => single m.1 m.2).sum).sum.coeff.support.sort
        r).flatMap fun j =>
      ((((L.map fun q => single q.1 (q.2.map fun m => single m.1 m.2).sum).sum.coeff
        j).coeff.support.sort s).flatMap fun i =>
          f j i (((L.map fun q => single q.1 (q.2.map fun m => single m.1 m.2).sum).sum.coeff
            j).coeff i))) =
      L.flatMap fun q => q.2.flatMap fun m => f q.1 m.1 m.2 := by
  set L' : List (M × AddMonoidAlgebra R N) :=
    L.map fun q => (q.1, (q.2.map fun m => single m.1 m.2).sum) with hL'
  have hmap : (L.map fun q => single q.1 (q.2.map fun m => single m.1 m.2).sum) =
      L'.map fun m => single m.1 m.2 := by
    simp [hL', Function.comp_def]
  have hfst : L'.map Prod.fst = L.map Prod.fst := by simp [hL', Function.comp_def]
  have hinner : ∀ q ∈ L, (q.2.map fun m => single m.1 m.2).sum ≠ (0 : AddMonoidAlgebra R N) := by
    intro q hq h0
    obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ (hne q hq)
    have := (coeff_sum_map_single q.2 (hsn q hq)).1 m hm
    rw [h0] at this
    exact hc q hq m hm (by simpa using this.symm)
  rw [hmap, sort_support_sum_map_single r L' (hfst ▸ hr) (hfst ▸ hn) (by
    intro m hm
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hm
    exact hinner q hq), hfst, List.flatMap_map]
  refine List.flatMap_congr fun q hq => ?_
  have hcoeff : (L'.map fun m => single m.1 m.2).sum.coeff q.1 =
      (q.2.map fun m => single m.1 m.2).sum :=
    (coeff_sum_map_single L' (hfst ▸ hn)).1 (q.1, (q.2.map fun m => single m.1 m.2).sum)
      (List.mem_map.2 ⟨q, hq, rfl⟩)
  rw [hcoeff, sort_support_sum_map_single s q.2 (hs q hq) (hsn q hq) (hc q hq), List.flatMap_map]
  refine List.flatMap_congr fun m hm => ?_
  rw [(coeff_sum_map_single q.2 (hsn q hq)).1 m hm]

end AddMonoidAlgebra
