/-
The classes of the free product of five groups of order two fixed by four substitutions.
-/
import Canon.Lemmas.Braid.InvolutionRuns
import Canon.Lemmas.Braid.SphereOrbifold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The even classes fixed by the substitutions of neighbouring pairs

In the free product of five groups of order two a cyclically reduced word whose class is fixed by
the four substitutions of neighbouring pairs has no run of length one or three for any of these
pairs.  So the two cyclic neighbours of each letter are the next and the previous one modulo
five, and the word is a power of the product of all five generators or of its inverse.

## Main results

* `InvolutionProduct.isConj_zpow_allProd_of_isConj_twist`: an even element whose class is fixed
  by the four substitutions is conjugate to an even power of the product of all generators.
-/

namespace InvolutionProduct

open Multiplicative

variable {α : Type*}

/-- The parity is the length of the word. -/
theorem parity_eq_length [DecidableEq α] (g : InvolutionProduct α) :
    parity g = ofAdd ((word g).length : ZMod 2) := by
  conv_lhs => rw [← prod_word g]
  induction word g with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, parity_gen, ih, ← ofAdd_add, List.length_cons,
      Nat.cast_succ, add_comm]

/-- An even element has a word of even length. -/
theorem even_length_word [DecidableEq α] {g : InvolutionProduct α} (h : parity g = 1) :
    Even (word g).length := by
  rw [parity_eq_length] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 (ofAdd.injective h)

/-! ### Windows of a periodic sequence -/

/-- The window of length `M` beginning at `k`. -/
def window (f : ℕ → α) (k M : ℕ) : List α := (List.range M).map fun j => f (k + j)

/-- A window splits into two. -/
theorem window_add (f : ℕ → α) (k M M' : ℕ) :
    window f k (M + M') = window f k M ++ window f (k + M) M' := by
  simp [window, List.range_add, add_assoc]

/-- A window of one position. -/
@[simp]
theorem window_one (f : ℕ → α) (k : ℕ) : window f k 1 = [f k] := by simp [window]

/-- The last entry of a window. -/
theorem getLast?_window_succ (f : ℕ → α) (k M : ℕ) :
    (window f k (M + 1)).getLast? = some (f (k + M)) := by
  simp [window_add]

/-- The windows over whole periods are repetitions. -/
theorem window_mul {f : ℕ → α} {k p : ℕ} (h : ∀ j, k ≤ j → f (j + p) = f j) (m : ℕ) :
    window f k (m * p) = (List.replicate m (window f k p)).flatten := by
  induction m with
  | zero => simp [window]
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, ← ih, Nat.succ_mul, add_comm, window_add]
    refine congrArg _ (List.map_congr_left fun j _ => ?_)
    rw [add_right_comm]
    exact h (k + j) (Nat.le_add_right _ _)

/-- A window of a sequence without equal neighbours over whole periods is cyclically reduced. -/
theorem isCyclicallyReduced_window {f : ℕ → α} (h : ∀ j, f j ≠ f (j + 1)) {k p : ℕ}
    (hp : ∀ j, f (j + p) = f j) : IsCyclicallyReduced (window f k p) := by
  have h2 : window f k p ++ window f k p = window f k (p + p) := by
    rw [window_add]
    exact congrArg _ (List.map_congr_left fun j _ => by rw [add_right_comm, hp])
  rw [IsCyclicallyReduced, h2, window, List.isChain_map, List.isChain_iff_getElem]
  intro i hi
  simpa [add_assoc] using h (k + i)

/-! ### The five substitutions -/

section Neighbours

variable {f : ℕ → Fin 5} {n : ℕ}

/-- The rules for a fixed class: no letter of a pair stands alone. -/
theorem not_isolated (hn : 2 ≤ n) (hne : ∀ j, f j ≠ f (j + 1)) (hper : ∀ j, f (j + n) = f j)
    (hfix : ∀ i : Fin 4, ∀ k, IsConj (twist i.castSucc i.succ ((window f k (3 * n)).map gen).prod)
      ((window f k (3 * n)).map gen).prod) {i : ℕ} (hi : i < 4) (k : ℕ)
    (hc : (f (k + 1)).val = i ∨ (f (k + 1)).val = i + 1) :
    (f k).val = i ∨ (f k).val = i + 1 ∨ (f (k + 2)).val = i ∨ (f (k + 2)).val = i + 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hp, hp', hq, hq'⟩ := hcon
  have hper3 : ∀ j, f (j + 3 * n) = f j := fun j => by
    rw [show j + 3 * n = j + n + n + n by omega, hper, hper, hper]
  obtain ⟨M, hM⟩ : ∃ M, 3 * n = 1 + (1 + (M + 1)) := ⟨3 * n - 3, by omega⟩
  set a : Fin 5 := (⟨i, hi⟩ : Fin 4).castSucc with ha
  set b : Fin 5 := (⟨i, hi⟩ : Fin 4).succ with hb
  have hav : a.val = i := by simp [ha]
  have hbv : b.val = i + 1 := by simp [hb]
  have hout : ∀ x : Fin 5, x.val ≠ i → x.val ≠ i + 1 → x ≠ a ∧ x ≠ b := fun x h h' =>
    ⟨fun e => h (e ▸ hav), fun e => h' (e ▸ hbv)⟩
  have hab : a ≠ b := fun e => by rw [e] at hav; omega
  obtain ⟨m, hm, hm1, hrun⟩ : ∃ m : ℤ, m % 2 = 1 ∧ m.natAbs ≤ 3 ∧ run a b m = [f (k + 1)] := by
    rcases hc with h | h
    · exact ⟨1, by decide, by decide, by
        rw [show f (k + 1) = a from Fin.ext (h.trans hav.symm)]; rfl⟩
    · exact ⟨-1, by decide, by decide, by
        rw [show f (k + 1) = b from Fin.ext (h.trans hbv.symm)]; rfl⟩
  refine no_short_odd_run hab hm hm1 (hout _ hq hq') (rest := window f (k + 3) (M + 1)) ?_ ?_
    (isCyclicallyReduced_window hne (k := k + 1) hper3) (hfix ⟨i, hi⟩ (k + 1))
  · intro x hx
    rw [getLast?_window_succ, Option.mem_def, Option.some.injEq] at hx
    subst hx
    rw [show k + 3 + M = k + 3 * n by omega, hper3]
    exact hout _ hp hp'
  · rw [hM, window_add, window_add, window_one, window_one, hrun]
    rfl

/-- The rules for a fixed class: no run of length three. -/
theorem not_run_three (hn : 2 ≤ n) (hne : ∀ j, f j ≠ f (j + 1)) (hper : ∀ j, f (j + n) = f j)
    (hfix : ∀ i : Fin 4, ∀ k, IsConj (twist i.castSucc i.succ ((window f k (3 * n)).map gen).prod)
      ((window f k (3 * n)).map gen).prod) {i : ℕ} (hi : i < 4) (k : ℕ)
    (h1 : (f (k + 1)).val = i ∨ (f (k + 1)).val = i + 1)
    (h2 : (f (k + 2)).val = i ∨ (f (k + 2)).val = i + 1)
    (h3 : (f (k + 3)).val = i ∨ (f (k + 3)).val = i + 1) :
    (f k).val = i ∨ (f k).val = i + 1 ∨ (f (k + 4)).val = i ∨ (f (k + 4)).val = i + 1 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hp, hp', hq, hq'⟩ := hcon
  have hper3 : ∀ j, f (j + 3 * n) = f j := fun j => by
    rw [show j + 3 * n = j + n + n + n by omega, hper, hper, hper]
  obtain ⟨M, hM⟩ : ∃ M, 3 * n = 1 + (1 + (1 + (1 + (M + 1)))) := ⟨3 * n - 5, by omega⟩
  set a : Fin 5 := (⟨i, hi⟩ : Fin 4).castSucc with ha
  set b : Fin 5 := (⟨i, hi⟩ : Fin 4).succ with hb
  have hav : a.val = i := by simp [ha]
  have hbv : b.val = i + 1 := by simp [hb]
  have hout : ∀ x : Fin 5, x.val ≠ i → x.val ≠ i + 1 → x ≠ a ∧ x ≠ b := fun x h h' =>
    ⟨fun e => h (e ▸ hav), fun e => h' (e ▸ hbv)⟩
  have hab : a ≠ b := fun e => by rw [e] at hav; omega
  have hne' : ∀ j, (f j).val ≠ (f (j + 1)).val := fun j e => hne j (Fin.ext e)
  obtain ⟨m, hm, hm1, hrun⟩ : ∃ m : ℤ, m % 2 = 1 ∧ m.natAbs ≤ 3 ∧
      run a b m = [f (k + 1), f (k + 2), f (k + 3)] := by
    have : (f (k + 1)).val ≠ (f (k + 2)).val := hne' (k + 1)
    have : (f (k + 2)).val ≠ (f (k + 3)).val := hne' (k + 2)
    rcases h1 with h | h
    · exact ⟨3, by decide, by decide, by
        rw [show f (k + 1) = a from Fin.ext (h.trans hav.symm),
          show f (k + 2) = b from Fin.ext (by omega), show f (k + 3) = a from Fin.ext (by omega)]
        rfl⟩
    · exact ⟨-3, by decide, by decide, by
        rw [show f (k + 1) = b from Fin.ext (h.trans hbv.symm),
          show f (k + 2) = a from Fin.ext (by omega), show f (k + 3) = b from Fin.ext (by omega)]
        rfl⟩
  refine no_short_odd_run hab hm hm1 (hout _ hq hq') (rest := window f (k + 5) (M + 1)) ?_ ?_
    (isCyclicallyReduced_window hne (k := k + 1) hper3) (hfix ⟨i, hi⟩ (k + 1))
  · intro x hx
    rw [getLast?_window_succ, Option.mem_def, Option.some.injEq] at hx
    subst hx
    rw [show k + 5 + M = k + 3 * n by omega, hper3]
    exact hout _ hp hp'
  · rw [hM, window_add, window_add, window_add, window_add, window_one, window_one, window_one,
      window_one, hrun]
    rfl

/-- **The sequence counts up or down modulo five.** -/
theorem counts_up_or_down (hn : 2 ≤ n) (hne : ∀ j, f j ≠ f (j + 1))
    (hper : ∀ j, f (j + n) = f j)
    (hfix : ∀ i : Fin 4, ∀ k, IsConj (twist i.castSucc i.succ ((window f k (3 * n)).map gen).prod)
      ((window f k (3 * n)).map gen).prod) :
    (∀ j, (f j).val = ((f 0).val + j) % 5) ∨ ∀ j, (f j).val = ((f 0).val + 4 * j) % 5 := by
  have hv : ∀ j, (f j).val < 5 := fun j => (f j).isLt
  have hne' : ∀ j, (f j).val ≠ (f (j + 1)).val := fun j e => hne j (Fin.ext e)
  have A := fun {i : ℕ} (hi : i < 4) k => not_isolated hn hne hper hfix hi k
  have B := fun {i : ℕ} (hi : i < 4) k => not_run_three hn hne hper hfix hi k
  have mid : ∀ j, 1 ≤ (f (j + 1)).val → (f (j + 1)).val ≤ 3 →
      ((f j).val = (f (j + 1)).val + 1 ∧ (f (j + 2)).val + 1 = (f (j + 1)).val) ∨
        ((f j).val + 1 = (f (j + 1)).val ∧ (f (j + 2)).val = (f (j + 1)).val + 1) := by
    intro j h1 h3
    have a1 := A (i := (f (j + 1)).val) (by omega) j (.inl rfl)
    have a2 := A (i := (f (j + 1)).val - 1) (by omega) j (.inr (by omega))
    have := hne' j
    have : (f (j + 1)).val ≠ (f (j + 2)).val := hne' (j + 1)
    omega
  -- the two neighbours of the letter at the position `j + 2`
  have good : ∀ j, ((f (j + 3)).val = ((f (j + 2)).val + 1) % 5 ∧
      (f (j + 2)).val = ((f (j + 1)).val + 1) % 5) ∨
      ((f (j + 3)).val = ((f (j + 2)).val + 4) % 5 ∧
        (f (j + 2)).val = ((f (j + 1)).val + 4) % 5) := by
    intro j
    have := hv (j + 1)
    have := hv (j + 2)
    have := hv (j + 3)
    have := hne' (j + 1)
    have := hne' (j + 2)
    have m0 := mid j
    have m1 := mid (j + 1)
    have m2 := mid (j + 2)
    have a0 := A (i := 0) (by decide) (j + 1)
    have a3 := A (i := 3) (by decide) (j + 1)
    have b0 := B (i := 0) (by decide) j
    have b3 := B (i := 3) (by decide) j
    simp only [add_assoc, Nat.reduceAdd] at *
    omega
  have step : ∀ j, 1 ≤ j → ((f (j + 1)).val = ((f j).val + 1) % 5 ↔
      (f (j + 2)).val = ((f (j + 1)).val + 1) % 5) ∧
      ((f (j + 1)).val = ((f j).val + 1) % 5 ∨ (f (j + 1)).val = ((f j).val + 4) % 5) := by
    intro j hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have := hv (i + 1)
    have := hv (i + 2)
    have := good i
    simp only [add_assoc, Nat.reduceAdd] at *
    omega
  have all : ∀ j, 1 ≤ j →
      ((f (j + 1)).val = ((f j).val + 1) % 5 ↔ (f 2).val = ((f 1).val + 1) % 5) := fun j hj => by
    induction j, hj using Nat.le_induction with
    | base => exact Iff.rfl
    | succ j hj ih => exact (step j hj).1.symm.trans ih
  -- transport to all positions by the period
  have every : ∀ j, ((f (j + 1)).val = ((f j).val + 1) % 5 ↔ (f 2).val = ((f 1).val + 1) % 5) ∧
      ((f (j + 1)).val = ((f j).val + 1) % 5 ∨ (f (j + 1)).val = ((f j).val + 4) % 5) := by
    intro j
    have := all (j + n) (by omega)
    have h' := (step (j + n) (by omega)).2
    rw [add_right_comm, hper, hper] at this h'
    exact ⟨this, h'⟩
  by_cases h12 : (f 2).val = ((f 1).val + 1) % 5
  · refine .inl fun j => ?_
    induction j with
    | zero => have := hv 0; omega
    | succ j ih => have := ((every j).1.2 h12); omega
  · refine .inr fun j => ?_
    induction j with
    | zero => have := hv 0; omega
    | succ j ih =>
      have := (every j).2.resolve_left fun h => h12 ((every j).1.1 h)
      omega

end Neighbours

/-- **An even element whose class is fixed by the four substitutions of neighbouring pairs is
conjugate to an even power of the product of all five generators.** -/
theorem isConj_zpow_allProd_of_isConj_twist {g : InvolutionProduct (Fin 5)} (hg : parity g = 1)
    (h : ∀ i : Fin 4, IsConj (twist i.castSucc i.succ g) g) :
    ∃ j : ℤ, IsConj g (allProd 5 ^ (2 * j)) := by
  obtain ⟨l, hl, hconj, -⟩ := exists_isCyclicallyReduced g (even_length_word hg)
  rcases l.length.eq_zero_or_pos with hn | hn
  · rw [List.length_eq_zero_iff.1 hn] at hconj
    exact ⟨0, by simpa using hconj⟩
  set n := l.length
  let f : ℕ → Fin 5 := fun k => l[k % n]'(Nat.mod_lt _ hn)
  have hper : ∀ j, f (j + n) = f j := fun j => by simp [f]
  have hne : ∀ j, f j ≠ f (j + 1) := fun j => by
    have hj := Nat.mod_lt j hn
    have := List.isChain_iff_getElem.1 hl (j % n) (by simp; omega)
    rw [List.getElem_append_left hj] at this
    refine fun e => this (e.trans ?_)
    rcases Nat.lt_or_ge (j % n + 1) n with h' | h'
    · rw [List.getElem_append_left h']
      simp only [f, Nat.add_mod j 1 n, Nat.mod_eq_of_lt (show 1 < n by omega),
        Nat.mod_eq_of_lt h']
    · rw [List.getElem_append_right h']
      have e1 : (j + 1) % n = 0 := by
        rw [← Nat.mod_add_div j n, add_right_comm, Nat.add_mul_mod_self_left,
          show j % n + 1 = n by omega, Nat.mod_self]
      simp only [f, e1]
      exact getElem_congr rfl (by omega) _
  have hn2 : 2 ≤ n := by
    by_contra hcon
    exact hne 0 (getElem_congr rfl (by simp [show n = 1 by omega]) _)
  have hrot : ∀ k, window f k n = l.rotate k := fun k => by
    refine List.ext_getElem (by simp [window, n]) fun i h1 h2 => ?_
    simp [window, f, List.getElem_rotate, n, add_comm]
  have hclass : ∀ k, IsConj g ((window f k n).map gen).prod := fun k => by
    rw [hrot]
    exact hconj.trans (isConj_prod_rotate l k)
  have hfix : ∀ i : Fin 4, ∀ k, IsConj (twist i.castSucc i.succ
      ((window f k (3 * n)).map gen).prod) ((window f k (3 * n)).map gen).prod := by
    intro i k
    rw [window_mul (fun j _ => hper j), List.map_flatten, List.prod_flatten, List.map_replicate,
      List.map_replicate, List.prod_replicate, map_pow]
    obtain ⟨c, hc⟩ := isConj_iff.1 ((((twist i.castSucc i.succ).map_isConj
      (hclass k)).symm.trans (h i)).trans (hclass k))
    exact isConj_iff.2 ⟨c, by rw [← conj_pow, hc]⟩
  obtain ⟨r, hr⟩ := even_iff_exists_two_mul.1 (by
    have := hconj
    have e := parity.map_isConj this
    rw [isConj_iff_eq, hg, parity_eq_length, word_prod hl.isChain] at e
    exact (ZMod.natCast_eq_zero_iff_even).1 (ofAdd.injective e.symm))
  rcases counts_up_or_down hn2 hne hper hfix with hu | hd
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m * 5 := by
      have h1 := hu n
      have h0 := hper 0
      rw [zero_add] at h0
      rw [h0] at h1
      exact ⟨n / 10, by omega⟩
    set k := (5 - (f 0).val) % 5
    have hk : ∀ i < 5, (f (k + i)).val = i := fun i hi => by
      rw [hu]; have := (f 0).isLt; omega
    refine ⟨m, ?_⟩
    have h5 : ∀ j, k ≤ j → f (j + 5) = f j := fun j _ => Fin.ext (by rw [hu, hu j]; omega)
    have hblock : ((window f k 5).map gen).prod = allProd 5 := by
      refine congrArg List.prod (List.ext_getElem (by simp [window]) fun i h1 h2 => ?_)
      simp only [List.getElem_map, List.getElem_ofFn, window, List.getElem_range]
      exact congrArg gen (Fin.ext (hk i (by simpa using h2)))
    have := hclass k
    rw [hm, window_mul h5, List.map_flatten, List.prod_flatten, List.map_replicate,
      List.map_replicate, List.prod_replicate, hblock] at this
    exact_mod_cast this
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m * 5 := by
      have h1 := hd n
      have h0 := hper 0
      rw [zero_add] at h0
      rw [h0] at h1
      exact ⟨n / 10, by omega⟩
    set k := (f 0).val + 1 with hk'
    have hk : ∀ i < 5, (f (k + i)).val = 4 - i := fun i hi => by
      rw [hd]; omega
    refine ⟨-m, ?_⟩
    have h5 : ∀ j, k ≤ j → f (j + 5) = f j := fun j _ => Fin.ext (by rw [hd, hd j]; omega)
    have hblock : ((window f k 5).map gen).prod = (allProd 5)⁻¹ := by
      rw [allProd, List.prod_inv_reverse]
      refine congrArg List.prod (List.ext_getElem (by simp [window]) fun i h1 h2 => ?_)
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_ofFn, window,
        List.getElem_range, gen_inv, List.length_map, List.length_ofFn]
      exact congrArg gen (Fin.ext ((hk i (by simpa using h2)).trans (by simp)))
    have := hclass k
    rw [hm, window_mul h5, List.map_flatten, List.prod_flatten, List.map_replicate,
      List.map_replicate, List.prod_replicate, hblock, inv_pow] at this
    rw [mul_neg, zpow_neg]
    exact_mod_cast this

end InvolutionProduct
