import Canon.ChernSimons.UnitaryPlumbing

/-!
# Every surgery coefficient has a surgery chain

The continued fraction of `p / q` with minus signs is found by division with remainder, and none of
its proper tails vanishes.

## Main results

* `ComplementaryLemmas.exists_isSurgeryChain`: every coefficient in `ℚ ∪ {∞}` has a surgery chain.
-/

open ChernSimons Plumbing

namespace ComplementaryLemmas

/-- The numerator and the denominator of a continued fraction do not both vanish. -/
theorem chainPair_ne_zero : ∀ l : List ℤ, chainPair l ≠ 0
  | [] => by simp [chainPair, Prod.ext_iff]
  | x :: l => fun h => chainPair_ne_zero l <| by
    have h1 : (chainPair l).1 = 0 := congrArg Prod.snd h
    have h2 : x * (chainPair l).1 - (chainPair l).2 = 0 := congrArg Prod.fst h
    exact Prod.ext h1 (by simpa [h1] using h2)

/-- Every surgery coefficient `p / q` in `ℚ ∪ {∞}` has a surgery chain. -/
theorem exists_isSurgeryChain {p q : ℤ} (h : (p, q) ≠ 0) : ∃ a, IsSurgeryChain p q a := by
  induction hn : q.natAbs using Nat.strong_induction_on generalizing p q with
  | _ n ih =>
    rcases eq_or_ne q 0 with rfl | hq
    · exact ⟨[], h, fun t ht _ hne => absurd (List.suffix_nil.1 ht) hne, by simp [chainPair]⟩
    · have hr : (-p % q).natAbs < n := by
        have h1 := Int.emod_nonneg (-p) hq
        have h2 := Int.emod_lt_abs (-p) hq
        rw [Int.abs_eq_natAbs] at h2
        omega
      obtain ⟨l, -, hl, he⟩ := ih _ hr (fun e => hq (congrArg Prod.fst e) : (q, -p % q) ≠ 0) rfl
      have h0 : (chainPair l).1 ≠ 0 := fun h1 => chainPair_ne_zero l <| Prod.ext h1 <| by
        simpa [h1, hq] using he
      refine ⟨-(-p / q) :: l, h, fun t ht hne ht0 => ?_, ?_⟩
      · rcases List.suffix_cons_iff.1 ht with rfl | ht
        · exact absurd rfl hne
        · rcases eq_or_ne t l with rfl | htl
          · exact h0
          · exact hl t ht htl ht0
      · have h3 := Int.emod_add_mul_ediv (-p) q
        simp only [chainPair]
        linear_combination he + (chainPair l).1 * h3

end ComplementaryLemmas
