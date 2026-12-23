/-
The crossings of the open components of a plat with the middle level.
-/
import Canon.Lemmas.Braid.PlatWalkPairs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# The chain of a component

An open component of a plat is followed from its free top end: it comes down through the top
place of that end, and then the pairs of the bottom and of the top alternate.  The places in
which it crosses the middle level are `chainPlace m π a 0, chainPlace m π a 1, …`, an odd number
of them, and every place of an open component occurs once.

## Main definitions

* `Braid.chainPlace`: the crossings, named by top places.
* `Braid.chainLength`: the index of the last of them.

## Main results

* `Braid.IsPlatLabelling.chainPlace_inj`, `Braid.IsPlatLabelling.exists_chainPlace_eq`: every
  place of an open component is one crossing.
* `Braid.IsPlatLabelling.perm_chainPlace_chainLength`: the last crossing leads to the free bottom
  end with the number of the top end.
-/

namespace Braid

open Function

/-- The place of the crossing `q` on the component of the free top end `a`. -/
def chainPlace (m : ℕ) (π : Equiv.Perm ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | q + 1 => if Even q then bottomPartner m π (chainPlace m π a q)
      else pairPartner m (chainPlace m π a q)

/-- The index of the last crossing of the component of the free top end `a`. -/
noncomputable def chainLength (m : ℕ) (π : Equiv.Perm ℕ) (a : ℕ) : ℕ :=
  minimalPeriod (platWalk m π) a - 1

variable {m r : ℕ} {π : Equiv.Perm ℕ} {a : ℕ}

/-- The crossings are those of the walk, each followed by its partner. -/
theorem chainPlace_two_mul (ha : a < m) : ∀ l,
    chainPlace m π a (2 * l) = pairPartner m ((platWalk m π)^[l] a) ∧
      chainPlace m π a (2 * l + 1) = (platWalk m π)^[l + 1] a
  | 0 => by simp [chainPlace, platWalk, pairPartner_of_lt ha]
  | l + 1 => by
    have h1 : chainPlace m π a (2 * (l + 1)) = pairPartner m ((platWalk m π)^[l + 1] a) := by
      rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, chainPlace,
        if_neg (by simp), (chainPlace_two_mul ha l).2]
    refine ⟨h1, ?_⟩
    rw [chainPlace, if_pos (even_two_mul _), h1, iterate_succ_apply' _ (l + 1)]
    rfl

namespace IsPlatLabelling

variable {z : ℕ → Multiplicative (ℕ →₀ ℤ)}

/-- A walk from a free end meets the level an odd number of times. -/
theorem even_chainLength (h : IsPlatLabelling m r π z) (ha : a < m) :
    Even (chainLength m π a) ∧ minimalPeriod (platWalk m π) a = chainLength m π a + 1 := by
  have hn0 := h.minimalPeriod_pos (show a < m + 2 * r by omega)
  refine ⟨?_, by rw [chainLength]; omega⟩
  rcases Nat.even_or_odd' (minimalPeriod (platWalk m π) a) with ⟨j, hj | hj⟩
  · exfalso
    have h1 : pairPartner m ((platWalk m π)^[j] a) = (platWalk m π)^[j] a := by
      refine (platWalk_injective m π).iterate j ?_
      rw [pairPartner_iterate, pairPartner_of_lt ha, ← iterate_add_apply, ← two_mul, ← hj,
        iterate_minimalPeriod]
    have := IsPeriodicPt.minimalPeriod_le (f := platWalk m π) (x := a) (by omega : 0 < j)
      (h.eq_of_label ha (pairPartner_eq_self_iff.1 h1) rfl)
    omega
  · exact ⟨j, by rw [chainLength, hj]; omega⟩

/-- A partner in the walk, by the period. -/
theorem pairPartner_iterate_eq (h : IsPlatLabelling m r π z) (ha : a < m) {l : ℕ}
    (hl : l ≤ chainLength m π a + 1) :
    pairPartner m ((platWalk m π)^[l] a) = (platWalk m π)^[chainLength m π a + 1 - l] a := by
  refine (platWalk_injective m π).iterate l ?_
  rw [pairPartner_iterate, pairPartner_of_lt ha, ← iterate_add_apply,
    show l + (chainLength m π a + 1 - l) = chainLength m π a + 1 by omega,
    ← (h.even_chainLength ha).2, iterate_minimalPeriod]

/-- The crossings lie among the places of the plat. -/
theorem chainPlace_lt (h : IsPlatLabelling m r π z) (ha : a < m) :
    ∀ q, chainPlace m π a q < m + 2 * r
  | 0 => by rw [chainPlace]; omega
  | q + 1 => by
    rw [chainPlace]
    split_ifs
    exacts [h.bottomPartner_lt (h.chainPlace_lt ha q),
      pairPartner_lt_iff.2 (h.chainPlace_lt ha q)]

/-- The crossing `q` as an iterate of the walk below the period. -/
theorem chainPlace_eq_iterate (h : IsPlatLabelling m r π z) (ha : a < m) {q : ℕ}
    (hq : q ≤ chainLength m π a) :
    ∃ i, i < chainLength m π a + 1 ∧ chainPlace m π a q = (platWalk m π)^[i] a ∧
      (q = 0 ∧ i = 0 ∨ (Even q ∧ 0 < q ∧ q + 2 * i = 2 * (chainLength m π a + 1)) ∨
        (¬ Even q ∧ 2 * i = q + 1)) := by
  obtain ⟨j, hj⟩ := (h.even_chainLength ha).1
  rcases Nat.even_or_odd' q with ⟨l, rfl | rfl⟩
  · rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact ⟨0, by omega, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨chainLength m π a + 1 - l, by omega, ?_,
        Or.inr (Or.inl ⟨even_two_mul l, by omega, by omega⟩)⟩
      rw [(chainPlace_two_mul ha l).1, h.pairPartner_iterate_eq ha (by omega)]
  · exact ⟨l + 1, by omega, (chainPlace_two_mul ha l).2,
      Or.inr (Or.inr ⟨by simp, by omega⟩)⟩

/-- No place is crossed twice. -/
theorem chainPlace_inj (h : IsPlatLabelling m r π z) {b q q' : ℕ} (ha : a < m) (hb : b < m)
    (hq : q ≤ chainLength m π a) (hq' : q' ≤ chainLength m π b)
    (he : chainPlace m π a q = chainPlace m π b q') : a = b ∧ q = q' := by
  obtain ⟨i, hi, he1, hqi⟩ := h.chainPlace_eq_iterate ha hq
  obtain ⟨i', hi', he2, hqi'⟩ := h.chainPlace_eq_iterate hb hq'
  rw [he1, he2] at he
  obtain rfl : b = a := by
    refine h.eq_of_label (i := chainLength m π b + 1 - i' + i) ha hb ?_
    rw [iterate_add_apply, he, ← iterate_add_apply,
      show chainLength m π b + 1 - i' + i' = chainLength m π b + 1 by omega,
      ← (h.even_chainLength hb).2, iterate_minimalPeriod]
  obtain rfl : i = i' := iterate_injOn_Iio_minimalPeriod
    (by rwa [Set.mem_Iio, (h.even_chainLength hb).2])
    (by rwa [Set.mem_Iio, (h.even_chainLength hb).2]) he
  refine ⟨rfl, ?_⟩
  obtain ⟨j, hj⟩ := (h.even_chainLength hb).1
  rcases hqi with ⟨rfl, rfl⟩ | ⟨hev, h0, h1⟩ | ⟨hod, h1⟩ <;>
    rcases hqi' with ⟨rfl, g0⟩ | ⟨gev, g0, g1⟩ | ⟨god, g1⟩ <;>
    simp only [Nat.even_iff] at * <;> omega

/-- Every place of an open component is crossed. -/
theorem exists_chainPlace_eq (h : IsPlatLabelling m r π z) {x : ℕ} (hx : IsOnOpen m π x) :
    ∃ b < m, ∃ q ≤ chainLength m π b, chainPlace m π b q = x := by
  obtain ⟨b, hb, i, rfl⟩ := hx
  obtain ⟨⟨j, hj⟩, hn⟩ := h.even_chainLength hb
  rw [← iterate_mod_minimalPeriod_eq]
  set i' := i % minimalPeriod (platWalk m π) b
  have hi' : i' < chainLength m π b + 1 := hn ▸ Nat.mod_lt _ (by omega)
  refine ⟨b, hb, ?_⟩
  rcases Nat.eq_zero_or_pos i' with h0 | h0
  · exact ⟨0, Nat.zero_le _, by rw [h0]; rfl⟩
  by_cases hij : i' ≤ j
  · refine ⟨2 * (i' - 1) + 1, by omega, ?_⟩
    rw [(chainPlace_two_mul hb _).2, show i' - 1 + 1 = i' by omega]
  · refine ⟨2 * (chainLength m π b + 1 - i'), by omega, ?_⟩
    rw [(chainPlace_two_mul hb _).1, h.pairPartner_iterate_eq hb (by omega),
      show chainLength m π b + 1 - (chainLength m π b + 1 - i') = i' by omega]

/-- The last crossing is followed by the free bottom end of the same number. -/
theorem perm_chainPlace_chainLength (h : IsPlatLabelling m r π z) (ha : a < m) :
    π (chainPlace m π a (chainLength m π a)) = a := by
  obtain ⟨⟨j, hj⟩, hn⟩ := h.even_chainLength ha
  set x := chainPlace m π a (chainLength m π a) with hx
  have hx1 : x = (platWalk m π)^[j + 1] a := by
    rw [hx, show chainLength m π a = 2 * j by omega, (chainPlace_two_mul ha j).1,
      h.pairPartner_iterate_eq ha (by omega)]
    congr 2
    omega
  have hfix : bottomPartner m π x = x := by
    have h1 : bottomPartner m π x = chainPlace m π a (chainLength m π a + 1) := by
      rw [chainPlace, if_pos (h.even_chainLength ha).1]
    rw [h1, show chainLength m π a + 1 = 2 * j + 1 by omega, (chainPlace_two_mul ha j).2, hx1]
  have hlt : π x < m := by
    have h3 := congrArg π hfix
    rw [bottomPartner, Equiv.apply_symm_apply] at h3
    exact pairPartner_eq_self_iff.1 h3
  have hxM : x < m + 2 * r := hx1 ▸ h.iterate_lt (show a < m + 2 * r by omega) _
  by_contra hne
  rcases h.label_iterate (show a < m + 2 * r by omega) (j + 1) with h5 | h5 <;>
    rw [← hx1, h.top_free a ha, h.bottom_free x hxM hlt] at h5 <;>
    simpa [Finsupp.single_apply, hne, Ne.symm hne] using
      congrArg (fun y : Multiplicative (ℕ →₀ ℤ) => y.toAdd a) h5

/-- Before the last crossing the chain turns round at pairs. -/
theorem le_of_lt_chainLength (h : IsPlatLabelling m r π z) (ha : a < m) {q : ℕ}
    (hq : q < chainLength m π a) :
    (Even q → m ≤ π (chainPlace m π a q)) ∧ (¬ Even q → m ≤ chainPlace m π a q) := by
  have key : chainPlace m π a (q + 1) ≠ chainPlace m π a q := fun e =>
    absurd (h.chainPlace_inj ha ha (by omega) hq.le e).2 (by omega)
  rw [chainPlace] at key
  refine ⟨fun he => le_of_not_gt fun hlt => key ?_, fun he => le_of_not_gt fun hlt => key ?_⟩
  · rw [if_pos he, bottomPartner, pairPartner_of_lt hlt, Equiv.symm_apply_apply]
  · rw [if_neg he, pairPartner_of_lt hlt]

end IsPlatLabelling

end Braid
