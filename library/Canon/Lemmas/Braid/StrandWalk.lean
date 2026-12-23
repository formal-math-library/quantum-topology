import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Push

/-!
# Following a strand through half-edges

A link diagram cut along horizontal lines consists of half-edges: germs of strands at the points
where the strands meet the lines. Each half-edge `x` has a partner `α x`, the half-edge at the
same point on the other side of the line, and, unless it is an end of a crossing, it begins a
piece of strand whose other end is `β x`. Following a strand from a half-edge means applying
`β` and then `α` until an end of a crossing is reached.

This file shows that, on a finite set of half-edges, the walk started behind an end of a crossing
stops at another end of a crossing, and that the walk started behind that one leads back. The
walk is any function `F` with the two equations of the recursion; the lemmas are used for
`Braid.follow` in the tests of `Braid.platClosure`.
-/

namespace Braid

variable {H : Type*} {α β : H → H} {isDart : H → Bool} {F : ℕ → H → H}
  (hF0 : ∀ x, F 0 x = x)
  (hFs : ∀ k x, F (k + 1) x = if isDart x = true then x else F k (α (β x)))

include hF0 hFs in
/-- Following a strand from an end of a crossing stops at once. -/
theorem strandWalk_of_isDart {x : H} (hx : isDart x = true) (k : ℕ) : F k x = x := by
  cases k with
  | zero => exact hF0 x
  | succ k => rw [hFs, if_pos hx]

include hFs in
/-- If the first `k` iterates are not ends of crossings, following the strand for `k + N` steps
is the same as following it from the `k`-th iterate for `N` steps. -/
theorem strandWalk_iterate {x : H} (k N : ℕ)
    (h : ∀ j < k, isDart ((fun y => α (β y))^[j] x) = false) :
    F (k + N) x = F N ((fun y => α (β y))^[k] x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have h0 : isDart x = false := h 0 (Nat.succ_pos k)
    rw [Nat.succ_add, hFs, if_neg (by simp [h0]), Function.iterate_succ, Function.comp_apply]
    apply ih
    intro j hj
    have := h (j + 1) (Nat.succ_lt_succ hj)
    rwa [Function.iterate_succ, Function.comp_apply] at this

include hF0 hFs in
/-- Following a strand stops at the first iterate that is an end of a crossing. -/
theorem strandWalk_eq_iterate {x : H} {k N : ℕ} (hk : k ≤ N)
    (h : ∀ j < k, isDart ((fun y => α (β y))^[j] x) = false)
    (hd : isDart ((fun y => α (β y))^[k] x) = true) :
    F N x = (fun y => α (β y))^[k] x := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [strandWalk_iterate hFs k M h, strandWalk_of_isDart hF0 hFs hd]

variable {S : Finset H}
  (hαS : ∀ x ∈ S, α x ∈ S) (hβS : ∀ x ∈ S, β x ∈ S)
  (hαα : ∀ x ∈ S, α (α x) = x) (hαne : ∀ x ∈ S, α x ≠ x)
  (hββ : ∀ x ∈ S, isDart x = false → β (β x) = x)
  (hβne : ∀ x ∈ S, isDart x = false → β x ≠ x)
  (hβD : ∀ x ∈ S, isDart x = false → isDart (β x) = false)

include hαS hβS in
/-- The walk along a strand stays inside a set of half-edges that is closed under both
maps. -/
theorem strandWalk_iterate_mem {x : H} (hx : x ∈ S) (j : ℕ) : (fun y => α (β y))^[j] x ∈ S := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact hαS _ (hβS _ ih)

include hαS hβS hαα hββ hβD in
/-- Starting on the far side of an end of a crossing, the strand reaches an end of a crossing
after at most `S.card` steps. -/
theorem strandWalk_exists_hit {d : H} (hd : d ∈ S) (hdd : isDart d = true) :
    ∃ k ≤ S.card, isDart ((fun y => α (β y))^[k] (α d)) = true ∧
      ∀ j < k, isDart ((fun y => α (β y))^[j] (α d)) = false := by
  classical
  set τ : H → H := fun y => α (β y) with hτ
  have hx0 : α d ∈ S := hαS d hd
  have hmem : ∀ j, τ^[j] (α d) ∈ S := strandWalk_iterate_mem hαS hβS hx0
  have hex : ∃ k, k ≤ S.card ∧ isDart (τ^[k] (α d)) = true := by
    by_contra hcon
    push Not at hcon
    have hnd : ∀ j ≤ S.card, isDart (τ^[j] (α d)) = false := fun j hj => by
      simpa using hcon j hj
    -- two of the iterates `0, …, S.card` coincide
    have hcard : S.card < (Finset.range (S.card + 1)).card := by simp
    obtain ⟨i, hi, j, hj, hij, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard
      (fun j _ => hmem j)
    rw [Finset.mem_range] at hi hj
    -- the walk can be traced back, so the starting point is itself repeated
    have hback : ∀ a b : ℕ, a + b ≤ S.card → τ^[a] (α d) = τ^[a + b] (α d) →
        α d = τ^[b] (α d) := by
      intro a
      induction a with
      | zero => intro b _ h; simpa using h
      | succ a ih =>
        intro b hab h
        apply ih b (by omega)
        have e1 : a + 1 + b = (a + b) + 1 := by omega
        rw [e1, Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
        have h1 : β (τ^[a] (α d)) = β (τ^[a + b] (α d)) := by
          have := congrArg α h
          rwa [hαα _ (hβS _ (hmem a)), hαα _ (hβS _ (hmem (a + b)))] at this
        have := congrArg β h1
        rwa [hββ _ (hmem a) (hnd a (by omega)), hββ _ (hmem (a + b)) (hnd (a + b) (by omega))]
          at this
    obtain ⟨a, b, hb, hab, hcyc⟩ : ∃ a b : ℕ, 0 < b ∧ a + b ≤ S.card ∧
        τ^[a] (α d) = τ^[a + b] (α d) := by
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · exact ⟨i, j - i, by omega, by omega, by rw [Nat.add_sub_cancel' h.le]; exact heq⟩
      · exact ⟨j, i - j, by omega, by omega, by rw [Nat.add_sub_cancel' h.le]; exact heq.symm⟩
    have h0 := hback a b hab hcyc
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    rw [Function.iterate_succ_apply'] at h0
    -- so the end of a crossing `d` is the end of a piece of strand: a contradiction
    have h2 : d = β (τ^[c] (α d)) := by
      have := congrArg α h0
      rwa [hαα _ hd, hαα _ (hβS _ (hmem c))] at this
    have h3 := hβD _ (hmem c) (hnd c (by omega))
    rw [← h2, hdd] at h3
    exact Bool.noConfusion h3
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj => ?_⟩
  have := Nat.find_min hex hj
  have hj' : j ≤ S.card := le_trans hj.le (Nat.find_spec hex).1
  simpa [hj'] using this

include hαS hβS hαα hββ in
/-- Walking back from the end of a crossing that the strand reaches: after `j ≤ k` steps the
walk is on the far side of the point that the forward walk visits at step `k - j`. -/
theorem strandWalk_iterate_back {d : H} (hd : d ∈ S) {k : ℕ}
    (hk : ∀ j < k, isDart ((fun y => α (β y))^[j] (α d)) = false) (j : ℕ) (hj : j ≤ k) :
    (fun y => α (β y))^[j] (α ((fun y => α (β y))^[k] (α d))) =
      α ((fun y => α (β y))^[k - j] (α d)) := by
  set τ : H → H := fun y => α (β y) with hτ
  have hmem : ∀ j, τ^[j] (α d) ∈ S := strandWalk_iterate_mem hαS hβS (hαS d hd)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega)]
    obtain ⟨c, hc⟩ : ∃ c, k - j = c + 1 := ⟨k - j - 1, by omega⟩
    have hc' : k - (j + 1) = c := by omega
    rw [hc, hc', Function.iterate_succ_apply']
    show α (β (α (α (β (τ^[c] (α d)))))) = α (τ^[c] (α d))
    rw [hαα _ (hβS _ (hmem c)), hββ _ (hmem c) (hk c (by omega))]

include hF0 hFs hαS hβS hαα hββ hβD in
/-- The strand from the end of a crossing that the strand from `d` reaches leads back to `d`. -/
theorem strandWalk_strandWalk {d : H} (hd : d ∈ S) (hdd : isDart d = true) {N : ℕ}
    (hN : S.card ≤ N) : F N (α (F N (α d))) = d := by
  obtain ⟨k, hkN, hkd, hk⟩ := strandWalk_exists_hit hαS hβS hαα hββ hβD hd hdd
  set τ : H → H := fun y => α (β y) with hτ
  have hmem : ∀ j, τ^[j] (α d) ∈ S := strandWalk_iterate_mem hαS hβS (hαS d hd)
  have hback := strandWalk_iterate_back hαS hβS hαα hββ hd hk
  rw [strandWalk_eq_iterate hF0 hFs (hkN.trans hN) hk hkd]
  have hend : τ^[k] (α (τ^[k] (α d))) = d := by
    rw [hback k le_rfl]
    simp [hαα _ hd]
  rw [strandWalk_eq_iterate hF0 hFs (k := k) (hkN.trans hN) ?_ (by rw [hend]; exact hdd), hend]
  intro j hj
  rw [hback j hj.le]
  obtain ⟨c, hc⟩ : ∃ c, k - j = c + 1 := ⟨k - j - 1, by omega⟩
  rw [hc, Function.iterate_succ_apply']
  show isDart (α (α (β (τ^[c] (α d))))) = false
  rw [hαα _ (hβS _ (hmem c))]
  exact hβD _ (hmem c) (hk c (by omega))

include hF0 hFs hαS hβS hαα hββ hβD in
/-- The strand from an end of a crossing arrives at an end of a crossing in `S`. -/
theorem strandWalk_isDart {d : H} (hd : d ∈ S) (hdd : isDart d = true) {N : ℕ}
    (hN : S.card ≤ N) : isDart (F N (α d)) = true ∧ F N (α d) ∈ S := by
  obtain ⟨k, hkN, hkd, hk⟩ := strandWalk_exists_hit hαS hβS hαα hββ hβD hd hdd
  rw [strandWalk_eq_iterate hF0 hFs (hkN.trans hN) hk hkd]
  exact ⟨hkd, strandWalk_iterate_mem hαS hβS (hαS d hd) k⟩

include hF0 hFs hαS hβS hαα hαne hββ hβne hβD in
/-- The strand from an end of a crossing does not come back to the same end. -/
theorem strandWalk_ne {d : H} (hd : d ∈ S) (hdd : isDart d = true) {N : ℕ} (hN : S.card ≤ N) :
    F N (α d) ≠ d := by
  obtain ⟨k, hkN, hkd, hk⟩ := strandWalk_exists_hit hαS hβS hαα hββ hβD hd hdd
  set τ : H → H := fun y => α (β y) with hτ
  have hmem : ∀ j, τ^[j] (α d) ∈ S := strandWalk_iterate_mem hαS hβS (hαS d hd)
  have hback := strandWalk_iterate_back hαS hβS hαα hββ hd hk
  rw [strandWalk_eq_iterate hF0 hFs (hkN.trans hN) hk hkd]
  intro he
  -- the walk is its own reverse, so its middle is fixed by `α` or by `β`
  have hsym : ∀ j ≤ k, τ^[j] (α d) = α (τ^[k - j] (α d)) := by
    intro j hj
    have := hback j hj
    rwa [he] at this
  rcases Nat.even_or_odd' k with ⟨i, hi | hi⟩
  · have h1 := hsym i (by omega)
    have e : k - i = i := by omega
    rw [e] at h1
    exact hαne _ (hmem i) h1.symm
  · have h1 := hsym i (by omega)
    have e : k - i = i + 1 := by omega
    rw [e, Function.iterate_succ_apply'] at h1
    have h2 : τ^[i] (α d) = β (τ^[i] (α d)) := by
      have h3 : α (τ (τ^[i] (α d))) = β (τ^[i] (α d)) := hαα _ (hβS _ (hmem i))
      rw [← h3]
      exact h1
    exact hβne _ (hmem i) (hk i (by omega)) h2.symm

end Braid
