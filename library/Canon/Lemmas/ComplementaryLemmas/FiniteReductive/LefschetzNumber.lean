import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig.Induction

/-!
# The value at zero of an exponential sum

A sequence `a 1, a 2, …` of the form `a n = ∑ w_i z_i ^ n` with `z_i ≠ 0` determines `∑ w_i`.
-/

noncomputable section

open Finsupp

namespace ComplementaryLemmas

variable {a b : ℕ → ℕ} {N M : ℤ}

/-- Different exponential sums are different sequences. -/
theorem exponentialSum_injective {c d : ℂ →₀ ℂ}
    (h : ∀ n : ℕ, (c.sum fun z w ↦ w * z ^ n) = d.sum fun z w ↦ w * z ^ n) : c = d := by
  have hli : LinearIndependent ℂ fun z : ℂ ↦ (powersHom ℂ z : Multiplicative ℕ → ℂ) :=
    (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp (powersHom ℂ) (powersHom ℂ).injective
  refine hli (funext fun n ↦ ?_)
  simpa [linearCombination_apply, Finsupp.sum, Finset.sum_apply] using h n.toAdd

/-- A sequence has at most one Lefschetz number. -/
theorem IsLefschetzNumber.unique (h : IsLefschetzNumber a N) (h' : IsLefschetzNumber a M) :
    N = M := by
  obtain ⟨c, hc0, hc, hN⟩ := h
  obtain ⟨d, hd0, hd, hM⟩ := h'
  have key : c = d + single 0 ((N : ℂ) - M) := by
    refine exponentialSum_injective fun n ↦ ?_
    rw [sum_add_index' (by simp) (by intros; ring), sum_single_index (by simp)]
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [hN, hM]
    · rw [← hc n hn, ← hd n hn, zero_pow hn.ne', mul_zero, add_zero]
  have h0 := congrArg (· 0) key
  simp only [Finsupp.add_apply, hc0, hd0, single_eq_same, zero_add] at h0
  exact_mod_cast (sub_eq_zero.1 h0.symm)

theorem IsLefschetzNumber.lefschetzNumber_eq (h : IsLefschetzNumber a N) :
    lefschetzNumber a = N := by
  have h' : ∃ N, IsLefschetzNumber a N := ⟨N, h⟩
  rw [lefschetzNumber, dif_pos h']
  exact h'.choose_spec.unique h

/-- The Lefschetz number from any presentation as an exponential sum. -/
theorem isLefschetzNumber_of_sum {ι : Type*} (s : Finset ι) (z w : ι → ℂ)
    (hz : ∀ i ∈ s, z i ≠ 0) (ha : ∀ n : ℕ, 1 ≤ n → (a n : ℂ) = ∑ i ∈ s, w i * z i ^ n)
    (hN : (N : ℂ) = ∑ i ∈ s, w i) : IsLefschetzNumber a N := by
  refine ⟨∑ i ∈ s, single (z i) (w i), ?_, fun n hn ↦ ?_, ?_⟩
  · rw [finsetSum_apply]
    exact Finset.sum_eq_zero fun i hi ↦ single_eq_of_ne (hz i hi).symm
  · rw [ha n hn, ← sum_finsetSum_index (by simp) (by intros; ring)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sum_single_index (zero_mul _)]
  · rw [hN, ← sum_finsetSum_index (by simp) (by intros; ring)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [sum_single_index rfl]

/-- The sequence `c q ^ n` has the Lefschetz number `c`. -/
theorem isLefschetzNumber_mul_pow (c : ℕ) {q : ℕ} (hq : q ≠ 0) :
    IsLefschetzNumber (fun n ↦ c * q ^ n) c :=
  isLefschetzNumber_of_sum {()} (fun _ ↦ (q : ℂ)) (fun _ ↦ (c : ℂ)) (by simpa using hq)
    (by simp) (by simp)

/-- A constant sequence is its own Lefschetz number. -/
theorem isLefschetzNumber_const (c : ℕ) : IsLefschetzNumber (fun _ ↦ c) c := by
  simpa using isLefschetzNumber_mul_pow c one_ne_zero

theorem IsLefschetzNumber.add (ha : IsLefschetzNumber a N) (hb : IsLefschetzNumber b M) :
    IsLefschetzNumber (fun n ↦ a n + b n) (N + M) := by
  obtain ⟨c, hc0, hc, hN⟩ := ha
  obtain ⟨d, hd0, hd, hM⟩ := hb
  refine ⟨c + d, by simp [hc0, hd0], fun n hn ↦ ?_, ?_⟩
  · rw [sum_add_index' (by simp) (by intros; ring), ← hc n hn, ← hd n hn, Nat.cast_add]
  · rw [sum_add_index' (by simp) (by intros; ring), ← hN, ← hM, Int.cast_add]

/-- The subsequence of the multiples of `k` has the same Lefschetz number. -/
theorem IsLefschetzNumber.comp_mul {k : ℕ} (hk : k ≠ 0) (ha : IsLefschetzNumber a N) :
    IsLefschetzNumber (fun n ↦ a (k * n)) N := by
  obtain ⟨c, hc0, hc, hN⟩ := ha
  refine isLefschetzNumber_of_sum c.support (· ^ k) c (fun z hz ↦ pow_ne_zero _ ?_)
    (fun n hn ↦ ?_) hN
  · rintro rfl
    exact mem_support_iff.1 hz hc0
  · rw [hc _ (Nat.mul_pos (Nat.pos_of_ne_zero hk) hn)]
    simp only [Finsupp.sum, pow_mul]

end ComplementaryLemmas
