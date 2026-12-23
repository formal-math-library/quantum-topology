import Canon.Lemmas.ComplementaryLemmas.FormalGroup.HazewinkelLog

/-!
# Functional equations of divisor sums

Let matrices `T_k` over `ℚ[V]` satisfy the functional equation
`T_k - Σ_{i ≥ 1} Sᵢ T_{k / pⁱ}^{(pⁱ)} ∈ ℤ_(p)[V]`, and let `s_n` be columns over `ℤ_(p)[V]`. Then
the columns `b_n = Σ_{k ∣ n} T_k s_{n / k}^{(k)}` satisfy
`b_n - Σ_{i ≥ 1} Sᵢ b_{n / pⁱ}^{(pⁱ)} ∈ ℤ_(p)[V]` (the computation behind Hazewinkel's (19.1.16)).
-/

noncomputable section

open Finset

namespace ComplementaryLemmas.FunctionalEquation

attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {m : ℕ}

/-- The numbers `k ≥ 1` that divide the multi-index `n ≠ 0`. -/
def divisorsOf (n : Fin m →₀ ℕ) : Finset ℕ := (Icc 1 n.degree).filter fun k ↦ ∀ l, k ∣ n l

/-- Membership in `divisorsOf`. -/
theorem mem_divisorsOf {n : Fin m →₀ ℕ} (hn : n ≠ 0) {k : ℕ} :
    k ∈ divisorsOf n ↔ ∀ l, k ∣ n l := by
  rw [divisorsOf, mem_filter, mem_Icc, and_iff_right_iff_imp]
  intro h
  obtain ⟨l, hl⟩ : ∃ l, n l ≠ 0 := by
    by_contra! hc
    exact hn (Finsupp.ext hc)
  have hk := Nat.le_of_dvd (Nat.pos_of_ne_zero hl) (h l)
  exact ⟨Nat.pos_of_ne_zero fun h0 ↦ hl (by simpa [h0] using h l), hk.trans (Finsupp.le_degree l n)⟩

/-- `(n / q) / k = n / (q k)`. -/
theorem quot_quot (q k : ℕ) (n : Fin m →₀ ℕ) : quot k (quot q n) = quot (q * k) n :=
  Finsupp.ext fun l ↦ by
    rw [quot, quot, quot, Finsupp.mapRange_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply,
      Nat.div_div_eq_div_mul]

/-- If `q` divides `n ≠ 0`, then `n / q ≠ 0`. -/
theorem quot_ne_zero {q : ℕ} {n : Fin m →₀ ℕ} (hn : n ≠ 0) (h : ∀ l, q ∣ n l) : quot q n ≠ 0 :=
  fun h0 ↦ hn <| by rw [← smul_quot h, h0, smul_zero]

/-- The divisors of `n / q`, multiplied by `q`, are the divisors of `n` that `q` divides. -/
theorem sum_divisorsOf_quot {M : Type*} [AddCommMonoid M] {q : ℕ} (hq : q ≠ 0) {n : Fin m →₀ ℕ}
    (hn : n ≠ 0) (h : ∀ l, q ∣ n l) (H : ℕ → M) :
    ∑ k ∈ divisorsOf (quot q n), H (q * k) = ∑ k ∈ (divisorsOf n).filter (q ∣ ·), H k := by
  refine sum_nbij (q * ·) (fun k hk ↦ ?_) (fun k _ k' _ hkk ↦ ?_) (fun k hk ↦ ?_) fun _ _ ↦ rfl
  · rw [mem_divisorsOf (quot_ne_zero hn h)] at hk
    rw [mem_filter, mem_divisorsOf hn]
    refine ⟨fun l ↦ ?_, dvd_mul_right _ _⟩
    conv_rhs => rw [← smul_quot h, Finsupp.smul_apply, smul_eq_mul]
    exact mul_dvd_mul_left q (hk l)
  · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hq) hkk
  · rw [mem_coe, mem_filter, mem_divisorsOf hn] at hk
    obtain ⟨hk, c, rfl⟩ := hk
    refine ⟨c, ?_, rfl⟩
    rw [mem_coe, mem_divisorsOf (quot_ne_zero hn h)]
    intro l
    have := hk l
    conv_rhs at this => rw [← smul_quot h, Finsupp.smul_apply, smul_eq_mul]
    exact Nat.dvd_of_mul_dvd_mul_left (Nat.pos_of_ne_zero hq) this

variable {p : ℕ} [Fact p.Prime] {I : Type*}
  {S : ℕ+ → Matrix (Fin m) (Fin m) (MvPolynomial I ℚ)}
  {T : ℕ → Matrix (Fin m) (Fin m) (MvPolynomial I ℚ)}
  {s b : (Fin m →₀ ℕ) → Fin m → MvPolynomial I ℚ}

/-- The functional equation of the divisor sums `b_n = Σ_{k ∣ n} T_k s_{n / k}^{(k)}`. -/
theorem divisorSum_sub_mem
    (hT : ∀ k j l, T k j l - ∑ i ∈ (range k).filter fun i ↦ p ^ (i + 1) ∣ k,
        ∑ c, S i.succPNat j c * MvPolynomial.expand (p ^ (i + 1)) (T (k / p ^ (i + 1)) c l) ∈
      (algebraMap (MvPolynomial I (localInt p)) (MvPolynomial I ℚ)).range)
    (hs : ∀ n l, s n l ∈ (algebraMap (MvPolynomial I (localInt p)) (MvPolynomial I ℚ)).range)
    (hb : ∀ n, n ≠ 0 → ∀ j, b n j =
      ∑ k ∈ divisorsOf n, ∑ l, T k j l * MvPolynomial.expand k (s (quot k n) l))
    {n : Fin m →₀ ℕ} (hn : n ≠ 0) (j : Fin m) :
    b n j - ∑ i ∈ (range n.degree).filter fun i ↦ ∀ l, p ^ (i + 1) ∣ n l,
        ∑ c, S i.succPNat j c *
          MvPolynomial.expand (p ^ (i + 1)) (b (quot (p ^ (i + 1)) n) c) ∈
      (algebraMap (MvPolynomial I (localInt p)) (MvPolynomial I ℚ)).range := by
  have hp : p.Prime := Fact.out
  let G (i k : ℕ) : MvPolynomial I ℚ := ∑ l, (∑ c, S i.succPNat j c *
    MvPolynomial.expand (p ^ (i + 1)) (T (k / p ^ (i + 1)) c l)) *
      MvPolynomial.expand k (s (quot k n) l)
  have h1 (i : ℕ) (hi : ∀ l, p ^ (i + 1) ∣ n l) : ∑ c, S i.succPNat j c *
      MvPolynomial.expand (p ^ (i + 1)) (b (quot (p ^ (i + 1)) n) c) =
        ∑ k ∈ (divisorsOf n).filter (p ^ (i + 1) ∣ ·), G i k := by
    have hq0 : p ^ (i + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    rw [← sum_divisorsOf_quot hq0 hn hi]
    simp only [hb _ (quot_ne_zero hn hi), map_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [map_mul, quot_quot, ← MvPolynomial.expand_mul, Nat.mul_div_cancel_left _
      (Nat.pos_of_ne_zero hq0), mul_assoc]
  have h2 : ∑ i ∈ (range n.degree).filter fun i ↦ ∀ l, p ^ (i + 1) ∣ n l,
      ∑ k ∈ (divisorsOf n).filter (p ^ (i + 1) ∣ ·), G i k =
        ∑ k ∈ divisorsOf n, ∑ i ∈ (range k).filter fun i ↦ p ^ (i + 1) ∣ k, G i k := by
    refine sum_comm' fun i k ↦ ?_
    rw [mem_filter, mem_filter, mem_filter, mem_range, mem_range]
    have hik (hk : k ∈ divisorsOf n) (h : p ^ (i + 1) ∣ k) : i < k ∧ k ≤ n.degree := by
      obtain ⟨h1, h2⟩ := mem_Icc.1 (mem_filter.1 hk).1
      have h3 := Nat.le_of_dvd h1 h
      have h4 : i + 1 < p ^ (i + 1) := Nat.lt_pow_self hp.one_lt
      exact ⟨by omega, h2⟩
    constructor
    · rintro ⟨-, hk, h⟩
      exact ⟨⟨(hik hk h).1, h⟩, hk⟩
    · rintro ⟨⟨-, h⟩, hk⟩
      obtain ⟨h1, h2⟩ := hik hk h
      exact ⟨⟨by omega, fun l ↦ h.trans ((mem_filter.1 hk).2 l)⟩, hk, h⟩
  rw [sum_congr rfl fun i hi ↦ h1 i (mem_filter.1 hi).2, h2, hb n hn, ← sum_sub_distrib]
  refine sum_mem fun k _ ↦ ?_
  rw [sum_comm, ← sum_sub_distrib]
  refine sum_mem fun l _ ↦ ?_
  rw [← sum_mul, ← sub_mul]
  refine mul_mem (hT k j l) ?_
  obtain ⟨g, hg⟩ := hs (quot k n) l
  exact ⟨MvPolynomial.expand k g, by
    rw [← hg, algebraMap_mvPolynomial, algebraMap_mvPolynomial, MvPolynomial.map_expand]⟩

end ComplementaryLemmas.FunctionalEquation
