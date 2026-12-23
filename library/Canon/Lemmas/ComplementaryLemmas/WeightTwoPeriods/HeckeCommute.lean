import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.HeckeCoefficients

/-!
# The Hecke operators of weight two commute

## Main results

* `ComplementaryLemmas.WeightTwoPeriods.gamma0Hecke_commute`
-/

open UpperHalfPlane CongruenceSubgroup
open scoped ModularForm

noncomputable section

namespace ComplementaryLemmas.WeightTwoPeriods

/-- The pairs `(a, b)` that occur in the coefficient of `q ^ x` in `T_m T_y f`. -/
def heckePairs (m x y : ℕ) : Finset (ℕ × ℕ) :=
  {p ∈ m.divisors ×ˢ y.divisors | p.1 ∣ x ∧ p.2 ∣ m / p.1 * (x / p.1)}

/-- Exchange of `x` and `y`. -/
def heckeSwap (m : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (Nat.gcd p.2 (m / p.1), p.1 * (p.2 / Nat.gcd p.2 (m / p.1)))

/-- The shape of the pairs. -/
theorem exists_of_mem_heckePairs {m x y : ℕ} {p : ℕ × ℕ} (hp : p ∈ heckePairs m x y) :
    ∃ a g b u v w : ℕ, 0 < a ∧ 0 < g ∧ Nat.Coprime b u ∧ p = (a, b * g) ∧ m = a * (u * g) ∧
      x = a * (b * v) ∧ y = b * g * w := by
  obtain ⟨a, c⟩ := p
  simp only [heckePairs, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors] at hp
  obtain ⟨⟨⟨⟨m', rfl⟩, hm⟩, ⟨w, rfl⟩, hy⟩, ⟨x', rfl⟩, h⟩ := hp
  have ha : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul hm)
  have hc : 0 < c := Nat.pos_of_ne_zero (left_ne_zero_of_mul hy)
  rw [Nat.mul_div_cancel_left _ ha, Nat.mul_div_cancel_left _ ha] at h
  obtain ⟨g, b, u, hg, hbu, rfl, rfl⟩ :=
    Nat.exists_coprime' (m := c) (n := m') (Nat.gcd_pos_of_pos_left _ hc)
  rw [mul_right_comm] at h
  obtain ⟨v, rfl⟩ := hbu.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_right hg h)
  exact ⟨a, g, b, u, v, w, ha, hg, hbu, rfl, rfl, rfl, rfl⟩

/-- The exchange on the pairs. -/
theorem heckeSwap_eq {a g b u : ℕ} (ha : 0 < a) (hg : 0 < g) (h : Nat.Coprime b u) :
    heckeSwap (a * (u * g)) (a, b * g) = (g, a * b) := by
  have h1 : Nat.gcd (b * g) (u * g) = g := by rw [Nat.gcd_mul_right, h.gcd_eq_one, one_mul]
  simp only [heckeSwap, Nat.mul_div_cancel_left _ ha, h1, Nat.mul_div_cancel _ hg]

/-- The exchange carries pairs to pairs. -/
theorem heckeSwap_mem {m x y : ℕ} (hm : m ≠ 0) (hx : x ≠ 0) {p : ℕ × ℕ}
    (hp : p ∈ heckePairs m x y) : heckeSwap m p ∈ heckePairs m y x := by
  obtain ⟨a, g, b, u, v, w, ha, hg, h, rfl, rfl, rfl, rfl⟩ := exists_of_mem_heckePairs hp
  rw [heckeSwap_eq ha hg h]
  simp only [heckePairs, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors]
  refine ⟨⟨⟨⟨a * u, by ring⟩, hm⟩, ⟨v, by ring⟩, hx⟩, ⟨b * w, by ring⟩, ?_⟩
  rw [show a * (u * g) = g * (a * u) by ring, show b * g * w = g * (b * w) by ring,
    Nat.mul_div_cancel_left _ hg, Nat.mul_div_cancel_left _ hg]
  exact ⟨u * w, by ring⟩

/-- The exchange is an involution. -/
theorem heckeSwap_heckeSwap {m x y : ℕ} {p : ℕ × ℕ} (hp : p ∈ heckePairs m x y) :
    heckeSwap m (heckeSwap m p) = p := by
  obtain ⟨a, g, b, u, v, w, ha, hg, h, rfl, rfl, rfl, rfl⟩ := exists_of_mem_heckePairs hp
  rw [heckeSwap_eq ha hg h, show a * (u * g) = g * (u * a) by ring, mul_comm a b,
    heckeSwap_eq hg ha h, mul_comm]

/-- The sum over the pairs is symmetric in `x` and `y`. -/
theorem sum_heckePairs_comm {m x y : ℕ} (hm : m ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) (F : ℕ → ℂ) :
    ∑ p ∈ heckePairs m x y, F (p.1 * p.2) = ∑ p ∈ heckePairs m y x, F (p.1 * p.2) := by
  refine Finset.sum_nbij' (heckeSwap m) (heckeSwap m) (fun p hp ↦ heckeSwap_mem hm hx hp)
    (fun p hp ↦ heckeSwap_mem hm hy hp) (fun p hp ↦ heckeSwap_heckeSwap hp)
    (fun p hp ↦ heckeSwap_heckeSwap hp) fun p hp ↦ ?_
  obtain ⟨a, g, b, u, v, w, ha, hg, h, rfl, rfl, rfl, rfl⟩ := exists_of_mem_heckePairs hp
  rw [heckeSwap_eq ha hg h]
  congr 1
  ring

/-- The sum over the pairs is symmetric in `m` and `x`. -/
theorem heckePairs_comm {m x y : ℕ} (hm : m ≠ 0) (hx : x ≠ 0) :
    heckePairs m x y = heckePairs x m y := by
  ext p
  simp only [heckePairs, Finset.mem_filter, Finset.mem_product, Nat.mem_divisors, mul_comm]
  tauto

variable {N : ℕ} [NeZero N]

/-- The index of the coefficient of `f` that belongs to a pair. -/
theorem heckePairs_index {m n k a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hm : a ∣ m) (hk : a ∣ k)
    (hn : b ∣ n) (h : b ∣ m / a * (k / a)) :
    n / b * (m / a * (k / a) / b) = m * n * k / (a * b) ^ 2 := by
  obtain ⟨m, rfl⟩ := hm
  obtain ⟨k, rfl⟩ := hk
  obtain ⟨n, rfl⟩ := hn
  rw [Nat.mul_div_cancel_left _ ha, Nat.mul_div_cancel_left _ ha] at h ⊢
  obtain ⟨t, ht⟩ := h
  rw [ht, Nat.mul_div_cancel_left _ hb, Nat.mul_div_cancel_left _ hb,
    show a * m * (b * n) * (a * k) = (a * b) ^ 2 * (n * t) by linear_combination a ^ 2 * b * n * ht,
    Nat.mul_div_cancel_left _ (by positivity)]

/-- The coefficients of `T_m T_n f`. -/
theorem coeff_gamma0Hecke_gamma0Hecke (f : CuspForm (Gamma0 N) 2) (m n k : ℕ) :
    (qExpansion 1 (CuspForm.gamma0Hecke N m (CuspForm.gamma0Hecke N n f))).coeff k =
      ∑ p ∈ heckePairs m k n, if (p.1 * p.2).Coprime N then ((p.1 * p.2 : ℕ) : ℂ) *
        (qExpansion 1 f).coeff (m * n * k / (p.1 * p.2) ^ 2) else 0 := by
  rw [coeff_gamma0Hecke, Finset.sum_filter, heckePairs, Finset.sum_filter, Finset.sum_product,
    Nat.sum_divisorsAntidiagonal fun a d ↦ if a.Coprime N ∧ a ∣ k then
      (a : ℂ) * (qExpansion 1 (CuspForm.gamma0Hecke N n f)).coeff (d * (k / a)) else 0]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [coeff_gamma0Hecke, Finset.sum_filter,
    Nat.sum_divisorsAntidiagonal fun b d ↦ if b.Coprime N ∧ b ∣ m / a * (k / a) then
      (b : ℂ) * (qExpansion 1 f).coeff (d * (m / a * (k / a) / b)) else 0]
  have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
  split_ifs with h
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb0 : 0 < b := Nat.pos_of_mem_divisors hb
    simp only [Nat.coprime_mul_iff_left, h.2, true_and]
    by_cases h1 : b ∣ m / a * (k / a)
    · by_cases h2 : b.Coprime N
      · rw [if_pos ⟨h2, h1⟩, if_pos h1, if_pos ⟨h.1, h2⟩, heckePairs_index ha0 hb0
          (Nat.dvd_of_mem_divisors ha) h.2 (Nat.dvd_of_mem_divisors hb) h1, Nat.cast_mul,
          ← mul_assoc (a : ℂ)]
      · rw [if_neg fun h ↦ h2 h.1, if_pos h1, if_neg fun h ↦ h2 h.2, mul_zero]
    · rw [if_neg fun h ↦ h1 h.2, if_neg h1, mul_zero]
  · refine (Finset.sum_eq_zero fun b _ ↦ ?_).symm
    rw [ite_eq_right_iff]
    intro h1
    rw [if_neg fun h2 ↦ h ⟨(Nat.coprime_mul_iff_left.1 h2).1, h1.1⟩]

/-- **The Hecke operators of weight two commute.** -/
theorem gamma0Hecke_commute (m n : ℕ) :
    Commute (CuspForm.gamma0Hecke N m) (CuspForm.gamma0Hecke N n) := by
  refine LinearMap.ext fun f ↦ DFunLike.ext _ _ fun τ ↦ ?_
  have h1 (g : CuspForm (Gamma0 N) 2) := ModularForm.hasSum_qExpansion (f := g) one_pos
    (one_mem_strictPeriods_gamma0 N) τ
  have h2 : qExpansion 1 (CuspForm.gamma0Hecke N m (CuspForm.gamma0Hecke N n f)) =
      qExpansion 1 (CuspForm.gamma0Hecke N n (CuspForm.gamma0Hecke N m f)) := by
    ext k
    rw [coeff_gamma0Hecke_gamma0Hecke, coeff_gamma0Hecke_gamma0Hecke, mul_comm n m]
    rcases eq_or_ne m 0 with rfl | hm
    · simp [heckePairs]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [heckePairs]
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [heckePairs, dvd_zero, Nat.zero_div, mul_zero, and_self, Finset.filter_true,
        Finset.sum_product]
      rw [Finset.sum_comm]
      simp only [mul_comm]
    let F (e : ℕ) : ℂ := if e.Coprime N then (e : ℂ) *
      (qExpansion 1 f).coeff (m * n * k / e ^ 2) else 0
    exact (sum_heckePairs_comm hm hk hn F).trans (by
      rw [heckePairs_comm hm hn, sum_heckePairs_comm hn hm hk F])
  have h3 := h1 (CuspForm.gamma0Hecke N m (CuspForm.gamma0Hecke N n f))
  rw [h2] at h3
  exact h3.unique (h1 _)

end ComplementaryLemmas.WeightTwoPeriods
