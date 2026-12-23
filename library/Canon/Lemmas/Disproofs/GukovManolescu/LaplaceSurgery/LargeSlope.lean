import Canon.GukovManolescu.Zhat

/-!
# The transform of a series for a large slope

Let `F` be a series in odd powers of `x^{1/2}`, odd under `x ↦ x⁻¹`, whose exponents of `q` grow at
most quadratically.  For large `r` the transform `L_{-1/r}` of `(x^{1/(2r)} - x^{-1/(2r)}) F` is
defined, and its lowest coefficients depend only on the lowest coefficient of `F`.

## Main results

* `Disproofs.GukovManolescu.isLaplaceDefined_of_growth`: the transform is defined.
* `Disproofs.GukovManolescu.laplaceCoeff_surgerySeries`: the transform.
* `Disproofs.GukovManolescu.finsum_coeff_low`: its lowest coefficients.
* `Disproofs.GukovManolescu.exists_growth_of_isLaplaceDefined`: one defined transform bounds the
  growth.

Lemma-level file: no notion of the library is defined here.
-/

open _root_.GukovManolescu

noncomputable section

namespace Disproofs.GukovManolescu

/-- The coefficient at a power of `x^{1/2}`. -/
theorem coeffAtExponent_half (φ : ℤ → HahnSeries ℚ ℚ) (k : ℤ) :
    coeffAtExponent φ (k / 2) = φ k := by
  rw [coeffAtExponent, mul_div_cancel₀ _ (two_ne_zero : (2 : ℚ) ≠ 0), Rat.den_intCast, if_pos rfl,
    Rat.num_intCast]

/-- Only powers of `x^{1/2}` have a coefficient. -/
theorem exists_of_coeffAtExponent {φ : ℤ → HahnSeries ℚ ℚ} {w v : ℚ}
    (h : (coeffAtExponent φ w).coeff v ≠ 0) : ∃ k : ℤ, w = k / 2 ∧ (φ k).coeff v ≠ 0 := by
  have hden : (2 * w).den = 1 := by
    by_contra hden
    rw [coeffAtExponent, if_neg hden] at h
    exact h rfl
  have hw : w = ((2 * w).num : ℚ) / 2 := by
    rw [Rat.coe_int_num_of_den_eq_one hden, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℚ) ≠ 0)]
  refine ⟨_, hw, ?_⟩
  rwa [coeffAtExponent, if_pos hden] at h

variable {φ : ℤ → HahnSeries ℚ ℚ} {C : ℚ} {r : ℕ}

/-- For a large slope the transform raises the exponents. -/
theorem le_of_coeff_ne_zero (hC : 0 ≤ C)
    (hgrow : ∀ (k : ℤ) (e : ℚ), (φ k).coeff e ≠ 0 → -(C * (k ^ 2 + 1)) ≤ e)
    (hr : 4 * (C + 1) ≤ r) {δ : ℚ} (hδ : δ = 1 / (2 * r) ∨ δ = -(1 / (2 * r))) {k : ℤ} {v : ℚ}
    (hv : (φ k).coeff v ≠ 0) : (k : ℚ) ^ 2 / 2 - C ≤ v + r * (k / 2 + δ) ^ 2 := by
  have hr0 : (0 : ℚ) < r := by linarith
  have h1 := hgrow k v hv
  have h2 : |(k : ℚ)| ≤ (k : ℚ) ^ 2 := by
    have : |k| ≤ k ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg k]
    exact_mod_cast this
  have h3 : r * ((k : ℚ) / 2 + δ) ^ 2 = r / 4 * k ^ 2 + (r * δ) * k + r * δ ^ 2 := by ring
  have h4 : -|(k : ℚ)| / 2 ≤ (r * δ) * k := by
    rcases hδ with h | h
    · rw [h, show (r : ℚ) * (1 / (2 * r)) = 1 / 2 by field_simp]
      linarith [neg_abs_le (k : ℚ)]
    · rw [h, show (r : ℚ) * -(1 / (2 * r)) = -(1 / 2) by field_simp]
      linarith [le_abs_self (k : ℚ)]
  have h5 : 0 ≤ r * δ ^ 2 := by positivity
  have h6 := mul_le_mul_of_nonneg_right hr (sq_nonneg (k : ℚ))
  rw [h3]
  linarith

/-- A bound on the exponent leaves finitely many powers of `x`. -/
theorem finite_sq_le (B : ℚ) : {k : ℤ | (k : ℚ) ^ 2 / 2 ≤ B}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * B)
  refine (Set.finite_Icc (-(N : ℤ)) N).subset fun k hk => ?_
  have h1 : ((k ^ 2 : ℤ) : ℚ) ≤ ((N : ℤ) : ℚ) := by
    push_cast
    linarith [show (k : ℚ) ^ 2 / 2 ≤ B from hk]
  have h2 : k ^ 2 ≤ N := Int.cast_le.1 h1
  exact ⟨by nlinarith, by nlinarith⟩

/-- **For a large slope the transform is defined.** -/
theorem isLaplaceDefined_of_growth (hC : 0 ≤ C)
    (hgrow : ∀ (k : ℤ) (e : ℚ), (φ k).coeff e ≠ 0 → -(C * (k ^ 2 + 1)) ≤ e)
    (hfin : ∀ (k : ℤ) (N : ℚ), {e | (φ k).coeff e ≠ 0 ∧ e < N}.Finite)
    (hr : 4 * (C + 1) ≤ r) (b : ℚ) : IsLaplaceDefined (-1) r b (surgerySeries r φ) := by
  intro N
  set S : ℚ → Set (ℚ × ℚ) := fun δ => ⋃ k ∈ {k : ℤ | (k : ℚ) ^ 2 / 2 ≤ N + C},
    (fun v => ((k : ℚ) / 2 + δ, v)) '' {e | (φ k).coeff e ≠ 0 ∧ e < N} with hS
  have hSfin : ∀ δ, (S δ).Finite := fun δ =>
    (finite_sq_le (N + C)).biUnion fun k _ => (hfin k N).image _
  have hmem : ∀ (δ u v : ℚ), (δ = 1 / (2 * r) ∨ δ = -(1 / (2 * r))) →
      (coeffAtExponent φ (u - δ)).coeff v ≠ 0 → v - r * u ^ 2 / (-1 : ℤ) < N → (u, v) ∈ S δ := by
    intro δ u v hδ hv hN
    obtain ⟨k, hk, hkv⟩ := exists_of_coeffAtExponent hv
    have hu : u = k / 2 + δ := by linarith
    have h1 := le_of_coeff_ne_zero hC hgrow hr hδ hkv
    have h2 : 0 ≤ (r : ℚ) * u ^ 2 := by positivity
    rw [← hu] at h1
    push_cast at hN
    rw [div_neg, div_one] at hN
    refine Set.mem_biUnion (x := k) (show (k : ℚ) ^ 2 / 2 ≤ N + C by linarith) ⟨v, ⟨hkv, ?_⟩, ?_⟩
    · linarith
    · rw [hu]
  refine ((hSfin (1 / (2 * r))).union (hSfin (-(1 / (2 * r))))).subset ?_
  rintro ⟨u, v⟩ ⟨-, hv, hN⟩
  by_cases h : (coeffAtExponent φ (u - 1 / (2 * r))).coeff v = 0
  · refine Or.inr (hmem _ u v (Or.inr rfl) ?_ hN)
    rw [sub_neg_eq_add]
    intro h'
    refine hv ?_
    simp only [surgerySeries]
    rw [HahnSeries.coeff_sub, h, h', sub_zero]
  · exact Or.inl (hmem _ u v (Or.inl rfl) h hN)

/-- The sum over the powers of `x` of one of the two halves of the product with the binomial. -/
theorem finsum_coeffAtExponent (φ : ℤ → HahnSeries ℚ ℚ) (r : ℕ) (δ e : ℚ) :
    ∑ᶠ u : ℚ, (coeffAtExponent φ (u - δ)).coeff (e - r * u ^ 2) =
      ∑ᶠ k : ℤ, (φ k).coeff (e - r * (k / 2 + δ) ^ 2) := by
  have hinj : Function.Injective fun k : ℤ => (k : ℚ) / 2 + δ := fun k k' h => by
    exact_mod_cast (div_left_inj' (two_ne_zero : (2 : ℚ) ≠ 0)).1 (add_right_cancel h)
  have h : ∀ k : ℤ, (φ k).coeff (e - r * ((k : ℚ) / 2 + δ) ^ 2) =
      (coeffAtExponent φ ((k : ℚ) / 2 + δ - δ)).coeff (e - r * ((k : ℚ) / 2 + δ) ^ 2) := fun k => by
    rw [add_sub_cancel_right, coeffAtExponent_half]
  rw [finsum_congr h, ← finsum_mem_range (f := fun u : ℚ =>
    (coeffAtExponent φ (u - δ)).coeff (e - r * u ^ 2)) hinj, finsum_mem_def,
    Set.indicator_eq_self.2 fun u hu => ?_]
  obtain ⟨k, hk, -⟩ := exists_of_coeffAtExponent hu
  exact ⟨k, by simp only; linarith⟩

/-- **The transform for a large slope**, for an odd series in odd powers of `x^{1/2}`. -/
theorem laplaceCoeff_surgerySeries (hC : 0 ≤ C)
    (hgrow : ∀ (k : ℤ) (e : ℚ), (φ k).coeff e ≠ 0 → -(C * (k ^ 2 + 1)) ≤ e)
    (hodd : ∀ k, φ (-k) = -φ k) (heven : ∀ k, Even k → φ k = 0) (hr : 4 * (C + 1) ≤ r) (i : ℤ)
    (e : ℚ) : laplaceCoeff (-1) r (i + ((r : ℚ) - 1) / 2) (surgerySeries r φ) e =
      2 * ∑ᶠ k : ℤ, (φ k).coeff (e - r * (k / 2 + 1 / (2 * r)) ^ 2) := by
  have hr0 : (0 : ℚ) < r := by linarith
  set δ : ℚ := 1 / (2 * r) with hδ
  have hrδ : r * δ = 1 / 2 := by rw [hδ]; field_simp
  -- the powers of `x` that occur
  have hcond : ∀ u v ε : ℚ, (ε = δ ∨ ε = -δ) → (coeffAtExponent φ (u - ε)).coeff v ≠ 0 →
      ∃ j : ℤ, (r : ℚ) * u - (i + ((r : ℚ) - 1) / 2) = (-1 : ℤ) * j := by
    intro u v ε hε hv
    obtain ⟨k, hk, hkv⟩ := exists_of_coeffAtExponent hv
    have hkodd : Odd k := (Int.even_or_odd k).resolve_left fun h => hkv (by rw [heven k h]; rfl)
    obtain ⟨m, rfl⟩ := hkodd
    have hu : u = ((2 * m + 1 : ℤ) : ℚ) / 2 + ε := by linarith
    rcases hε with h | h
    · refine ⟨i - r * m - 1, ?_⟩
      rw [hu, h]
      push_cast
      linear_combination hrδ
    · refine ⟨i - r * m, ?_⟩
      rw [hu, h]
      push_cast
      linear_combination -hrδ
  have hfin : ∀ ε : ℚ, (ε = δ ∨ ε = -δ) →
      (Function.support fun u : ℚ => (coeffAtExponent φ (u - ε)).coeff (e - r * u ^ 2)).Finite := by
    intro ε hε
    refine ((finite_sq_le (e + C)).image fun k : ℤ => (k : ℚ) / 2 + ε).subset fun u hu => ?_
    obtain ⟨k, hk, hkv⟩ := exists_of_coeffAtExponent hu
    have hu' : u = k / 2 + ε := by linarith
    have h1 := le_of_coeff_ne_zero hC hgrow hr hε hkv
    rw [← hu'] at h1
    exact ⟨k, show (k : ℚ) ^ 2 / 2 ≤ e + C by linarith, hu'.symm⟩
  have hsum : laplaceCoeff (-1) r (i + ((r : ℚ) - 1) / 2) (surgerySeries r φ) e =
      ∑ᶠ u : ℚ, ((coeffAtExponent φ (u - δ)).coeff (e - r * u ^ 2) -
        (coeffAtExponent φ (u - -δ)).coeff (e - r * u ^ 2)) := by
    rw [laplaceCoeff]
    refine finsum_congr fun u => ?_
    have he : e + r * u ^ 2 / (-1 : ℤ) = e - r * u ^ 2 := by push_cast; ring
    rw [he]
    split_ifs with h
    · rw [surgerySeries, HahnSeries.coeff_sub, sub_neg_eq_add]
    · have h1 : (coeffAtExponent φ (u - δ)).coeff (e - r * u ^ 2) = 0 := by
        by_contra hc
        exact h (hcond u _ δ (Or.inl rfl) hc)
      have h2 : (coeffAtExponent φ (u - -δ)).coeff (e - r * u ^ 2) = 0 := by
        by_contra hc
        exact h (hcond u _ (-δ) (Or.inr rfl) hc)
      rw [h1, h2, sub_zero]
  have hneg : ∑ᶠ k : ℤ, (φ k).coeff (e - r * (k / 2 + -δ) ^ 2) =
      -∑ᶠ k : ℤ, (φ k).coeff (e - r * (k / 2 + δ) ^ 2) := by
    rw [← finsum_comp_equiv (Equiv.neg ℤ), ← finsum_neg_distrib]
    refine finsum_congr fun k => ?_
    rw [Equiv.neg_apply, hodd, HahnSeries.coeff_neg]
    push_cast
    rw [show (-(k : ℚ) / 2 + -δ) ^ 2 = (k / 2 + δ) ^ 2 by ring]
  rw [hsum, finsum_sub_distrib (hfin δ (Or.inl rfl)) (hfin (-δ) (Or.inr rfl)),
    finsum_coeffAtExponent, finsum_coeffAtExponent, hneg]
  ring

/-- For a large slope only the lowest powers of `x` enter the lowest powers of `q`. -/
theorem finsum_coeff_low (hC : 0 ≤ C)
    (hgrow : ∀ (k : ℤ) (e : ℚ), (φ k).coeff e ≠ 0 → -(C * (k ^ 2 + 1)) ≤ e)
    (hodd : ∀ k, φ (-k) = -φ k) {m : ℕ} (hm : 0 < m) (hmin : ∀ k : ℤ, |k| < m → φ k = 0) {W x : ℚ}
    (hx : x < W) (hr : 4 * (m + 1) * (|W| + 1 + 2 * C) ≤ r) :
    ∑ᶠ k : ℤ, (φ k).coeff (x + r * m ^ 2 / 4 + 1 / (4 * r) - r * (k / 2 + 1 / (2 * r)) ^ 2) =
      (φ m).coeff (x - m / 2) - (φ m).coeff (x + m / 2) := by
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
  have hr0 : (0 : ℚ) < r := lt_of_lt_of_le (by positivity) hr
  have hexp : ∀ k : ℤ, x + r * m ^ 2 / 4 + 1 / (4 * r) - r * ((k : ℚ) / 2 + 1 / (2 * r)) ^ 2 =
      x + r * (m ^ 2 - k ^ 2) / 4 - k / 2 := fun k => by
    field_simp
    ring
  have hsupp : (Function.support fun k : ℤ => (φ k).coeff
      (x + r * m ^ 2 / 4 + 1 / (4 * r) - r * (k / 2 + 1 / (2 * r)) ^ 2)) ⊆
      (({(m : ℤ), -(m : ℤ)} : Finset ℤ) : Set ℤ) := by
    intro k hk
    have hk' : (φ k).coeff (x + r * (m ^ 2 - k ^ 2) / 4 - k / 2) ≠ 0 := by
      rw [← hexp]
      exact hk
    have h1 : ¬ |k| < m := fun h => hk' (by rw [hmin k h]; rfl)
    have h2 : ¬ (m : ℤ) < |k| := by
      intro hlt
      have h3 := hgrow k _ hk'
      have h4 : (m : ℚ) + 1 ≤ |(k : ℚ)| := by exact_mod_cast hlt
      have h5 : ((m : ℚ) + 1) ^ 2 ≤ (k : ℚ) ^ 2 := by
        rw [← sq_abs (k : ℚ)]
        exact pow_le_pow_left₀ (by positivity) h4 2
      have h6 : (k : ℚ) ^ 2 ≤ (m + 1) * (k ^ 2 - m ^ 2) := by nlinarith
      have h7 : |(k : ℚ)| ≤ (k : ℚ) ^ 2 := by
        rw [← sq_abs (k : ℚ)]
        nlinarith
      have h8 : 1 ≤ (k : ℚ) ^ 2 := by nlinarith
      have h9 : r * ((k : ℚ) ^ 2 - m ^ 2) / 4 < (|W| + 1 + 2 * C) * k ^ 2 := by
        linarith [le_abs_self W, neg_abs_le (k : ℚ), mul_le_mul_of_nonneg_left h8 hC,
          mul_le_mul_of_nonneg_left h8 (abs_nonneg W)]
      have h10 := mul_le_mul_of_nonneg_left h6 hr0.le
      have h11 := mul_le_mul_of_nonneg_right hr (sq_nonneg (k : ℚ))
      have h12 := mul_lt_mul_of_pos_left h9 (show (0 : ℚ) < m + 1 by positivity)
      linarith
    have h3 : |k| = m := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
    rw [Finset.coe_pair]
    exact eq_or_eq_neg_of_abs_eq h3
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_pair (by omega), hexp, hexp, hodd,
    HahnSeries.coeff_neg, ← sub_eq_add_neg]
  push_cast
  congr 2 <;> ring

/-- The product with the binomial at the power of `x` above `x^{k/2}`, `k` odd. -/
theorem surgerySeries_half (φ : ℤ → HahnSeries ℚ ℚ) (r : ℕ) (k : ℤ) :
    surgerySeries r φ (k / 2 + 1 / (2 * r)) =
      φ k - coeffAtExponent φ (k / 2 + 1 / r) := by
  rw [surgerySeries, add_sub_cancel_right, coeffAtExponent_half]
  congr 2
  ring

/-- **A series with one defined transform has exponents that grow at most quadratically.** -/
theorem exists_growth_of_isLaplaceDefined (hodd : ∀ k, φ (-k) = -φ k)
    (heven : ∀ k, Even k → φ k = 0) (hr : 0 < r) {i : ℤ}
    (h : IsLaplaceDefined (-1) r (i + ((r : ℚ) - 1) / 2) (surgerySeries r φ)) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ (k : ℤ) (e : ℚ), (φ k).coeff e ≠ 0 → -(C * (k ^ 2 + 1)) ≤ e := by
  have hr0 : (0 : ℚ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℚ) ≤ r := by exact_mod_cast hr
  -- the finitely many low terms
  obtain ⟨B, hB⟩ := ((h 0).image fun uv => -uv.2).bddAbove
  have hlow : ∀ k : ℤ, Odd k → ∀ e,
      (surgerySeries r φ ((k : ℚ) / 2 + 1 / (2 * r))).coeff e ≠ 0 →
      -(r * ((k : ℚ) / 2 + 1 / (2 * r)) ^ 2 + |B|) ≤ e := by
    rintro k ⟨m, rfl⟩ e he
    set u : ℚ := ((2 * m + 1 : ℤ) : ℚ) / 2 + 1 / (2 * r) with hu
    have h2 : 0 ≤ r * u ^ 2 := by positivity
    by_cases hN : e - r * u ^ 2 / (-1 : ℤ) < 0
    · have hmem : (u, e) ∈ {uv : ℚ × ℚ | (∃ j : ℤ, (r : ℚ) * uv.1 - (i + ((r : ℚ) - 1) / 2) =
          (-1 : ℤ) * j) ∧ (surgerySeries r φ uv.1).coeff uv.2 ≠ 0 ∧
          uv.2 - r * uv.1 ^ 2 / (-1 : ℤ) < 0} := by
        refine ⟨⟨i - r * m - 1, ?_⟩, he, hN⟩
        simp only [hu]
        push_cast
        field_simp
        ring
      have h1 : -e ≤ B := hB ⟨(u, e), hmem, rfl⟩
      linarith [le_abs_self B]
    · push_cast at hN
      rw [div_neg, div_one] at hN
      linarith [abs_nonneg B]
  have hlow' : ∀ k : ℤ, Odd k → ∀ e,
      (surgerySeries r φ ((k : ℚ) / 2 + 1 / (2 * r))).coeff e ≠ 0 → -(r * k ^ 2 + |B|) ≤ e := by
    intro k hk e he
    refine le_trans ?_ (hlow k hk e he)
    have h1 : 1 / (2 * (r : ℚ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    have h2 : 0 < 1 / (2 * (r : ℚ)) := by positivity
    have h3 : (1 : ℚ) ≤ |(k : ℚ)| := by
      have : 1 ≤ |k| := Int.one_le_abs (by rintro rfl; simp at hk)
      exact_mod_cast this
    have h4 : ((k : ℚ) / 2 + 1 / (2 * r)) ^ 2 ≤ (k : ℚ) ^ 2 := by
      rw [sq_le_sq, abs_le]
      constructor <;> linarith [le_abs_self (k : ℚ), neg_abs_le (k : ℚ)]
    have h5 := mul_le_mul_of_nonneg_left h4 hr0.le
    linarith
  -- the coefficients of the series
  have hpos : ∀ (k : ℤ), Odd k → 0 < k → ∀ e, (φ k).coeff e ≠ 0 → -(r * k ^ 2 + |B|) ≤ e := by
    rcases Nat.lt_or_ge 1 r with h2r | h2r
    · intro k hk _ e he
      refine hlow' k hk e ?_
      have h0 : (coeffAtExponent φ ((k : ℚ) / 2 + 1 / r)).coeff e = 0 := by
        by_contra hc
        obtain ⟨k', hk', hc'⟩ := exists_of_coeffAtExponent hc
        have h1 : (r : ℚ) * (k' - k) = 2 := by
          field_simp at hk'
          linarith
        have h2 : (r : ℤ) * (k' - k) = 2 := by exact_mod_cast h1
        have h3 : k' - k = 1 := by
          have h4 : 0 < k' - k := by
            by_contra hle
            nlinarith
          nlinarith
        refine hc' ?_
        rw [show k' = k + 1 by omega, heven _ hk.add_one]
        rfl
      rwa [surgerySeries_half, HahnSeries.coeff_sub, h0, sub_zero]
    · have hr' : r = 1 := by omega
      subst hr'
      have hG : ∀ k : ℤ, surgerySeries 1 φ ((k : ℚ) / 2 + 1 / (2 * (1 : ℕ))) =
          φ k - φ (k + 2) := fun k => by
        rw [surgerySeries_half, ← coeffAtExponent_half φ (k + 2)]
        congr 2
        push_cast
        ring
      have hind : ∀ (m : ℕ) (e : ℚ), (φ (2 * m + 1)).coeff e ≠ 0 →
          -((2 * m + 1) ^ 2 + |B|) ≤ e := by
        intro m
        induction m with
        | zero =>
          intro e he
          have h1 := hlow' (-1) (by decide) e (by
            rw [hG, hodd, HahnSeries.coeff_sub, HahnSeries.coeff_neg]
            simp only [Nat.cast_zero, mul_zero, zero_add] at he
            rw [show (-1 + 2 : ℤ) = 1 by norm_num]
            intro h0
            exact he (by linarith))
          push_cast at h1 ⊢
          linarith
        | succ m ih =>
          intro e he
          by_cases h0 : (φ (2 * m + 1)).coeff e = 0
          · have h1 := hlow' (2 * m + 1) ⟨m, rfl⟩ e (by
              rw [hG, HahnSeries.coeff_sub, h0, zero_sub, neg_ne_zero]
              rwa [show (2 * m + 1 + 2 : ℤ) = 2 * (m + 1 : ℕ) + 1 by push_cast; ring])
            push_cast at h1 ⊢
            nlinarith [Nat.cast_nonneg (α := ℚ) m]
          · have h1 := ih e h0
            push_cast
            nlinarith [Nat.cast_nonneg (α := ℚ) m]
      rintro k ⟨m, rfl⟩ hm e he
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ m by omega)
      have h1 := hind m e he
      push_cast at h1 ⊢
      linarith
  have hall : ∀ (k : ℤ) (e : ℚ), (φ k).coeff e ≠ 0 → -(r * k ^ 2 + |B|) ≤ e := by
    intro k e he
    have hk : Odd k := (Int.even_or_odd k).resolve_left fun h => he (by rw [heven k h]; rfl)
    rcases lt_trichotomy k 0 with h | h | h
    · have h1 := hpos (-k) hk.neg (by omega) e (by
        rw [hodd, HahnSeries.coeff_neg]
        exact neg_ne_zero.2 he)
      push_cast at h1
      rwa [neg_sq] at h1
    · rw [h] at hk
      simp at hk
    · exact hpos k hk h e he
  refine ⟨r + |B|, by positivity, fun k e he => le_trans ?_ (hall k e he)⟩
  nlinarith [mul_nonneg (abs_nonneg B) (sq_nonneg (k : ℚ))]

end Disproofs.GukovManolescu

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
