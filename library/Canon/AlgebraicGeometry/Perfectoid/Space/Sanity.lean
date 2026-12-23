import Canon.AlgebraicGeometry.Perfectoid.Space
import Canon.AlgebraicGeometry.Perfectoid.Space.Widening.FurtherChecks
import Canon.Lemmas.HuberRing.DualNumberField
import Canon.Lemmas.HuberRing.IndiscreteIntegers
import Canon.Lemmas.HuberRing.LaurentSeriesField
import Mathlib.NumberTheory.Padics.Complex

/-!
# Checks on perfectoid Tate rings

Examples: the field `ℂ_p`, and every complete nonarchimedean field of characteristic `p` that is
perfect. Failures: `ℚ_p` (no `ϖ` with `ϖ ^ p ∣ p`), `ℂ_p` for another prime, `𝔽_p((X))`
(Frobenius is not onto), `ℤ` with the indiscrete topology (not Hausdorff), and the dual numbers
`ℂ_p[ε]` (not uniform). For complete nonarchimedean fields the notion is characterised by norms;
perfectoid fields are not discretely valued, and in characteristic `p` they are the perfect ones.
In general a perfectoid Tate ring is complete and reduced; the zero ring is one for every `p`, and
the only one for `p ≤ 1`; for `p ≥ 1` the notion agrees with Fontaine's form with Frobenius onto.
-/

namespace PerfectoidSpaceSanity

open Filter Topology NonarchimedeanField

section Field

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Perfectoid fields: a complete nonarchimedean field `K` is a perfectoid Tate ring for `p ≥ 1`
exactly when some nonzero `ϖ` of norm less than one has `‖p‖ ≤ ‖ϖ‖ ^ p` and every `x` in the
closed unit ball is a `p`-th power up to an error of norm at most `‖ϖ‖ ^ p`. -/
theorem isPerfectoidTateRing_iff_of_normedField {p : ℕ} (hp : p ≠ 0) :
    IsPerfectoidTateRing K p ↔ ∃ ϖ : K, ϖ ≠ 0 ∧ ‖ϖ‖ < 1 ∧ ‖(p : K)‖ ≤ ‖ϖ‖ ^ p ∧
      ∀ x : K, ‖x‖ ≤ 1 → ∃ y : K, ‖x - y ^ p‖ ≤ ‖ϖ‖ ^ p := by
  constructor
  · rintro ⟨-, -, -, -, ϖ, hϖ, ⟨c, hc, hpc⟩, hs, -⟩
    obtain ⟨h0, h1⟩ := isPseudoUniformizer_iff.1 hϖ
    refine ⟨ϖ, h0, h1, ?_, fun x hx => ?_⟩
    · rw [hpc, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (mem_powerBounded_iff.1 hc)
    · obtain ⟨y, -, c, hc, rfl⟩ := hs x (mem_powerBounded_iff.2 hx)
      refine ⟨y, ?_⟩
      rw [add_sub_cancel_left, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (mem_powerBounded_iff.1 hc)
  · rintro ⟨ϖ, h0, h1, hpϖ, hroot⟩
    have hϖp : 0 < ‖ϖ‖ ^ p := pow_pos (norm_pos_iff.2 h0) p
    have hϖp0 : ϖ ^ p ≠ 0 := pow_ne_zero p h0
    refine ⟨isTateRing, isUniformHuberRing, inferInstance, exists_le_nhds_of_cauchy, ϖ,
      isPseudoUniformizer_iff.2 ⟨h0, h1⟩, ⟨(p : K) / ϖ ^ p, mem_powerBounded_iff.2 ?_, ?_⟩,
      fun x hx => ?_, fun y _ ⟨c, hc, h⟩ => ?_⟩
    · rw [norm_div, norm_pow]
      exact div_le_one_of_le₀ hpϖ hϖp.le
    · rw [mul_div_cancel₀ _ hϖp0]
    · obtain ⟨y, hy⟩ := hroot x (mem_powerBounded_iff.1 hx)
      refine ⟨y, mem_powerBounded_iff.2 ?_, (x - y ^ p) / ϖ ^ p, mem_powerBounded_iff.2 ?_, ?_⟩
      · have h : ‖y ^ p‖ ≤ 1 := by
          have h2 : y ^ p = x + -(x - y ^ p) := by ring
          rw [h2]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (mem_powerBounded_iff.1 hx)
            (by rw [norm_neg]; exact hy.trans (pow_le_one₀ (norm_nonneg _) h1.le)))
        rw [norm_pow] at h
        exact (pow_le_one_iff_of_nonneg (norm_nonneg y) hp).1 h
      · rw [norm_div, norm_pow]
        exact div_le_one_of_le₀ hy hϖp.le
      · rw [mul_div_cancel₀ _ hϖp0, add_sub_cancel]
    · have hle : ‖y‖ ^ p ≤ ‖ϖ‖ ^ p := by
        rw [← norm_pow, h, norm_mul, norm_pow]
        exact mul_le_of_le_one_right hϖp.le (mem_powerBounded_iff.1 hc)
      have hle' : ‖y‖ ≤ ‖ϖ‖ := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hp).1 hle
      refine ⟨y / ϖ, mem_powerBounded_iff.2 ?_, (mul_div_cancel₀ _ h0).symm⟩
      rw [norm_div]
      exact div_le_one_of_le₀ hle' (norm_nonneg _)

/-- A complete nonarchimedean field of characteristic `p` that is perfect is a perfectoid Tate
ring: any nonzero `ϖ` of norm less than one serves, since `p = 0` and every element is a `p`-th
power. -/
theorem isPerfectoidTateRing_of_perfectRing (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    [PerfectRing K p] : IsPerfectoidTateRing K p := by
  obtain ⟨ϖ, h0, h1⟩ := NormedField.exists_norm_lt_one K
  refine (isPerfectoidTateRing_iff_of_normedField hp.out.ne_zero).2
    ⟨ϖ, norm_pos_iff.1 h0, h1, ?_, fun x _ => ?_⟩
  · rw [CharP.cast_eq_zero, norm_zero]
    exact pow_nonneg h0.le p
  · obtain ⟨y, hy⟩ := (bijective_frobenius K p).2 x
    refine ⟨y, ?_⟩
    rw [← hy, frobenius_def, sub_self, norm_zero]
    exact pow_nonneg h0.le p

/-- Perfectoid fields of characteristic `p` are perfect: in a complete nonarchimedean field of
characteristic `p` that is a perfectoid Tate ring, every element is a `p`-th power. An element of
the unit ball is a `p`-th power modulo every power of `ϖ ^ p` by successive approximation, and the
`p`-th powers form a closed set since `‖a - b‖ ^ p = ‖a ^ p - b ^ p‖`. -/
theorem exists_pow_eq_of_isPerfectoidTateRing (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    (h : IsPerfectoidTateRing K p) (x : K) : ∃ y : K, y ^ p = x := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  obtain ⟨ϖ, h0, h1, -, hroot⟩ := (isPerfectoidTateRing_iff_of_normedField hp0).1 h
  have hϖ : 0 < ‖ϖ‖ := norm_pos_iff.2 h0
  have key : ∀ a b : K, ‖a - b‖ ^ p = ‖a ^ p - b ^ p‖ := fun a b => by
    rw [← norm_pow, sub_pow_char]
  -- the unit ball: approximation to any order, then a limit
  have ball : ∀ x : K, ‖x‖ ≤ 1 → ∃ y : K, y ^ p = x := by
    intro x hx
    have approx : ∀ n : ℕ, ∃ y : K, ‖x - y ^ p‖ ≤ (‖ϖ‖ ^ p) ^ n := by
      intro n
      induction n with
      | zero => exact ⟨0, by rwa [zero_pow hp0, sub_zero, pow_zero]⟩
      | succ n ih =>
        obtain ⟨y, hy⟩ := ih
        have hn0 : (ϖ ^ p) ^ n ≠ 0 := pow_ne_zero n (pow_ne_zero p h0)
        obtain ⟨z, hz⟩ := hroot ((x - y ^ p) / (ϖ ^ p) ^ n) (by
          rw [norm_div, norm_pow, norm_pow]
          exact div_le_one_of_le₀ hy (pow_nonneg (pow_nonneg hϖ.le p) n))
        refine ⟨y + ϖ ^ n * z, ?_⟩
        have e : x - (y + ϖ ^ n * z) ^ p =
            (ϖ ^ p) ^ n * ((x - y ^ p) / (ϖ ^ p) ^ n - z ^ p) := by
          rw [add_pow_char, mul_pow, mul_sub, mul_div_cancel₀ _ hn0, ← pow_mul, ← pow_mul,
            mul_comm n p]
          ring
        rw [e, norm_mul, norm_pow, norm_pow, pow_succ]
        exact mul_le_mul_of_nonneg_left hz (pow_nonneg (pow_nonneg hϖ.le p) n)
    choose y hy using approx
    have hlim : Tendsto (fun n => y n ^ p) atTop (𝓝 x) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hϖ.le p)
          (pow_lt_one₀ hϖ.le h1 hp0))
      rw [norm_sub_rev]
      exact hy n
    have hc : CauchySeq y := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq (ε ^ p) (pow_pos hε p)
      refine ⟨N, fun m hm n hn => ?_⟩
      have := hN m hm n hn
      rw [dist_eq_norm, ← key] at this
      rw [dist_eq_norm]
      exact lt_of_pow_lt_pow_left₀ p hε.le this
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
    exact ⟨z, tendsto_nhds_unique (hz.pow p) hlim⟩
  -- the general case: scale into the unit ball by a power of `ϖ ^ p`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ‖(ϖ ^ k) ^ p * x‖ ≤ 1 := by
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx, mul_zero, norm_zero]; exact zero_le_one⟩
    · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (norm_pos_iff.2 hx)) h1
      refine ⟨k, ?_⟩
      rw [norm_mul, norm_pow, norm_pow]
      have h2 : (‖ϖ‖ ^ k) ^ p ≤ ‖ϖ‖ ^ k :=
        pow_le_of_le_one (pow_nonneg hϖ.le k) (pow_le_one₀ hϖ.le h1.le) hp0
      calc (‖ϖ‖ ^ k) ^ p * ‖x‖ ≤ ‖ϖ‖ ^ k * ‖x‖ := by gcongr
        _ ≤ ‖x‖⁻¹ * ‖x‖ := by gcongr
        _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)
  obtain ⟨y, hy⟩ := ball _ hk
  refine ⟨y / ϖ ^ k, ?_⟩
  rw [div_pow, hy, mul_div_cancel_left₀ _ (pow_ne_zero p (pow_ne_zero k h0))]

/-- For a complete nonarchimedean field of characteristic `p`, perfectoid means perfect. -/
theorem isPerfectoidTateRing_iff_perfectRing (p : ℕ) [hp : Fact p.Prime] [CharP K p] :
    IsPerfectoidTateRing K p ↔ PerfectRing K p := by
  constructor
  · intro h
    exact PerfectRing.ofSurjective K p fun x => by
      obtain ⟨y, hy⟩ := exists_pow_eq_of_isPerfectoidTateRing p h x
      exact ⟨y, by rw [frobenius_def, hy]⟩
  · intro h
    exact isPerfectoidTateRing_of_perfectRing p

/-- Perfectoid fields are not discretely valued: in a complete nonarchimedean field that is a
perfectoid Tate ring for `p ≥ 2`, above the norm of any element of the open unit ball there is a
strictly larger norm that is still less than one. -/
theorem exists_norm_between_of_isPerfectoidTateRing {p : ℕ} (hp : 2 ≤ p)
    (h : IsPerfectoidTateRing K p) {x : K} (hx : ‖x‖ < 1) : ∃ y : K, ‖x‖ < ‖y‖ ∧ ‖y‖ < 1 := by
  have hp0 : p ≠ 0 := by omega
  obtain ⟨ϖ, h0, h1, -, hroot⟩ := (isPerfectoidTateRing_iff_of_normedField hp0).1 h
  have hϖ : 0 < ‖ϖ‖ := norm_pos_iff.2 h0
  have key : ∀ n : ℕ, ∃ y : K, ‖y‖ < 1 ∧ ‖y‖ ^ p ^ n = ‖ϖ‖ := by
    intro n
    induction n with
    | zero => exact ⟨ϖ, h1, by rw [pow_zero, pow_one]⟩
    | succ n ih =>
      obtain ⟨y, hy1, hy⟩ := ih
      have hy0 : 0 < ‖y‖ := by
        by_contra h
        have h' : ‖y‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
        rw [h', zero_pow (pow_ne_zero n hp0)] at hy
        exact hϖ.ne hy
      have hlt : ‖ϖ‖ ^ p < ‖y‖ := by
        calc ‖ϖ‖ ^ p < ‖ϖ‖ := pow_lt_self_of_lt_one₀ hϖ h1 (by omega)
          _ = ‖y‖ ^ p ^ n := hy.symm
          _ ≤ ‖y‖ := pow_le_of_le_one hy0.le hy1.le (pow_ne_zero n hp0)
      obtain ⟨z, hz⟩ := hroot y hy1.le
      have hzy : ‖z ^ p‖ = ‖y‖ := by
        have h2 : z ^ p = y + -(y - z ^ p) := by ring
        rw [h2]
        exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [norm_neg]; exact (hz.trans_lt hlt).ne') |>.trans
          (max_eq_left (by rw [norm_neg]; exact (hz.trans_lt hlt).le))
      rw [norm_pow] at hzy
      refine ⟨z, ?_, ?_⟩
      · by_contra h
        exact (one_le_pow₀ (not_lt.1 h)).not_gt (hzy ▸ hy1)
      · rw [pow_succ', pow_mul, hzy, hy]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hϖ hx
  obtain ⟨y, hy1, hy⟩ := key n
  refine ⟨y, ?_, hy1⟩
  have hle : ‖x‖ ^ p ^ n ≤ ‖x‖ ^ n :=
    pow_le_pow_of_le_one (norm_nonneg _) hx.le (Nat.lt_pow_self (by omega)).le
  exact lt_of_pow_lt_pow_left₀ (p ^ n) (norm_nonneg _) (by rw [hy]; exact hle.trans_lt hn)

end Field

/-- The field `ℂ_p`, the completion of an algebraic closure of `ℚ_p`, is a perfectoid Tate ring:
a `p`-th root of `p` is a pseudo-uniformizer `ϖ` with `ϖ ^ p = p`, and every element is a `p`-th
power. -/
theorem isPerfectoidTateRing_padicComplex (p : ℕ) [hp : Fact p.Prime] :
    IsPerfectoidTateRing ℂ_[p] p := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  obtain ⟨ϖ, hϖ⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) hp.out.pos
  have hnp : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends,
      ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends, Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  refine (isPerfectoidTateRing_iff_of_normedField hp0).2 ⟨ϖ, ?_, ?_, ?_, fun x _ => ?_⟩
  · rintro rfl
    rw [zero_pow hp0] at hϖ
    exact (Nat.cast_ne_zero.2 hp0) hϖ.symm
  · by_contra h
    have : 1 ≤ ‖ϖ‖ ^ p := one_le_pow₀ (not_lt.1 h)
    rw [← norm_pow, hϖ] at this
    exact this.not_gt hnp
  · rw [← norm_pow, hϖ]
  · obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hp.out.pos
    exact ⟨y, by rw [hy, sub_self, norm_zero]; positivity⟩

/-- The field `ℂ_p` is not a perfectoid Tate ring for a prime `ℓ ≠ p`: the number `ℓ` is a unit of
norm one in `ℂ_p`, so no `ϖ ^ ℓ` with `ϖ` topologically nilpotent divides it in the unit ball. -/
theorem not_isPerfectoidTateRing_padicComplex_of_ne (p ℓ : ℕ) [hp : Fact p.Prime]
    [hℓ : Fact ℓ.Prime] (hne : p ≠ ℓ) : ¬ IsPerfectoidTateRing ℂ_[p] ℓ := by
  intro h
  obtain ⟨ϖ, -, h1, hℓϖ, -⟩ := (isPerfectoidTateRing_iff_of_normedField hℓ.out.ne_zero).1 h
  have hnℓ : ‖(ℓ : ℂ_[p])‖ = 1 := by
    rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends,
      ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends,
      Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes hp.out hℓ.out).2 hne
  rw [hnℓ] at hℓϖ
  exact hℓϖ.not_gt (pow_lt_one₀ (norm_nonneg _) h1 hℓ.out.ne_zero)

/-- The field `ℚ_p` is not a perfectoid Tate ring: a pseudo-uniformizer `ϖ` of `ℚ_p` has norm at
most `1 / p`, so `ϖ ^ p` does not divide `p` in `ℤ_p`. -/
theorem not_isPerfectoidTateRing_padic (p : ℕ) [hp : Fact p.Prime] :
    ¬ IsPerfectoidTateRing ℚ_[p] p := by
  intro h
  obtain ⟨ϖ, h0, h1, hpϖ, -⟩ := (isPerfectoidTateRing_iff_of_normedField hp.out.ne_zero).1 h
  have h1' : ‖ϖ‖ ≤ (p : ℝ)⁻¹ := by
    have := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one ϖ 0).1 (by simpa using h1)
    simpa using this
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hlt : ((p : ℝ)⁻¹) ^ p < (p : ℝ)⁻¹ :=
    pow_lt_self_of_lt_one₀ (inv_pos.2 (by positivity)) (inv_lt_one_of_one_lt₀ hp1) hp.out.one_lt
  have hle : ‖(p : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ p :=
    hpϖ.trans (pow_le_pow_left₀ (norm_nonneg _) h1' p)
  rw [Padic.norm_p] at hle
  exact hle.not_gt hlt

/-- The field `𝔽_p((X))` of Laurent series, a complete uniform Tate ring of characteristic `p`, is
not a perfectoid Tate ring: for a pseudo-uniformizer `ϖ`, the variable `X` is not a `p`-th power
modulo `ϖ ^ p`, so Frobenius is not onto. -/
theorem not_isPerfectoidTateRing_laurentSeries (p : ℕ) [hp : Fact p.Prime] :
    ¬ IsPerfectoidTateRing (LaurentSeries (ZMod p)) p := by
  rintro ⟨-, -, -, -, ϖ, hϖ, -, hs, -⟩
  have hϖ1 := LaurentSeriesField.valuation_le_of_lt_one
    (LaurentSeriesField.isPseudoUniformizer_iff.1 hϖ).2
  have hX : ((PowerSeries.X : PowerSeries (ZMod p)) : LaurentSeries (ZMod p)) ∈
      powerBounded (LaurentSeries (ZMod p)) := by
    rw [LaurentSeriesField.mem_powerBounded_iff, LaurentSeriesField.valuation_X,
      ← WithZero.exp_zero, WithZero.exp_le_exp]
    exact neg_one_lt_zero.le
  obtain ⟨y, -, c, hc, hxy⟩ := hs _ hX
  have h1 := LaurentSeriesField.le_valuation_X_sub_pow hp.out.two_le y
  rw [hxy, add_sub_cancel_left, map_mul, map_pow] at h1
  have h2 : Valued.v ϖ ^ p * Valued.v c ≤
      (WithZero.exp (-1 : ℤ) : WithZero (Multiplicative ℤ)) ^ p :=
    calc Valued.v ϖ ^ p * Valued.v c ≤ Valued.v ϖ ^ p * 1 :=
          mul_le_mul' le_rfl (LaurentSeriesField.mem_powerBounded_iff.1 hc)
      _ = Valued.v ϖ ^ p := mul_one _
      _ ≤ _ := pow_le_pow_left' hϖ1 p
  have h3 := h1.trans h2
  rw [← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul, mul_neg, mul_one,
    neg_le_neg_iff] at h3
  have : p ≤ 1 := by exact_mod_cast h3
  exact absurd hp.out.two_le (by omega)

/-- The integers with the indiscrete topology are not a perfectoid Tate ring for any `p`: they
are a uniform Tate ring in which every filter converges, and with `ϖ = 1` the clauses on `ϖ` hold,
but the topology is not Hausdorff. -/
theorem not_isPerfectoidTateRing_indiscreteIntegers (p : ℕ) :
    ¬ IsPerfectoidTateRing IndiscreteIntegers p :=
  fun h => IndiscreteIntegers.not_t2Space h.2.2.1

/-- The zero ring is a perfectoid Tate ring for every `p`: its element `0` is a unit and is
topologically nilpotent, and every clause on elements holds since all elements are equal. -/
theorem isPerfectoidTateRing_of_subsingleton (A : Type*) [CommRing A] [TopologicalSpace A]
    [Subsingleton A] (p : ℕ) : IsPerfectoidTateRing A p := by
  have hall : ∀ x : A, x ∈ powerBounded A := fun x U hU =>
    ⟨U, hU, fun v _ s _ => by rw [Subsingleton.elim (v * s) 0]; exact mem_of_mem_nhds hU⟩
  have hpu : IsPseudoUniformizer (0 : A) :=
    ⟨isUnit_of_subsingleton 0, by
      have hconst : (fun n : ℕ => (0 : A) ^ n) = fun _ => 0 :=
        funext fun n => Subsingleton.elim _ _
      show Tendsto (fun n : ℕ => (0 : A) ^ n) atTop (𝓝 0)
      rw [hconst]
      exact tendsto_const_nhds⟩
  have htop : IsTopologicalRing A :=
    { continuous_add := continuous_of_const fun _ _ => Subsingleton.elim _ _
      continuous_mul := continuous_of_const fun _ _ => Subsingleton.elim _ _
      continuous_neg := continuous_of_const fun _ _ => Subsingleton.elim _ _ }
  have hH : IsHuberRing A :=
    { exists_isRingOfDefinition := ⟨⊤, by rw [Subring.coe_top]; exact isOpen_univ, ⊥,
        Submodule.fg_bot, Subsingleton.elim _ _⟩ }
  refine ⟨{ exists_isPseudoUniformizer := ⟨0, hpu⟩ },
    { isBounded_powerBounded := fun U hU =>
        ⟨U, hU, fun v _ s _ => by rw [Subsingleton.elim (v * s) 0]; exact mem_of_mem_nhds hU⟩ },
    inferInstance, fun F hF _ => ⟨0, fun U hU => ?_⟩, 0, hpu, ⟨0, hall 0, Subsingleton.elim _ _⟩,
    fun x _ => ⟨0, hall 0, 0, hall 0, Subsingleton.elim _ _⟩,
    fun y _ _ => ⟨0, hall 0, Subsingleton.elim _ _⟩⟩
  have hUuniv : U = Set.univ :=
    Set.eq_univ_of_forall fun x => by rw [Subsingleton.elim x 0]; exact mem_of_mem_nhds hU
  rw [hUuniv]
  exact Filter.univ_mem

section General

variable {A : Type*} [CommRing A]

/-- The filter clause of the definition is completeness: a perfectoid Tate ring whose topology
comes from a uniform structure compatible with addition is a complete uniform space. -/
theorem completeSpace_of_isPerfectoidTateRing [UniformSpace A] [IsUniformAddGroup A] {p : ℕ}
    (h : IsPerfectoidTateRing A p) : CompleteSpace A := by
  refine ⟨fun {F} hF => h.2.2.2.1 F hF.1 fun V hV => ?_⟩
  have hU : {x : A × A | x.2 - x.1 ∈ V} ∈ uniformity A := by
    rw [uniformity_eq_comap_nhds_zero A]
    exact preimage_mem_comap hV
  obtain ⟨S, hS, hSU⟩ := (cauchy_iff.1 hF).2 _ hU
  exact ⟨S, hS, fun x hx y hy => hSU (Set.mk_mem_prod hy hx)⟩

variable [TopologicalSpace A]

/-- Perfectoid Tate rings are reduced: a nilpotent `x` times any power of `ϖ⁻¹` is power-bounded,
so `x` lies in `ϖ ^ n • A°` for all `n`, hence in every neighbourhood of `0` as `A°` is bounded;
the ring being Hausdorff, `x = 0`. -/
theorem isReduced_of_isPerfectoidTateRing {p : ℕ} (h : IsPerfectoidTateRing A p) :
    IsReduced A := by
  obtain ⟨hT, hU, hT2, -, ϖ, ⟨hu, hn⟩, -⟩ := h
  refine ⟨fun x ⟨k, hk⟩ => ?_⟩
  have hmem : ∀ U ∈ 𝓝 (0 : A), x ∈ U := fun U hU' => by
    obtain ⟨V, hV, hVU⟩ := hU.isBounded_powerBounded U hU'
    have hev : ∀ᶠ n in atTop, ϖ ^ n ∈ V := hn hV
    obtain ⟨N, hN⟩ := hev.exists
    obtain ⟨u, hu'⟩ := hu.pow N
    have hs : (↑u⁻¹ : A) * x ∈ powerBounded A := by
      intro W hW
      have hev : ∀ᶠ v in 𝓝 (0 : A), ∀ r : Fin k, v * ((↑u⁻¹ : A) * x) ^ (r : ℕ) ∈ W := by
        refine eventually_all.2 fun r => ?_
        have ht : Tendsto (fun v : A => v * ((↑u⁻¹ : A) * x) ^ (r : ℕ)) (𝓝 0)
            (𝓝 (0 * ((↑u⁻¹ : A) * x) ^ (r : ℕ))) :=
          (continuous_mul_const _).tendsto 0
        rw [zero_mul] at ht
        exact ht hW
      obtain ⟨V', hV', hVW⟩ := hev.exists_mem
      refine ⟨V', hV', fun v hv s hs => ?_⟩
      obtain ⟨m, rfl⟩ := hs
      by_cases hm : m < k
      · exact hVW v hv ⟨m, hm⟩
      · have h0 : ((↑u⁻¹ : A) * x) ^ m = 0 := by
          rw [mul_pow, ← Nat.sub_add_cancel (not_lt.1 hm), pow_add x, hk, mul_zero, mul_zero]
        show v * ((↑u⁻¹ : A) * x) ^ m ∈ W
        rw [h0, mul_zero]
        exact mem_of_mem_nhds hW
    have := hVU _ hN _ hs
    rwa [← hu', ← mul_assoc, Units.mul_inv, one_mul] at this
  by_contra hne
  obtain ⟨u', v, -, hv, hu1, hv0, huv⟩ := t2_separation hne
  exact Set.disjoint_left.1 huv hu1 (hmem v (hv.mem_nhds hv0))

/-- Outside the source's range of `p`: a perfectoid Tate ring for `p = 0` or `p = 1` is the zero
ring. In both cases some power-bounded `c` has `ϖ * c = 1`, which puts `1` in every neighbourhood
of `0`. -/
theorem subsingleton_of_isPerfectoidTateRing_of_le_one {p : ℕ} (hp : p ≤ 1)
    (h : IsPerfectoidTateRing A p) : Subsingleton A := by
  obtain ⟨-, -, hT2, -, ϖ, ⟨-, hϖ⟩, ⟨c, hc, hpc⟩, -, hinj⟩ := h
  have h1 : ∃ c ∈ powerBounded A, ϖ * c = 1 := by
    interval_cases p
    · have hone : (1 : A) ∈ powerBounded A := by
        intro U hU
        refine ⟨U, hU, fun v hv s hs => ?_⟩
        obtain ⟨n, rfl⟩ := hs
        show v * 1 ^ n ∈ U
        rwa [one_pow, mul_one]
      obtain ⟨d, hd, h⟩ := hinj 1 hone ⟨1, hone, by rw [pow_zero, pow_zero, mul_one]⟩
      exact ⟨d, hd, h.symm⟩
    · exact ⟨c, hc, by rw [Nat.cast_one, pow_one] at hpc; exact hpc.symm⟩
  obtain ⟨c, hc, h1⟩ := h1
  have hmem : ∀ U ∈ 𝓝 (0 : A), (1 : A) ∈ U := fun U hU => by
    obtain ⟨V, hV, hVU⟩ := hc U hU
    have hev : ∀ᶠ n in atTop, ϖ ^ n ∈ V := hϖ hV
    obtain ⟨N, hN⟩ := hev.exists
    have := hVU _ hN _ ⟨N, rfl⟩
    rwa [← mul_pow, h1, one_pow] at this
  have h10 : (1 : A) = 0 := by
    by_contra hne
    obtain ⟨u', v, -, hv, hu1, hv0, huv⟩ := t2_separation hne
    exact Set.disjoint_left.1 huv hu1 (hmem v (hv.mem_nhds hv0))
  exact subsingleton_of_zero_eq_one h10.symm

/-- Fontaine's form of the definition, as in Bhatt–Morrow–Scholze: for `p ≥ 1` the clause that
Frobenius is one-to-one may be left out, Frobenius onto `A°/ϖᵖ` being enough. -/
theorem isPerfectoidTateRing_iff_frobenius_surjective (p : ℕ) (hp : 1 ≤ p) :
    IsPerfectoidTateRing A p ↔
      IsTateRing A ∧ IsUniformHuberRing A ∧ T2Space A ∧
        (∀ F : Filter A, F.NeBot →
          (∀ V ∈ 𝓝 (0 : A), ∃ S ∈ F, ∀ x ∈ S, ∀ y ∈ S, x - y ∈ V) → ∃ a, F ≤ 𝓝 a) ∧
        ∃ ϖ : A, IsPseudoUniformizer ϖ ∧ (∃ c ∈ powerBounded A, (p : A) = ϖ ^ p * c) ∧
          (∀ x ∈ powerBounded A, ∃ y ∈ powerBounded A, ∃ c ∈ powerBounded A,
            x = y ^ p + ϖ ^ p * c) :=
  IsPerfectoidTateRing.iff_frobenius_surjective A p hp

end General

/-- The dual numbers `ℂ_p[ε]` are not a perfectoid Tate ring: they are a complete Tate ring in
which Frobenius is onto modulo `ϖ ^ p`, but they are not reduced, the nilpotent `ε` being
power-bounded with unbounded multiples, so they are not uniform. -/
theorem not_isPerfectoidTateRing_dualNumber_padicComplex (p : ℕ) [hp : Fact p.Prime] :
    ¬ IsPerfectoidTateRing (DualNumber ℂ_[p]) p :=
  fun h => DualNumberField.not_isReduced (isReduced_of_isPerfectoidTateRing h)

end PerfectoidSpaceSanity
