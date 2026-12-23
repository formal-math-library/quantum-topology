import Canon.GPPV.QFunction
import Canon.GukovManolescu.QSeries
import Canon.Lemmas.GukovManolescu.SeriesValue
import Canon.Lemmas.GukovManolescu.TwoPowerIntegral
import Canon.Lemmas.Plumbing.ZhatSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Topology.Algebra.Polynomial

/-!
# Tests of series in rational powers of `q`

Monomials, whose expansion is that of an exponential, the geometric series `1 + q + q² + ⋯`, a
series with coefficients `n!`, and the uniqueness of the asymptotic expansion.  Evaluation at
`q = e^h` is a ring homomorphism with holomorphic values, which determine the series.  The function
`Ẑ_a(τ)` of a plumbing is the value of its q-series at `h = 2πiτ`.
-/

namespace GukovManolescu.QSeriesTests

open Filter Asymptotics
open scoped Topology

/-- The series `∑_n a_n q^n`. -/
noncomputable def natSeries (a : ℕ → ℚ) : HahnSeries ℚ ℚ :=
  HahnSeries.embDomain
    (OrderEmbedding.ofStrictMono (fun n : ℕ => (n : ℚ)) Nat.strictMono_cast)
    { coeff := a, isPWO_support' := Set.IsPWO.of_linearOrder _ }

theorem coeff_natSeries (a : ℕ → ℚ) (n : ℕ) : (natSeries a).coeff (n : ℚ) = a n :=
  HahnSeries.embDomain_coeff
    (f := OrderEmbedding.ofStrictMono (fun n : ℕ => (n : ℚ)) Nat.strictMono_cast)

theorem coeff_natSeries_eq_zero (a : ℕ → ℚ) {e : ℚ} (he : ∀ n : ℕ, (n : ℚ) ≠ e) :
    (natSeries a).coeff e = 0 :=
  HahnSeries.embDomain_of_notMem_range fun ⟨n, hn⟩ => he n hn

/-- A monomial at `q = e^h`, `h` real: `a q^e` is `a e^{e h}`. -/
theorem evalExp_single (e a : ℚ) (h : ℝ) :
    evalExp (HahnSeries.single e a) h = (a : ℝ) * Real.exp ((e : ℝ) * h) := by
  classical
  rw [evalExp_eq_tsum_exp,
    tsum_eq_single e (fun e' he' => by simp [HahnSeries.coeff_single_of_ne he'])]
  simp

/-- A monomial at a complex `h`. -/
theorem evalExp_single_complex (e a : ℚ) (h : ℂ) :
    evalExp (HahnSeries.single e a) h = (a : ℂ) * Complex.exp ((e : ℂ) * h) := by
  classical
  rw [evalExp_eq_tsum_cexp,
    tsum_eq_single e (fun e' he' => by simp [HahnSeries.coeff_single_of_ne he'])]
  simp

theorem summable_single (e a : ℚ) (g : ℚ → ℝ) :
    Summable fun e' : ℚ => (((HahnSeries.single e a).coeff e' : ℚ) : ℝ) * g e' :=
  summable_of_ne_finset_zero (s := {e}) fun e' he' => by
    simp [HahnSeries.coeff_single_of_ne (by simpa using he')]

/-- The monomial `a q^e` has the expansion `∑ a e^k h^k / k!`. -/
theorem hasExpExpansion_single (e a : ℚ) :
    HasExpExpansion (HahnSeries.single e a)
      (fun k => ((a * e ^ k / (k.factorial : ℚ) : ℚ) : ℝ)) := by
  refine ⟨Eventually.of_forall fun h => summable_single e a _, fun N => ?_⟩
  have h1 := (Real.exp_sub_sum_range_isBigO_pow N).comp_tendsto
    (show Tendsto (fun h : ℝ => (e : ℝ) * h) (𝓝[<] 0) (𝓝 0) from
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_const_mul (e : ℝ)).tendsto 0))
  refine ((h1.const_mul_left (a : ℝ)).congr_left fun h => ?_).trans ?_
  · simp only [Function.comp_apply, evalExp_single, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  · simpa [Function.comp_def, mul_pow] using
      isBigO_const_mul_self ((e : ℝ) ^ N) (fun h : ℝ => h ^ N) (𝓝[<] 0)

/-- The power `q^Δ` is read as `e^{Δ h}`, here with `Δ = 1/2`: the expansion begins `1 + h/2`. -/
theorem hasExpExpansion_sqrt :
    ∃ a : ℕ → ℝ, HasExpExpansion (HahnSeries.single (1 / 2 : ℚ) 1) a ∧ a 0 = 1 ∧ a 1 = 1 / 2 :=
  ⟨_, hasExpExpansion_single _ _, by simp, by simp⟩

/-- An asymptotic expansion is unique. -/
theorem hasExpExpansion_unique {f : HahnSeries ℚ ℚ} {a a' : ℕ → ℝ} (h : HasExpExpansion f a)
    (h' : HasExpExpansion f a') : a = a' := by
  funext k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have h1 : (fun x : ℝ => (a k - a' k) * x ^ k) =O[𝓝[<] (0 : ℝ)] fun x => x ^ (k + 1) := by
      refine ((h'.2 (k + 1)).sub (h.2 (k + 1))).congr_left fun x => ?_
      have hs : ∑ j ∈ Finset.range k, a j * x ^ j = ∑ j ∈ Finset.range k, a' j * x ^ j :=
        Finset.sum_congr rfl fun j hj => by rw [ih j (Finset.mem_range.1 hj)]
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hs]
      ring
    obtain ⟨C, hC⟩ := h1.bound
    by_contra hne
    have hne' : 0 < |a k - a' k| := abs_pos.2 (sub_ne_zero.2 hne)
    have hlim : Tendsto (fun x : ℝ => C * |x|) (𝓝[<] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using ((continuous_abs.const_mul C).tendsto (0 : ℝ)))
    have hneg : ∀ᶠ x in 𝓝[<] (0 : ℝ), x < 0 := eventually_mem_nhdsWithin
    obtain ⟨x, hx, hb, hxC⟩ := (hneg.and (hC.and
      (hlim.eventually (gt_mem_nhds hne')))).exists
    have hxk : 0 < |x| ^ k := pow_pos (abs_pos.2 (ne_of_lt hx)) k
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, pow_succ] at hb
    nlinarith [mul_lt_mul_of_pos_right hxC hxk]

/-- A non-example: the constant series `1` does not have the expansion `0`. -/
theorem not_hasExpExpansion_one_zero :
    ¬ HasExpExpansion (HahnSeries.single (0 : ℚ) 1) (fun _ => 0) := fun h => by
  have := congrFun (hasExpExpansion_unique h (hasExpExpansion_single 0 1)) 0
  simp at this

theorem mul_rpow_natCast_eq (a : ℕ → ℚ) (r : ℝ) :
    ((fun e : ℚ => ((natSeries a).coeff e : ℝ) * r ^ (e : ℝ)) ∘ fun n : ℕ => (n : ℚ)) =
      fun n : ℕ => (a n : ℝ) * r ^ n := by
  funext n
  simp [coeff_natSeries]

/-- The geometric series converges in the disc. -/
theorem convergesInUnitDisc_geometric : ConvergesInUnitDisc (natSeries fun _ => 1) := by
  intro r hr
  refine (Function.Injective.summable_iff (Nat.cast_injective (R := ℚ)) fun e he => ?_).1 ?_
  · rw [coeff_natSeries_eq_zero _ fun n hn => he ⟨n, hn⟩]
    simp
  · simpa [mul_rpow_natCast_eq] using summable_geometric_of_lt_one hr.1.le hr.2

theorem coeff_natSeries_mul_cexp (a : ℕ → ℚ) (h : ℂ) :
    ((fun e : ℚ => ((natSeries a).coeff e : ℂ) * Complex.exp ((e : ℂ) * h)) ∘
        fun n : ℕ => (n : ℚ)) = fun n : ℕ => (a n : ℂ) * Complex.exp h ^ n := by
  funext n
  simp [coeff_natSeries, ← Complex.exp_nat_mul]

/-- The value of the geometric series at `q = e^h`, `Re h < 0`, is `1 / (1 - e^h)`. -/
theorem evalExp_geometric {h : ℂ} (hh : h.re < 0) :
    evalExp (natSeries fun _ => 1) h = (1 - Complex.exp h)⁻¹ := by
  rw [evalExp_eq_tsum_cexp, ← Function.Injective.tsum_eq (Nat.cast_injective (R := ℚ))
    (f := fun e : ℚ => ((natSeries fun _ => 1).coeff e : ℂ) * Complex.exp ((e : ℂ) * h))]
  · rw [← tsum_geometric_of_norm_lt_one (by rwa [Complex.norm_exp, Real.exp_lt_one_iff])]
    exact tsum_congr fun n => (congrFun (coeff_natSeries_mul_cexp _ h) n).trans (by simp)
  · intro e he
    by_contra hc
    exact he (by simp [coeff_natSeries_eq_zero _ fun n hn => hc ⟨n, hn⟩])

/-- A non-example: `∑ n! q^n` does not converge in the disc. -/
theorem not_convergesInUnitDisc_factorial :
    ¬ ConvergesInUnitDisc (natSeries fun n => n.factorial) := by
  intro h
  have h1 := (h (1 / 2) ⟨by norm_num, by norm_num⟩).comp_injective (Nat.cast_injective (R := ℚ))
  rw [mul_rpow_natCast_eq] at h1
  have h2 := h1.tendsto_atTop_zero
  have h3 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n / n.factorial) atTop (𝓝 0) :=
    Real.summable_pow_div_factorial 2 |>.tendsto_atTop_zero
  have h4 := h2.mul h3
  simp only [mul_zero] at h4
  refine absurd (tendsto_nhds_unique h4 ((tendsto_const_nhds (x := (1 : ℝ))).congr fun n => ?_))
    zero_ne_one
  have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_pos.ne'
  field_simp
  push_cast
  rw [mul_assoc, ← mul_pow]
  norm_num

/-- A non-example: `∑ 2^n q^n`, whose radius of convergence is `1/2`, does not converge in
the disc. -/
theorem not_convergesInUnitDisc_two_pow : ¬ ConvergesInUnitDisc (natSeries fun n => 2 ^ n) := by
  intro h
  have h1 := (h (1 / 2) ⟨by norm_num, by norm_num⟩).comp_injective (Nat.cast_injective (R := ℚ))
  rw [mul_rpow_natCast_eq] at h1
  have h2 := h1.tendsto_atTop_zero
  simp only [Rat.cast_pow, Rat.cast_ofNat, ← mul_pow] at h2
  norm_num at h2

/-- A non-example: `∑ n! q^n`, which converges at no `q ≠ 0`, has no asymptotic expansion. -/
theorem not_hasExpExpansion_factorial (a : ℕ → ℝ) :
    ¬ HasExpExpansion (natSeries fun n => n.factorial) a := by
  rintro ⟨hs, -⟩
  obtain ⟨h, hh⟩ := hs.exists
  have h1 := hh.comp_injective (Nat.cast_injective (R := ℚ))
  have h2 := h1.tendsto_atTop_zero
  have h3 : Tendsto (fun n : ℕ => Real.exp (-h) ^ n / n.factorial) atTop (𝓝 0) :=
    Real.summable_pow_div_factorial _ |>.tendsto_atTop_zero
  have h4 := h2.mul h3
  simp only [mul_zero] at h4
  refine absurd (tendsto_nhds_unique h4 ((tendsto_const_nhds (x := (1 : ℝ))).congr fun n => ?_))
    zero_ne_one
  have : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_pos.ne'
  simp only [Function.comp_apply, coeff_natSeries, Rat.cast_natCast, ← Real.exp_nat_mul]
  field_simp
  rw [← Real.exp_add]
  simp

/-- Membership: `(1/2) q^{1/2}` lies in `2^{-1} q^{1/2} ℤ((q))` and in `2^{-1} q^{-3/2} ℤ((q))`,
but neither in `q^{1/2} ℤ((q))` nor in `2^{-1} ℤ((q))`. -/
theorem isTwoPowerIntegral_half :
    IsTwoPowerIntegral 1 (1 / 2) (HahnSeries.single (1 / 2 : ℚ) (1 / 2)) ∧
      IsTwoPowerIntegral 1 (-3 / 2) (HahnSeries.single (1 / 2 : ℚ) (1 / 2)) ∧
      ¬ IsTwoPowerIntegral 0 (1 / 2) (HahnSeries.single (1 / 2 : ℚ) (1 / 2)) ∧
      ¬ IsTwoPowerIntegral 1 0 (HahnSeries.single (1 / 2 : ℚ) (1 / 2)) := by
  refine ⟨isTwoPowerIntegral_of_forall fun e he => ?_,
    isTwoPowerIntegral_of_forall fun e he => ?_, ?_, ?_⟩
  · obtain rfl : e = 1 / 2 := by_contra fun hne => he (HahnSeries.coeff_single_of_ne hne)
    exact ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
  · obtain rfl : e = 1 / 2 := by_contra fun hne => he (HahnSeries.coeff_single_of_ne hne)
    exact ⟨⟨2, by norm_num⟩, ⟨1, by simp⟩⟩
  · rintro ⟨g, hg, -⟩
    have hb := hg 0
    simp at hb
    have : ((2 * g.coeff 0 : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
    have := Int.cast_injective this
    omega
  · rintro ⟨g, -, hg⟩
    obtain ⟨a, ha⟩ := hg (1 / 2) (by simp)
    have : ((2 * a : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
    have := Int.cast_injective this
    omega

/-- Every exponent differs from `Δ` by an integer and every coefficient times `2 ^ c` is an
integer; these two conditions are also sufficient, as exponents of a Hahn series are well
ordered. -/
theorem isTwoPowerIntegral_iff (c : ℕ) (Δ : ℚ) (f : HahnSeries ℚ ℚ) :
    IsTwoPowerIntegral c Δ f ↔ ∀ e : ℚ, f.coeff e ≠ 0 →
      (∃ a : ℤ, e = Δ + a) ∧ ∃ b : ℤ, (2 : ℚ) ^ c * f.coeff e = b := by
  refine ⟨?_, isTwoPowerIntegral_of_forall⟩
  rintro ⟨g, hg, hz⟩ e he
  obtain ⟨a, rfl⟩ := hz e he
  exact ⟨⟨a, rfl⟩, g.coeff a, by rw [hg]; field_simp⟩

/-- There are finitely many negative powers: the exponents are bounded below in `Δ + ℤ`. -/
theorem exists_le_of_isTwoPowerIntegral {c : ℕ} {Δ : ℚ} {f : HahnSeries ℚ ℚ}
    (h : IsTwoPowerIntegral c Δ f) : ∃ N : ℤ, ∀ e : ℚ, f.coeff e ≠ 0 → Δ + N ≤ e := by
  obtain ⟨g, hg, hz⟩ := h
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ a : ℤ, g.coeff a ≠ 0 → N ≤ a :=
    ⟨g.order, fun a ha => HahnSeries.order_le_of_coeff_ne_zero ha⟩
  refine ⟨N, fun e he => ?_⟩
  obtain ⟨a, rfl⟩ := hz e he
  have hga : g.coeff a ≠ 0 := fun h0 => he (by rw [hg, h0, Int.cast_zero, zero_div])
  have : (N : ℚ) ≤ a := Int.cast_le.2 (hN a hga)
  linarith

/-- The source's coefficient `q⁻¹ + 3 + q` of the figure-eight knot lies in `q^0 ℤ((q))`: the
exponents may lie below `Δ`, so this is not `ℤ[[q]]`. -/
theorem isTwoPowerIntegral_figureEight :
    IsTwoPowerIntegral 0 0 (HahnSeries.single (-1 : ℚ) (1 : ℚ) + HahnSeries.single 0 3 +
      HahnSeries.single 1 1) := by
  refine isTwoPowerIntegral_of_forall fun e he => ?_
  rw [HahnSeries.coeff_add, HahnSeries.coeff_add] at he ⊢
  rcases eq_or_ne e (-1) with rfl | h1
  · exact ⟨⟨-1, by simp⟩, 1, by norm_num [HahnSeries.coeff_single_of_ne]⟩
  rcases eq_or_ne e 0 with rfl | h2
  · exact ⟨⟨0, by simp⟩, 3, by norm_num [HahnSeries.coeff_single_of_ne]⟩
  rcases eq_or_ne e 1 with rfl | h3
  · exact ⟨⟨1, by simp⟩, 1, by norm_num [HahnSeries.coeff_single_of_ne]⟩
  · exact absurd (by simp [HahnSeries.coeff_single_of_ne, h1, h2, h3]) he

/-- As `q` is invertible in `ℤ((q))`, only the class of `Δ` modulo `ℤ` matters. -/
theorem isTwoPowerIntegral_add_intCast_iff (c : ℕ) (Δ : ℚ) (n : ℤ) (f : HahnSeries ℚ ℚ) :
    IsTwoPowerIntegral c (Δ + n) f ↔ IsTwoPowerIntegral c Δ f := by
  rw [isTwoPowerIntegral_iff, isTwoPowerIntegral_iff]
  refine forall₂_congr fun e _ => and_congr_left' ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    exact ⟨n + a, by push_cast; ring⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a - n, by push_cast; ring⟩

/-- The source's setting: if `F` lies in `ℤ[x^{1/2}, x^{-1/2}]((q))`, the series at each power
`x^{k/2}` of `2^{-c} q^Δ F` lies in `2^{-c} q^Δ ℤ((q))`, with the same `c` and `Δ` for all `k`. -/
theorem isTwoPowerIntegral_of_twoVariable (c : ℕ) (Δ : ℚ)
    (F : LaurentSeries (LaurentPolynomial ℤ)) (k : ℤ) (f : HahnSeries ℚ ℚ)
    (h : ∀ a : ℤ, f.coeff (Δ + a) = ((F.coeff a).coeff k : ℚ) / 2 ^ c)
    (h' : ∀ e : ℚ, f.coeff e ≠ 0 → ∃ a : ℤ, e = Δ + a) : IsTwoPowerIntegral c Δ f :=
  ⟨{ coeff := fun a => (F.coeff a).coeff k
     isPWO_support' := F.isPWO_support.mono fun a ha h0 => ha (by simp [h0]) }, h, h'⟩

/-- The ring structure: sums stay in `2^{-c} q^Δ ℤ((q))` and products add `c` and `Δ`. -/
theorem isTwoPowerIntegral_add_mul {c c' : ℕ} {Δ Δ' : ℚ} {f g f' : HahnSeries ℚ ℚ}
    (hf : IsTwoPowerIntegral c Δ f) (hg : IsTwoPowerIntegral c Δ g)
    (hf' : IsTwoPowerIntegral c' Δ' f') :
    IsTwoPowerIntegral c Δ (f + g) ∧ IsTwoPowerIntegral (c + c') (Δ + Δ') (f * f') := by
  rw [isTwoPowerIntegral_iff] at hf hg hf'
  refine ⟨isTwoPowerIntegral_of_forall fun e he => ?_,
    isTwoPowerIntegral_of_forall fun e he => ?_⟩
  · rw [HahnSeries.coeff_add] at he ⊢
    have hint : ∀ {φ : HahnSeries ℚ ℚ}, (∀ e : ℚ, φ.coeff e ≠ 0 →
        (∃ a : ℤ, e = Δ + a) ∧ ∃ b : ℤ, (2 : ℚ) ^ c * φ.coeff e = b) →
        ∃ b : ℤ, (2 : ℚ) ^ c * φ.coeff e = b := fun {φ} hφ => by
      by_cases h0 : φ.coeff e = 0
      · exact ⟨0, by simp [h0]⟩
      · exact (hφ e h0).2
    obtain ⟨b, hb⟩ := hint hf
    obtain ⟨b', hb'⟩ := hint hg
    refine ⟨?_, b + b', by rw [mul_add, hb, hb', Int.cast_add]⟩
    by_cases h0 : f.coeff e = 0
    · exact (hg e (by simpa [h0] using he)).1
    · exact (hf e h0).1
  · rw [HahnSeries.coeff_mul] at he ⊢
    obtain ⟨ij, hij, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    simp only [Finset.mem_antidiagonal] at hij
    refine ⟨?_, ?_⟩
    · obtain ⟨⟨a, ha⟩, -⟩ := hf _ hij.1
      obtain ⟨⟨a', ha'⟩, -⟩ := hf' _ hij.2.1
      exact ⟨a + a', by rw [← hij.2.2, ha, ha']; push_cast; ring⟩
    · rw [Finset.mul_sum]
      refine Finset.sum_induction _ (fun x : ℚ => ∃ b : ℤ, x = b)
        (fun x y ⟨b, hb⟩ ⟨b', hb'⟩ => ⟨b + b', by rw [hb, hb', Int.cast_add]⟩) ⟨0, by simp⟩
        fun kl hkl => ?_
      simp only [Finset.mem_antidiagonal, HahnSeries.mem_support] at hkl
      obtain ⟨-, b, hb⟩ := hf _ hkl.1
      obtain ⟨-, b', hb'⟩ := hf' _ hkl.2.1
      exact ⟨b * b', by rw [Int.cast_mul, ← hb, ← hb', pow_add]; ring⟩

/-- A series with a coefficient `1/3` lies in no `2^{-c} q^Δ ℤ((q))`. -/
theorem not_isTwoPowerIntegral_third (c : ℕ) (Δ : ℚ) :
    ¬ IsTwoPowerIntegral c Δ (HahnSeries.single (0 : ℚ) (1 / 3 : ℚ)) := by
  rw [isTwoPowerIntegral_iff]
  intro h
  obtain ⟨-, b, hb⟩ := h 0 (by simp)
  have h3 : ((3 * b : ℤ) : ℚ) = ((2 ^ c : ℤ) : ℚ) := by
    push_cast
    rw [← hb]
    simp
    ring
  have h4 : (3 : ℤ) ∣ 2 ^ c := ⟨b, (Int.cast_injective h3).symm⟩
  have h5 : (3 : ℕ) ∣ 2 := Nat.prime_three.dvd_of_dvd_pow (n := c) (by exact_mod_cast h4)
  norm_num at h5

/-- A non-example: `∑ (5/4)^n q^n`, whose radius of convergence is `4/5`, does not converge in
the disc. -/
theorem not_convergesInUnitDisc_five_quarters :
    ¬ ConvergesInUnitDisc (natSeries fun n => (5 / 4) ^ n) := by
  intro h
  have h1 := (h (4 / 5) ⟨by norm_num, by norm_num⟩).comp_injective (Nat.cast_injective (R := ℚ))
  rw [mul_rpow_natCast_eq] at h1
  have h2 := h1.tendsto_atTop_zero
  simp only [Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, ← mul_pow] at h2
  norm_num at h2

/-- The alternating series `∑ (-1)^n q^n`, summable at `q = e^h` for `h < 0` only, has the
expansion of `1 / (1 + e^h)`. -/
theorem exists_hasExpExpansion_alternating :
    ∃ a : ℕ → ℝ, HasExpExpansion (natSeries fun n => (-1) ^ n) a := by
  let P : PowerSeries ℚ := 1 + PowerSeries.mk fun k => 1 / (k.factorial : ℚ)
  have hP : PowerSeries.constantCoeff P ≠ 0 := by simp [P]
  have hterm : ∀ h : ℝ, ((fun e : ℚ => ((natSeries fun n => (-1) ^ n).coeff e : ℝ) *
      Real.exp ((e : ℝ) * h)) ∘ fun n : ℕ => (n : ℚ)) = fun n => (-Real.exp h) ^ n := fun h => by
    funext n
    simp [coeff_natSeries, ← Real.exp_nat_mul, neg_pow (Real.exp h)]
  have hzero : ∀ (h : ℝ) (e : ℚ), e ∉ Set.range (Nat.cast : ℕ → ℚ) →
      ((natSeries fun n => (-1) ^ n).coeff e : ℝ) * Real.exp ((e : ℝ) * h) = 0 := fun h e he => by
    simp [coeff_natSeries_eq_zero _ fun n hn => he ⟨n, hn⟩]
  have hlt : ∀ h : ℝ, h < 0 → |-Real.exp h| < 1 := fun h hh => by
    rw [abs_neg, abs_of_pos (Real.exp_pos h)]; exact Real.exp_lt_one_iff.2 hh
  refine ⟨fun k => ((PowerSeries.coeff k P⁻¹ : ℚ) : ℝ),
    eventually_nhdsWithin_of_forall fun h hh => ?_, fun N => ?_⟩
  · refine (Function.Injective.summable_iff (Nat.cast_injective (R := ℚ)) (hzero h)).1 ?_
    rw [hterm]
    exact summable_geometric_of_abs_lt_one (hlt h hh)
  · let R : Polynomial ℚ := PowerSeries.trunc N P * PowerSeries.trunc N P⁻¹ - 1
    have hR : Polynomial.X ^ N ∣ R := by
      rw [Polynomial.X_pow_dvd_iff]
      intro k hk
      rw [← Polynomial.coeff_coe, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one,
        map_sub, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ hk |>.symm,
        PowerSeries.mul_inv_cancel _ hP, sub_self]
    obtain ⟨Q, hQ⟩ := hR
    let A : ℝ → ℝ := fun h => Polynomial.aeval h (PowerSeries.trunc N P)
    let S : ℝ → ℝ := fun h => ∑ k ∈ Finset.range N, ((PowerSeries.coeff k P⁻¹ : ℚ) : ℝ) * h ^ k
    have hS : ∀ h : ℝ, Polynomial.aeval h (PowerSeries.trunc N P⁻¹) = S h := fun h => by
      simp [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range, S]
    have h1 : (fun h : ℝ => A h * S h - 1) =O[𝓝[<] (0 : ℝ)] fun h => h ^ N := by
      have hq : (fun h : ℝ => Polynomial.aeval h Q) =O[𝓝[<] (0 : ℝ)] fun _ => (1 : ℝ) :=
        (tendsto_nhdsWithin_of_tendsto_nhds
          (Polynomial.continuous_aeval Q).continuousAt).isBigO_one ℝ
      refine ((Asymptotics.isBigO_refl (fun h : ℝ => h ^ N) (𝓝[<] (0 : ℝ))).mul hq).congr'
        (Eventually.of_forall fun h => ?_) (Eventually.of_forall fun h => by simp)
      have := congrArg (fun p => Polynomial.aeval h p) hQ
      simpa [R, A, hS] using this.symm
    have h2 : (fun h : ℝ => (1 + Real.exp h) - A h) =O[𝓝[<] (0 : ℝ)] fun h => h ^ N := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp only [pow_zero]
        exact (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)).isBigO_one ℝ
      refine ((Real.exp_sub_sum_range_isBigO_pow N).mono nhdsWithin_le_nhds).congr_left fun h => ?_
      have : A h = 1 + ∑ k ∈ Finset.range N, h ^ k / (k.factorial : ℝ) := by
        simp [A, P, Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range,
          hN, div_eq_inv_mul,
          PowerSeries.coeff_one, ite_mul]
      rw [this]; ring
    have hSb : S =O[𝓝[<] (0 : ℝ)] fun _ => (1 : ℝ) :=
      (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)).isBigO_one ℝ
    have h3 : (fun h : ℝ => 1 - (1 + Real.exp h) * S h) =O[𝓝[<] (0 : ℝ)] fun h => h ^ N :=
      ((h2.mul hSb).congr' (Eventually.of_forall fun h => rfl)
        (Eventually.of_forall fun h => by simp) |>.add h1).neg_left.congr_left fun h => by ring
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) h3
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hv : evalExp (natSeries fun n => (-1) ^ n) h = (1 + Real.exp h)⁻¹ := by
      rw [evalExp_eq_tsum_exp, ← Function.Injective.tsum_eq (Nat.cast_injective (R := ℚ))
        (f := fun e : ℚ => ((natSeries fun n => (-1) ^ n).coeff e : ℝ) *
          Real.exp ((e : ℝ) * h)) fun e he => by_contra fun hc => he (hzero h e hc)]
      exact ((congrArg tsum (hterm h)).trans (tsum_geometric_of_abs_lt_one (hlt h hh))).trans
        (by rw [sub_neg_eq_add])
    rw [hv, one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hp : (0 : ℝ) < 1 + Real.exp h := by positivity
    rw [show (1 + Real.exp h)⁻¹ - S h = (1 - (1 + Real.exp h) * S h) / (1 + Real.exp h) by
      field_simp, abs_div, abs_of_pos hp]
    exact div_le_self (abs_nonneg _) (by linarith [Real.exp_pos h])

theorem coeff_single_mul_apply (Δ a : ℚ) (f : HahnSeries ℚ ℚ) (e : ℚ) :
    (HahnSeries.single Δ a * f).coeff e = a * f.coeff (e - Δ) := by
  simpa using HahnSeries.coeff_single_mul_add (r := a) (x := f) (a := e - Δ) (b := Δ)

/-- Multiplying by a power `q^Δ`, negative or fractional, does not change convergence. -/
theorem convergesInUnitDisc_single_mul_iff (Δ : ℚ) {a : ℚ} (ha : a ≠ 0) (f : HahnSeries ℚ ℚ) :
    ConvergesInUnitDisc (HahnSeries.single Δ a * f) ↔ ConvergesInUnitDisc f := by
  refine forall₂_congr fun r hr => ?_
  have hfun : (fun e : ℚ => ((HahnSeries.single Δ a * f).coeff e : ℝ) * r ^ (e : ℝ)) =
      (fun e : ℚ => ((a : ℝ) * r ^ (Δ : ℝ)) * ((f.coeff e : ℝ) * r ^ (e : ℝ))) ∘
        (Equiv.subRight Δ) := by
    funext e
    simp only [coeff_single_mul_apply, Function.comp_apply, Equiv.subRight_apply]
    rw [show ((e : ℚ) : ℝ) = (Δ : ℝ) + ((e - Δ : ℚ) : ℝ) by push_cast; ring,
      Real.rpow_add hr.1]
    push_cast
    ring
  rw [hfun, Equiv.summable_iff]
  exact summable_mul_left_iff
    (mul_ne_zero (Rat.cast_ne_zero.2 ha) (Real.rpow_pos_of_pos hr.1 _).ne')

/-- A series `∑ a_n q^n` with bounded coefficients converges in the disc, and so does any shift
`q^Δ ∑ a_n q^n`. -/
theorem convergesInUnitDisc_of_abs_le (Δ : ℚ) (a : ℕ → ℚ) {C : ℚ} (ha : ∀ n, |a n| ≤ C) :
    ConvergesInUnitDisc (HahnSeries.single Δ 1 * natSeries a) := by
  rw [convergesInUnitDisc_single_mul_iff Δ one_ne_zero]
  intro r hr
  refine (Function.Injective.summable_iff (Nat.cast_injective (R := ℚ)) fun e he => ?_).1 ?_
  · rw [coeff_natSeries_eq_zero _ fun n hn => he ⟨n, hn⟩]
    simp
  · rw [mul_rpow_natCast_eq]
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hr.1.le hr.2).mul_left (C : ℝ)) fun n => ?_
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg hr.1.le]
    have := ha n
    have h' : |((a n : ℚ) : ℝ)| ≤ (C : ℝ) := by exact_mod_cast this
    exact mul_le_mul_of_nonneg_right h' (pow_nonneg hr.1.le n)

/-- The signs `χ₊` of the Poincaré sphere, of period `60`. -/
def poincareSign (n : ℕ) : ℚ :=
  if n % 60 ∈ [1, 11, 19, 29] then 1 else if n % 60 ∈ [31, 41, 49, 59] then -1 else 0

/-- The false theta series `q^{-1/120} ∑_n χ₊(n) q^{n²/120}` in powers of `q^{1/120}`, whose
exponents are fractional and begin below `0` after the shift of `Ẑ`, converges in the disc. -/
theorem convergesInUnitDisc_falseTheta :
    ConvergesInUnitDisc (HahnSeries.single (-3 / 2 - 1 / 120 : ℚ) 1 *
      natSeries fun n => if Nat.sqrt n ^ 2 = n then poincareSign (Nat.sqrt n) else 0) :=
  convergesInUnitDisc_of_abs_le _ _ (C := 1) fun n => by
    unfold poincareSign
    split_ifs <;> norm_num

/-- The sum of two convergent series converges. -/
theorem convergesInUnitDisc_add {f g : HahnSeries ℚ ℚ} (hf : ConvergesInUnitDisc f)
    (hg : ConvergesInUnitDisc g) : ConvergesInUnitDisc (f + g) := fun r hr => by
  simpa [add_mul] using (hf r hr).add (hg r hr)

/-- The product of two convergent series converges. -/
theorem convergesInUnitDisc_mul {f g : HahnSeries ℚ ℚ} (hf : ConvergesInUnitDisc f)
    (hg : ConvergesInUnitDisc g) : ConvergesInUnitDisc (f * g) := fun r hr => by
  classical
  let u : ℚ × ℚ → ℝ := fun p =>
    |(f.coeff p.1 : ℝ) * r ^ (p.1 : ℝ)| * |(g.coeff p.2 : ℝ) * r ^ (p.2 : ℝ)|
  have hu : Summable u := (hf r hr).abs.mul_of_nonneg (hg r hr).abs (fun _ => abs_nonneg _)
    fun _ => abs_nonneg _
  have hσ := (Equiv.sigmaFiberEquiv fun p : ℚ × ℚ => p.1 + p.2).summable_iff.2 hu
  refine Summable.of_norm_bounded hσ.sigma fun e => ?_
  rw [HahnSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ p ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support e, p.1 + p.2 = e :=
    fun p hp => (Finset.mem_antidiagonal.1 hp).2.2
  calc ∑ p ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support e,
        |((f.coeff p.1 * g.coeff p.2 : ℚ) : ℝ) * r ^ (e : ℝ)|
      = ∑ p ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support e, u p :=
        Finset.sum_congr rfl fun p hp => by
          rw [← h1 p hp, Rat.cast_mul, Rat.cast_add, Real.rpow_add hr.1]
          simp only [u, ← abs_mul]
          congr 1
          ring
    _ = ∑ p ∈ (Finset.antidiagonal f.isPWO_support g.isPWO_support e).subtype
          (fun p => p.1 + p.2 = e), u p := (Finset.sum_subtype_of_mem u h1).symm
    _ ≤ _ := (hσ.sigma_factor e).sum_le_tsum _ fun p _ =>
          mul_nonneg (abs_nonneg _) (abs_nonneg _)

open Polynomial in
/-- The coefficient of `q^n` in Euler's product `∏_{k ≥ 1} (1 - q^k)`, read in a finite part of
it, which is long enough. -/
noncomputable def eulerCoeff (n : ℕ) : ℚ :=
  (∏ k ∈ Finset.Icc 1 n, (1 - X ^ k : ℚ[X])).coeff n

open Polynomial in
theorem eulerCoeff_eq {n N : ℕ} (h : n ≤ N) :
    (∏ k ∈ Finset.Icc 1 N, (1 - X ^ k : ℚ[X])).coeff n = eulerCoeff n := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [Finset.prod_Icc_succ_top (by omega), mul_sub, mul_one, coeff_sub, coeff_mul_X_pow',
      if_neg (by omega), sub_zero, ih]

open Polynomial in
theorem abs_coeff_prod_le (N n : ℕ) :
    |(∏ k ∈ Finset.Icc 1 N, (1 - X ^ k : ℚ[X])).coeff n| ≤
      (∏ k ∈ Finset.Icc 1 N, (1 + X ^ k : ℚ[X])).coeff n := by
  induction N generalizing n with
  | zero => simp [coeff_one]; split_ifs <;> simp
  | succ N ih =>
    rw [Finset.prod_Icc_succ_top (by omega), Finset.prod_Icc_succ_top (by omega), mul_sub,
      mul_add, mul_one, mul_one, coeff_sub, coeff_add, coeff_mul_X_pow', coeff_mul_X_pow']
    split_ifs with h
    · exact (abs_sub _ _).trans (add_le_add (ih n) (ih _))
    · simpa using ih n

open Polynomial in
/-- Euler's product `∏_{k ≥ 1} (1 - q^k)`, expanded in powers of `q`, converges in the disc. -/
theorem convergesInUnitDisc_euler :
    ConvergesInUnitDisc (natSeries eulerCoeff) ∧
      eulerCoeff 1 = -1 ∧ eulerCoeff 2 = -1 ∧ eulerCoeff 3 = 0 := by
  refine ⟨fun r hr => ?_, ?_, ?_, ?_⟩
  · refine (Function.Injective.summable_iff (Nat.cast_injective (R := ℚ)) fun e he => ?_).1 ?_
    · rw [coeff_natSeries_eq_zero _ fun n hn => he ⟨n, hn⟩]
      simp
    rw [mul_rpow_natCast_eq]
    refine Summable.of_norm <| summable_of_sum_range_le (c := Real.exp (1 / (1 - r)))
      (fun n => norm_nonneg _) fun N => ?_
    set Q : ℚ[X] := ∏ k ∈ Finset.Icc 1 N, (1 + X ^ k) with hQ
    have hQ0 : ∀ n, 0 ≤ Q.coeff n := fun n => (abs_nonneg _).trans (abs_coeff_prod_le N n)
    have h1 : ∑ n ∈ Finset.range N, ‖(eulerCoeff n : ℝ) * r ^ n‖ ≤
        ∑ n ∈ Finset.range N, (Q.coeff n : ℝ) * r ^ n := Finset.sum_le_sum fun n hn => by
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg hr.1.le,
        ← eulerCoeff_eq (Finset.mem_range.1 hn).le]
      have := abs_coeff_prod_le N n
      have h' : |(((∏ k ∈ Finset.Icc 1 N, (1 - X ^ k : ℚ[X])).coeff n : ℚ) : ℝ)| ≤
          ((Q.coeff n : ℚ) : ℝ) := by exact_mod_cast this
      exact mul_le_mul_of_nonneg_right h' (pow_nonneg hr.1.le _)
    have h2 : ∑ n ∈ Finset.range N, (Q.coeff n : ℝ) * r ^ n ≤
        ∏ k ∈ Finset.Icc 1 N, (1 + r ^ k) := by
      have hev : (Q.map (Rat.castHom ℝ)).eval r = ∏ k ∈ Finset.Icc 1 N, (1 + r ^ k) := by
        simp [hQ, Polynomial.map_prod, eval_prod]
      rw [← hev, eval_eq_sum_range'
        (n := max N ((Q.map (Rat.castHom ℝ)).natDegree + 1)) (by omega)]
      refine (le_of_eq (Finset.sum_congr rfl fun n _ => by simp)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
          fun n _ _ => ?_)
      simpa using mul_nonneg (Rat.cast_nonneg.2 (hQ0 n)) (pow_nonneg hr.1.le n)
    refine h1.trans (h2.trans ((Real.prod_one_add_le_exp_sum _ fun k => pow_nonneg hr.1.le k).trans
      (Real.exp_le_exp.2 ?_)))
    rw [one_div, ← tsum_geometric_of_lt_one hr.1.le hr.2]
    exact (summable_geometric_of_lt_one hr.1.le hr.2).sum_le_tsum _
      fun k _ => pow_nonneg hr.1.le k
  all_goals norm_num [eulerCoeff, Finset.prod_Icc_succ_top, coeff_one, coeff_X, mul_sub, sub_mul,
    coeff_X_pow, ← pow_add, ← pow_succ']

theorem coeff_natSeries_mul_exp (a : ℕ → ℚ) (h : ℝ) :
    ((fun e : ℚ => ((natSeries a).coeff e : ℝ) * Real.exp ((e : ℝ) * h)) ∘
        fun n : ℕ => (n : ℚ)) = fun n : ℕ => (a n : ℝ) * Real.exp h ^ n := by
  funext n
  simp [coeff_natSeries, ← Real.exp_nat_mul]

/-- A rational series can have an irrational expansion: `∑ q^n / n!` is `exp q`, and at `q = e^h`
its expansion begins with the number `e`. -/
theorem exists_hasExpExpansion_exp :
    ∃ a : ℕ → ℝ, HasExpExpansion (natSeries fun n => 1 / (n.factorial : ℚ)) a ∧
      a 0 = Real.exp 1 := by
  have han : AnalyticAt ℝ (fun h : ℝ => Real.exp (Real.exp h)) 0 :=
    (analyticAt_rexp (x := Real.exp 0)).fun_comp (g := Real.exp) (f := Real.exp) analyticAt_rexp
  obtain ⟨p, hp⟩ := han
  have hzero : ∀ h : ℝ, ∀ e ∉ Set.range (Nat.cast : ℕ → ℚ),
      ((natSeries fun n => 1 / (n.factorial : ℚ)).coeff e : ℝ) * Real.exp ((e : ℝ) * h) = 0 :=
    fun h e he => by simp [coeff_natSeries_eq_zero _ fun n hn => he ⟨n, hn⟩]
  have hsum : ∀ h : ℝ, HasSum (fun e : ℚ => ((natSeries fun n => 1 / (n.factorial : ℚ)).coeff e : ℝ)
      * Real.exp ((e : ℝ) * h)) (Real.exp (Real.exp h)) := fun h => by
    refine ((Nat.cast_injective (R := ℚ)).hasSum_iff (hzero h)).1 ?_
    rw [coeff_natSeries_mul_exp]
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (Real.exp h)
    rw [← congrFun Real.exp_eq_exp_ℝ] at this
    simpa [div_eq_inv_mul] using this
  refine ⟨p.coeff, ⟨Eventually.of_forall fun h => (hsum h).summable, fun N => ?_⟩, ?_⟩
  · refine IsBigO.congr' ((hp.isBigO_sub_partialSum_pow N).mono nhdsWithin_le_nhds)
      (Eventually.of_forall fun h => ?_) EventuallyEq.rfl |>.trans
        (IsBigO.of_bound 1 (Eventually.of_forall fun h => by simp))
    rw [evalExp_eq_tsum_exp, (hsum h).tsum_eq]
    simp [FormalMultilinearSeries.partialSum, mul_comm]
  · have := hp.coeff_zero fun _ => (0 : ℝ)
    simp only [FormalMultilinearSeries.coeff]
    rw [← Real.exp_zero]
    exact (hp.coeff_zero _).trans (by simp)

/-- **In terms of power series**: membership says that `f` is `2^{-c} q^{Δ'} g` for a power
series `g` with integer coefficients and some `Δ'` in `Δ + ℤ`.  So with the exponent left free, as
it is for the q-series of closed manifolds, this is the condition `f ∈ 2^{-c} q^{Δ'} ℤ[[q]]`. -/
theorem isTwoPowerIntegral_iff_exists_powerSeries (c : ℕ) (Δ : ℚ) (f : HahnSeries ℚ ℚ) :
    IsTwoPowerIntegral c Δ f ↔ ∃ (n : ℤ) (g : PowerSeries ℤ),
      f = HahnSeries.single (Δ + n) ((2 : ℚ) ^ c)⁻¹ *
        natSeries fun k => ((PowerSeries.coeff k g : ℤ) : ℚ) := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := exists_le_of_isTwoPowerIntegral h
    obtain ⟨g, hg, hz⟩ := h
    refine ⟨N, PowerSeries.mk fun k => g.coeff (N + k), ?_⟩
    refine HahnSeries.ext (funext fun e => ?_)
    rw [coeff_single_mul_apply]
    by_cases he : ∃ k : ℕ, (k : ℚ) = e - (Δ + N)
    · obtain ⟨k, hk⟩ := he
      rw [← hk, coeff_natSeries, show e = Δ + ((N + k : ℤ) : ℚ) by push_cast; linarith, hg,
        PowerSeries.coeff_mk, div_eq_inv_mul]
    · push Not at he
      rw [coeff_natSeries_eq_zero _ he, mul_zero]
      by_contra hne
      obtain ⟨a, rfl⟩ := hz e hne
      have ha : N ≤ a := by
        have := hN _ hne
        exact_mod_cast (show (N : ℚ) ≤ a by linarith)
      obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 ha)
      refine he k ?_
      have : ((k : ℤ) : ℚ) = ((a - N : ℤ) : ℚ) := by rw [hk]
      push_cast at this
      linarith
  · rintro ⟨n, g, rfl⟩
    refine isTwoPowerIntegral_of_forall fun e he => ?_
    rw [coeff_single_mul_apply] at he ⊢
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℚ) = e - (Δ + n) := by
      by_contra hno
      push Not at hno
      exact he (by rw [coeff_natSeries_eq_zero _ hno, mul_zero])
    refine ⟨⟨n + k, by push_cast; linarith⟩, PowerSeries.coeff k g, ?_⟩
    rw [← hk, coeff_natSeries]
    field_simp

/-- A series converges in the disc exactly when its sum at `q = e^h` converges for every complex
`h` with `Re h < 0`, that is for every `q` with `0 < |q| < 1`. -/
theorem convergesInUnitDisc_iff (f : HahnSeries ℚ ℚ) : ConvergesInUnitDisc f ↔
    ∀ h : ℂ, h.re < 0 → Summable fun e : ℚ => (f.coeff e : ℂ) * Complex.exp ((e : ℂ) * h) := by
  refine ⟨fun hf h hh => Summable.of_norm ?_, fun hf r hr => ?_⟩
  · simpa only [norm_ratCast_mul_cexp] using hf.summable_abs_mul_exp hh
  · refine Complex.summable_ofReal.1 ((hf (Real.log r : ℝ) ?_).congr fun e => ?_)
    · simpa using Real.log_neg hr.1 hr.2
    · rw [Real.rpow_def_of_pos hr.1, mul_comm (Real.log r)]
      push_cast
      rfl

/-- A series that converges in the disc has `f(e^h)` as its sum at every complex `h` with
`Re h < 0`. -/
theorem hasSum_evalExp_complex {f : HahnSeries ℚ ℚ} (hf : ConvergesInUnitDisc f) {h : ℂ}
    (hh : h.re < 0) :
    HasSum (fun e : ℚ => (f.coeff e : ℂ) * Complex.exp ((e : ℂ) * h)) (evalExp f h) :=
  evalExp_eq_tsum_cexp f h ▸ ((convergesInUnitDisc_iff f).1 hf h hh).hasSum

/-- **Evaluation is a ring homomorphism** on the series that converge in the disc. -/
theorem evalExp_add_mul {f g : HahnSeries ℚ ℚ} (hf : ConvergesInUnitDisc f)
    (hg : ConvergesInUnitDisc g) {h : ℂ} (hh : h.re < 0) :
    evalExp (f + g) h = evalExp f h + evalExp g h ∧
      evalExp (f * g) h = evalExp f h * evalExp g h ∧ evalExp 1 h = 1 := by
  classical
  have hF := hasSum_evalExp_complex hf hh
  have hG := hasSum_evalExp_complex hg hh
  refine ⟨(hasSum_evalExp_complex (convergesInUnitDisc_add hf hg) hh).unique ?_,
    (hasSum_evalExp_complex (convergesInUnitDisc_mul hf hg) hh).unique ?_, ?_⟩
  · simpa [add_mul] using hF.add hG
  · have hu := summable_mul_of_summable_norm hF.summable.norm hG.summable.norm
    have hS := hu.hasSum
    rw [← tsum_mul_tsum_of_summable_norm hF.summable.norm hG.summable.norm, hF.tsum_eq,
      hG.tsum_eq] at hS
    refine ((Equiv.sigmaFiberEquiv fun p : ℚ × ℚ => p.1 + p.2).hasSum_iff.2 hS).sigma fun e => ?_
    let s : Finset {p : ℚ × ℚ // p.1 + p.2 = e} :=
      (Finset.antidiagonal f.isPWO_support g.isPWO_support e).subtype fun p => p.1 + p.2 = e
    have hs : ((f * g).coeff e : ℂ) * Complex.exp ((e : ℂ) * h) =
        ∑ p ∈ s, ((f.coeff p.1.1 : ℂ) * Complex.exp ((p.1.1 : ℂ) * h)) *
          ((g.coeff p.1.2 : ℂ) * Complex.exp ((p.1.2 : ℂ) * h)) := by
      rw [Finset.sum_subtype_of_mem (fun p : ℚ × ℚ =>
          ((f.coeff p.1 : ℂ) * Complex.exp ((p.1 : ℂ) * h)) *
            ((g.coeff p.2 : ℂ) * Complex.exp ((p.2 : ℂ) * h)))
          fun p hp => (Finset.mem_antidiagonal.1 hp).2.2,
        HahnSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← (Finset.mem_antidiagonal.1 hp).2.2, Rat.cast_mul, Rat.cast_add, add_mul,
        Complex.exp_add]
      ring
    rw [hs]
    refine hasSum_sum_of_ne_finset_zero fun p hp => ?_
    by_contra hne
    refine hp (Finset.mem_subtype.2
      (Finset.mem_antidiagonal.2 ⟨fun h0 => hne ?_, fun h0 => hne ?_, p.2⟩))
    · simp [Equiv.sigmaFiberEquiv, h0]
    · simp [Equiv.sigmaFiberEquiv, h0]
  · rw [← HahnSeries.single_zero_one, evalExp_single_complex]
    simp

/-- **The complex disc.**  The value of a series that converges in the disc is a holomorphic
function of `h` for `Re h < 0`, and real for real `h`. -/
theorem differentiableOn_evalExp {f : HahnSeries ℚ ℚ} (hf : ConvergesInUnitDisc f) :
    DifferentiableOn ℂ (evalExp f) {h : ℂ | h.re < 0} ∧
      ∀ h : ℝ, evalExp f (h : ℂ) = (evalExp f h : ℝ) :=
  ⟨hf.differentiableOn_evalExp, fun h => (ofReal_evalExp f h).symm⟩

/-- **Fractional powers.**  Once around `q = 0` a series in `2^{-c} q^Δ ℤ((q))` takes up the factor
`e^{2πiΔ}` of `q^Δ`; for an integral `Δ` the value depends on `q` alone. -/
theorem evalExp_add_two_pi_mul_I {c : ℕ} {Δ : ℚ} {f : HahnSeries ℚ ℚ}
    (hf : IsTwoPowerIntegral c Δ f) (h : ℂ) :
    evalExp f (h + 2 * Real.pi * Complex.I) =
      Complex.exp (2 * Real.pi * Complex.I * Δ) * evalExp f h := by
  rw [evalExp_eq_tsum_cexp, evalExp_eq_tsum_cexp, ← tsum_mul_left]
  refine tsum_congr fun e => ?_
  by_cases he : f.coeff e = 0
  · simp [he]
  obtain ⟨-, -, hz⟩ := hf
  obtain ⟨a, rfl⟩ := hz e he
  rw [mul_left_comm, ← Complex.exp_add]
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨a, ?_⟩
  push_cast
  ring

/-- The values at all `q = e^h`, `h < 0`, determine a series that converges in the disc. -/
theorem eq_of_evalExp_eq {f g : HahnSeries ℚ ℚ} (hf : ConvergesInUnitDisc f)
    (hg : ConvergesInUnitDisc g) (h : ∀ x < (0 : ℝ), evalExp f x = evalExp g x) : f = g := by
  have hneg : ConvergesInUnitDisc (-g) := fun r hr => by simpa using (hg r hr).neg
  set d : HahnSeries ℚ ℚ := f + -g with hd
  have hdc : ConvergesInUnitDisc d := convergesInUnitDisc_add hf hneg
  have hval : ∀ x < (0 : ℝ), evalExp d x = 0 := fun x hx => by
    have h1 := (evalExp_add_mul hf hneg (h := (x : ℂ)) (by simpa using hx)).1
    rw [← ofReal_evalExp, ← ofReal_evalExp, ← ofReal_evalExp, h x hx] at h1
    have h2 : evalExp (-g) x = -evalExp g x := by
      rw [evalExp_eq_tsum_exp, evalExp_eq_tsum_exp, ← tsum_neg]
      exact tsum_congr fun e => by simp
    rw [h2, Complex.ofReal_neg, add_neg_cancel] at h1
    exact_mod_cast h1
  by_contra hne
  have hd0 : d ≠ 0 := fun h0 => hne (by rwa [hd, ← sub_eq_add_neg, sub_eq_zero] at h0)
  have hlim : Tendsto (fun n : ℕ => ∑' e : ℚ, (d.coeff e : ℝ) *
      Real.exp (((d.order - e : ℚ) : ℝ) * (n + 1))) atTop
      (𝓝 (∑' e : ℚ, if e = d.order then (d.coeff e : ℝ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun e : ℚ => Real.exp (d.order : ℝ) * (|(d.coeff e : ℝ)| * Real.exp (e * (-1))))
      ((hdc.summable_abs_mul_exp (by norm_num)).mul_left _)
      (fun e => ?_) (Eventually.of_forall fun n e => ?_)
    · rcases lt_trichotomy e d.order with he | he | he
      · simp [HahnSeries.coeff_eq_zero_of_lt_order he]
      · simp [he]
      · rw [if_neg he.ne', ← mul_zero (d.coeff e : ℝ)]
        refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
        refine Tendsto.const_mul_atTop_of_neg ?_
          (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
        exact_mod_cast sub_neg.2 he
    · rcases lt_or_ge e d.order with he | he
      · simp [HahnSeries.coeff_eq_zero_of_lt_order he]
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, mul_left_comm,
          ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
        have he' : (d.order : ℝ) ≤ e := by exact_mod_cast he
        push_cast
        nlinarith [n.cast_nonneg (α := ℝ)]
  rw [tsum_ite_eq] at hlim
  have hzero : ∀ n : ℕ, ∑' e : ℚ, (d.coeff e : ℝ) *
      Real.exp (((d.order - e : ℚ) : ℝ) * (n + 1)) = 0 := fun n => by
    have h1 := hval (-(n + 1 : ℝ)) (by linarith [n.cast_nonneg (α := ℝ)])
    rw [evalExp_eq_tsum_exp] at h1
    rw [← mul_zero (Real.exp ((d.order : ℝ) * (n + 1))), ← h1, ← tsum_mul_left]
    refine tsum_congr fun e => ?_
    rw [mul_left_comm, ← Real.exp_add]
    push_cast
    ring_nf
  refine hd0 (HahnSeries.coeff_order_eq_zero.1 ?_)
  have := tendsto_nhds_unique hlim
    ((tendsto_const_nhds (x := (0 : ℝ))).congr fun n => (hzero n).symm)
  exact_mod_cast this

/-- The value at `q = e^h` tends to the constant term of the expansion as `h → 0`. -/
theorem tendsto_evalExp_of_hasExpExpansion {f : HahnSeries ℚ ℚ} {a : ℕ → ℝ}
    (h : HasExpExpansion f a) : Tendsto (evalExp f : ℝ → ℝ) (𝓝[<] 0) (𝓝 (a 0)) := by
  have h1 := h.2 1
  simp only [Finset.sum_range_one, pow_zero, mul_one, pow_one] at h1
  exact tendsto_sub_nhds_zero_iff.1
    (h1.trans_tendsto (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))

/-- Expansions add. -/
theorem hasExpExpansion_add {f g : HahnSeries ℚ ℚ} {a b : ℕ → ℝ} (hf : HasExpExpansion f a)
    (hg : HasExpExpansion g b) : HasExpExpansion (f + g) fun k => a k + b k := by
  refine ⟨(hf.1.and hg.1).mono fun h hh => by simpa [add_mul] using hh.1.add hh.2, fun N => ?_⟩
  refine ((hf.2 N).add (hg.2 N)).congr' ?_ EventuallyEq.rfl
  filter_upwards [hf.1, hg.1] with h h1 h2
  have h3 : evalExp (f + g) h = evalExp f h + evalExp g h := by
    rw [evalExp_eq_tsum_exp, evalExp_eq_tsum_exp, evalExp_eq_tsum_exp, ← h1.tsum_add h2]
    exact tsum_congr fun e => by simp [add_mul]
  simp only [h3, add_mul, Finset.sum_add_distrib]
  ring

/-- The source's coefficients of the figure-eight knot at `x^{5/2}` and `x^{7/2}` are
`q⁻¹ + 3 + q` and `2q⁻² + 2q⁻¹ + 5 + 2q + 2q²`.  At `q = e^ħ` they are the source's series
`5 + ħ² + ħ⁴/12 + ⋯` and `13 + 10ħ² + (17/6)ħ⁴ + ⋯`. -/
theorem hasExpExpansion_figureEight :
    (∃ a : ℕ → ℝ, HasExpExpansion (HahnSeries.single (-1 : ℚ) (1 : ℚ) + HahnSeries.single 0 3 +
        HahnSeries.single 1 1) a ∧ a 0 = 5 ∧ a 1 = 0 ∧ a 2 = 1 ∧ a 3 = 0 ∧ a 4 = 1 / 12) ∧
      ∃ a : ℕ → ℝ, HasExpExpansion (HahnSeries.single (-2 : ℚ) (2 : ℚ) + HahnSeries.single (-1) 2 +
        HahnSeries.single 0 5 + HahnSeries.single 1 2 + HahnSeries.single 2 2) a ∧
        a 0 = 13 ∧ a 1 = 0 ∧ a 2 = 10 ∧ a 3 = 0 ∧ a 4 = 17 / 6 := by
  refine ⟨⟨_, hasExpExpansion_add (hasExpExpansion_add (hasExpExpansion_single (-1) 1)
    (hasExpExpansion_single 0 3)) (hasExpExpansion_single 1 1), ?_⟩,
    ⟨_, hasExpExpansion_add (hasExpExpansion_add (hasExpExpansion_add (hasExpExpansion_add
      (hasExpExpansion_single (-2) 2) (hasExpExpansion_single (-1) 2)) (hasExpExpansion_single 0 5))
      (hasExpExpansion_single 1 2)) (hasExpExpansion_single 2 2), ?_⟩⟩ <;>
    norm_num [Nat.factorial]

/-- The same coefficients as functions of a complex `h`: `3 + 2 cosh h` and
`5 + 4 cosh h + 4 cosh 2h`. -/
theorem evalExp_figureEight (h : ℂ) :
    evalExp (HahnSeries.single (-1 : ℚ) (1 : ℚ) + HahnSeries.single 0 3 + HahnSeries.single 1 1) h =
        3 + 2 * Complex.cosh h ∧
      evalExp (HahnSeries.single (-2 : ℚ) (2 : ℚ) + HahnSeries.single (-1) 2 +
        HahnSeries.single 0 5 + HahnSeries.single 1 2 + HahnSeries.single 2 2) h =
        5 + 4 * Complex.cosh h + 4 * Complex.cosh (2 * h) := by
  have hadd : ∀ f g : HahnSeries ℚ ℚ, f.support.Finite → g.support.Finite →
      evalExp (f + g) h = evalExp f h + evalExp g h := fun f g hf hg => by
    have hs : ∀ φ : HahnSeries ℚ ℚ, φ.support.Finite →
        Summable fun e : ℚ => (φ.coeff e : ℂ) * Complex.exp ((e : ℂ) * h) := fun φ hφ =>
      summable_of_hasFiniteSupport (hφ.subset fun e he h0 => he (by simp [h0]))
    rw [evalExp_eq_tsum_cexp, evalExp_eq_tsum_cexp, evalExp_eq_tsum_cexp,
      ← (hs f hf).tsum_add (hs g hg)]
    exact tsum_congr fun e => by simp [add_mul]
  have hfin : ∀ e a : ℚ, (HahnSeries.single e a).support.Finite := fun e a =>
    (Set.finite_singleton e).subset HahnSeries.support_single_subset
  have hfin' : ∀ f g : HahnSeries ℚ ℚ, f.support.Finite → g.support.Finite →
      (f + g).support.Finite := fun f g hf hg =>
    (hf.union hg).subset (HahnSeries.support_add_subset f g)
  constructor
  · rw [hadd _ _ (hfin' _ _ (hfin _ _) (hfin _ _)) (hfin _ _), hadd _ _ (hfin _ _) (hfin _ _)]
    simp only [evalExp_single_complex, Complex.cosh]
    norm_num
    ring
  · rw [hadd _ _ (hfin' _ _ (hfin' _ _ (hfin' _ _ (hfin _ _) (hfin _ _)) (hfin _ _)) (hfin _ _))
        (hfin _ _), hadd _ _ (hfin' _ _ (hfin' _ _ (hfin _ _) (hfin _ _)) (hfin _ _)) (hfin _ _),
      hadd _ _ (hfin' _ _ (hfin _ _) (hfin _ _)) (hfin _ _), hadd _ _ (hfin _ _) (hfin _ _)]
    simp only [evalExp_single_complex, Complex.cosh]
    norm_num
    ring

/-- Off the disc, here for the geometric series where `|e^h| ≥ 1`, the value is `0`. -/
theorem evalExp_geometric_of_nonneg {h : ℂ} (hh : 0 ≤ h.re) :
    evalExp (natSeries fun _ => 1) h = 0 := by
  rw [evalExp_eq_tsum_cexp]
  refine tsum_eq_zero_of_not_summable fun hs => ?_
  have h1 := (hs.comp_injective (Nat.cast_injective (R := ℚ))).tendsto_atTop_zero.norm
  rw [coeff_natSeries_mul_cexp, norm_zero] at h1
  refine absurd (ge_of_tendsto' h1 fun n => ?_) (not_le.2 one_pos)
  simpa [Complex.norm_exp] using one_le_pow₀ (Real.one_le_exp hh)

/-- **The q-series of a plumbing.**  For a negative definite plumbing graph the coefficients of
`Ẑ_a` form a series that converges in the disc, and the function `Ẑ_a(τ)` on the upper half plane
is its value at `q = e^{2πiτ}`. -/
theorem exists_zhatFunction_eq_evalExp {s : ℕ} {Γ : Plumbing.Graph s} (h : Γ.IsNegativeDefinite)
    (a : Fin s → ℤ) :
    ∃ f : HahnSeries ℚ ℚ, (∀ e : ℚ, f.coeff e = Γ.zhatCoeff a e) ∧ ConvergesInUnitDisc f ∧
      ∀ τ : ℂ, Γ.zhatFunction a τ = evalExp f (2 * Real.pi * Complex.I * τ) := by
  obtain ⟨Δ, b, hb, hsupp, hsum⟩ := Plumbing.Graph.exists_zhat_powerSeries h a
  have hinj : Function.Injective fun n : ℕ => Δ + (n : ℚ) := fun m n hmn => by simpa using hmn
  let f : HahnSeries ℚ ℚ := ⟨Γ.zhatCoeff a, by
    refine Set.IsPWO.mono (t := Set.range fun n : ℕ => Δ + (n : ℚ)) ?_ fun e he => ?_
    · rw [← Set.image_univ]
      exact (Set.IsPWO.of_linearOrder _).image_of_monotone fun m n hmn => by simpa using hmn
    · obtain ⟨n, rfl⟩ := hsupp e he
      exact ⟨n, rfl⟩⟩
  refine ⟨f, fun e => rfl, fun r hr => ?_, fun τ => ?_⟩
  · refine (hinj.summable_iff fun e he => ?_).1 ?_
    · rw [show f.coeff e = 0 from by_contra fun h0 => he ?_, Rat.cast_zero, zero_mul]
      obtain ⟨n, rfl⟩ := hsupp e h0
      exact ⟨n, rfl⟩
    · have h1 := Complex.summable_ofReal.1 ((hsum r (by
        rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2)).congr fun n =>
          show (b n : ℂ) * (r : ℂ) ^ n = (((b n : ℝ) * r ^ n : ℝ) : ℂ) by push_cast; rfl)
      refine (h1.mul_left (r ^ (Δ : ℝ) / 2 ^ s)).congr fun n => ?_
      simp only [Function.comp_apply, f, hb]
      push_cast
      rw [Real.rpow_add hr.1, Real.rpow_natCast]
      ring
  · rw [evalExp_eq_tsum_cexp, Plumbing.Graph.zhatFunction]
    exact tsum_congr fun e => congrArg (_ * Complex.exp ·) (by ring)

end GukovManolescu.QSeriesTests
