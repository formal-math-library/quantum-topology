import Canon.Lemmas.NumberField.FourSquares.NonSquarePrimes
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The sum over the primes of a number field near `1`

For a number field `K` the sum of `N(v)^(-s)` over the primes `v` of `K` is `log (1 / (s - 1))` up
to a bounded function, as `s` tends to `1` from above.
-/

open IsDedekindDomain NumberField Filter Topology Asymptotics
open scoped ENNReal

namespace ComplementaryLemmas.FrobeniusDensity

open NumberField.LocalSquares

variable {K : Type*} [Field K] [NumberField K]

/-- The norm of a prime is at least `2`. -/
theorem two_le_absNorm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.2 v.isPrime.ne_top
  omega

/-- Products of primes in two disjoint sets are different products of primes in their union. -/
theorem zetaSum_mul_le (s : ℝ) {P Q R : HeightOneSpectrum (𝓞 K) → Prop}
    (hQR : ∀ v, Q v → ¬ R v) (h : ∀ v, Q v ∨ R v → P v) :
    zetaSum K s Q * zetaSum K s R ≤ zetaSum K s P := by
  classical
  let f : {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ v ∈ m, Q v} ×
      {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ v ∈ m, R v} →
        {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ v ∈ m, P v} := fun p =>
    ⟨p.1.1 + p.2.1, fun v hv => h v ((Multiset.mem_add.1 hv).imp (p.1.2 v) (p.2.2 v))⟩
  have hfil : ∀ p, (f p).1.filter Q = p.1.1 ∧ (f p).1.filter (fun v => ¬ Q v) = p.2.1 := fun p => by
    have h1 : p.1.1.filter Q = p.1.1 := Multiset.filter_eq_self.2 p.1.2
    have h2 : p.2.1.filter Q = 0 := Multiset.filter_eq_nil.2 fun v hv hQ => hQR v hQ (p.2.2 v hv)
    have h3 : (p.1.1.filter fun v => ¬ Q v) = 0 :=
      Multiset.filter_eq_nil.2 fun v hv => not_not.2 (p.1.2 v hv)
    have h4 : (p.2.1.filter fun v => ¬ Q v) = p.2.1 :=
      Multiset.filter_eq_self.2 fun v hv hQ => hQR v hQ (p.2.2 v hv)
    simp [f, Multiset.filter_add, h1, h2, h3, h4]
  have hf : Function.Injective f := fun p q hpq => Prod.ext
    (Subtype.ext (by rw [← (hfil p).1, ← (hfil q).1, hpq]))
    (Subtype.ext (by rw [← (hfil p).2, ← (hfil q).2, hpq]))
  calc zetaSum K s Q * zetaSum K s R
      = ∑' p : {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ v ∈ m, Q v} ×
        {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ v ∈ m, R v},
          weight K s p.1.1 * weight K s p.2.1 := by
        rw [ENNReal.tsum_prod', zetaSum, zetaSum, ← ENNReal.tsum_mul_right]
        simp_rw [← ENNReal.tsum_mul_left]
    _ = ∑' p, weight K s (f p).1 := tsum_congr fun p => (weight_add s _ _).symm
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hf fun m => weight K s m.1

/-- The zeta sum increases with the set of primes. -/
theorem zetaSum_mono (s : ℝ) {P Q : HeightOneSpectrum (𝓞 K) → Prop} (h : ∀ v, P v → Q v) :
    zetaSum K s P ≤ zetaSum K s Q := by
  let f : {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ v ∈ m, P v} →
      {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ v ∈ m, Q v} := fun m =>
    ⟨m.1, fun v hv => h v (m.2 v hv)⟩
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := f) (fun a b hab => Subtype.ext (by
    simpa [f] using hab)) fun m => weight K s m.1

/-- The zeta sum over the powers of one prime is a geometric series. -/
theorem zetaSum_eq_singleton (s : ℝ) (v : HeightOneSpectrum (𝓞 K)) :
    zetaSum K s (· = v) = (1 - primeWeight K s v)⁻¹ := by
  rw [← ENNReal.tsum_geometric]
  let e : ℕ ≃ {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ w ∈ m, w = v} :=
    { toFun n := ⟨Multiset.replicate n v, fun w hw => Multiset.eq_of_mem_replicate hw⟩
      invFun m := m.1.card
      left_inv n := by simp
      right_inv m := Subtype.ext (Multiset.eq_replicate_card.2 m.2).symm }
  rw [zetaSum, ← e.tsum_eq]
  exact tsum_congr fun n => by simp [e, weight]

/-- The zeta sum over finitely many primes is the product of geometric series. -/
theorem zetaSum_mem_finset (s : ℝ) (T : Finset (HeightOneSpectrum (𝓞 K))) :
    zetaSum K s (· ∈ T) = ∏ v ∈ T, (1 - primeWeight K s v)⁻¹ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [zetaSum, tsum_eq_single (⟨0, by simp⟩ : {m : Multiset (HeightOneSpectrum (𝓞 K)) //
      ∀ v ∈ m, v ∈ (∅ : Finset (HeightOneSpectrum (𝓞 K)))}) fun m hm => absurd (Subtype.ext
      (Multiset.eq_zero_of_forall_notMem fun v hv => Finset.notMem_empty v (m.2 v hv))) hm]
    simp [weight]
  | insert v T hv ih =>
    rw [Finset.prod_insert hv, ← ih, ← zetaSum_eq_singleton]
    refine le_antisymm (zetaSum_le_mul s fun w hw => Finset.mem_insert.1 hw)
      (zetaSum_mul_le s ?_ fun w hw => Finset.mem_insert.2 hw)
    rintro w rfl
    exact hv

/-- The term `N(v)^(-s)` of a prime as a real number. -/
theorem rpow_absNorm_mem (v : HeightOneSpectrum (𝓞 K)) {s : ℝ} (hs : 1 ≤ s) :
    0 < (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) ∧ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast two_le_absNorm v
  refine ⟨Real.rpow_pos_of_pos (by linarith) _, ?_⟩
  calc (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = 1 / (Ideal.absNorm v.asIdeal : ℝ) := by rw [Real.rpow_neg_one, one_div]
    _ ≤ 1 / 2 := one_div_le_one_div_of_le two_pos h2

/-- The logarithm of the geometric series of a prime. -/
noncomputable def logFactor (s : ℝ) (v : HeightOneSpectrum (𝓞 K)) : ℝ :=
  -Real.log (1 - (Ideal.absNorm v.asIdeal : ℝ) ^ (-s))

/-- The logarithm of the geometric series exceeds the term of the prime by less than the double of
its square. -/
theorem logFactor_mem (v : HeightOneSpectrum (𝓞 K)) {s : ℝ} (hs : 1 ≤ s) :
    (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) ≤ logFactor s v ∧
      logFactor s v ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) +
        2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨h0, h1⟩ := rpow_absNorm_mem v hs
  have h2 : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast two_le_absNorm v
  set x := (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) with hx
  constructor
  · have := Real.log_le_sub_one_of_pos (x := 1 - x) (by linarith)
    rw [logFactor]
    linarith
  · have h3 := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_pos h0]; linarith) 1
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
      div_one, abs_of_pos h0] at h3
    have h4 : x ^ (1 + 1) / (1 - x) ≤ 2 * x ^ 2 := by
      rw [one_add_one_eq_two, div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.2 h1)]
    have h5 : x ^ 2 ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have h6 := (abs_le.1 h3).1
    rw [logFactor]
    linarith

/-- The zeta sum over finitely many primes as an exponential. -/
theorem zetaSum_mem_finset_eq_exp {s : ℝ} (hs : 1 ≤ s) (T : Finset (HeightOneSpectrum (𝓞 K))) :
    zetaSum K s (· ∈ T) = ENNReal.ofReal (Real.exp (∑ v ∈ T, logFactor s v)) := by
  rw [zetaSum_mem_finset, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun v _ => (Real.exp_pos _).le]
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨h0, h1⟩ := rpow_absNorm_mem v hs
  rw [logFactor, Real.exp_neg, Real.exp_log (by linarith), ENNReal.ofReal_inv_of_pos (by linarith),
    ENNReal.ofReal_sub _ h0.le, ENNReal.ofReal_one, primeWeight]

/-- The zeta sum is bounded by the exponential of the sum of the logarithms. -/
theorem zetaSum_true_le {s : ℝ} (hs : 1 ≤ s)
    (hsum : Summable fun v : HeightOneSpectrum (𝓞 K) => logFactor s v) :
    zetaSum K s (fun _ => True) ≤
      ENNReal.ofReal (Real.exp (∑' v : HeightOneSpectrum (𝓞 K), logFactor s v)) := by
  classical
  rw [zetaSum, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  set T : Finset (HeightOneSpectrum (𝓞 K)) := F.biUnion fun m => m.1.toFinset with hT
  have hF : ∀ m ∈ F, ∀ v ∈ m.1, v ∈ T := fun m hm v hv =>
    Finset.mem_biUnion.2 ⟨m, hm, Multiset.mem_toFinset.2 hv⟩
  let f : F → {m : Multiset (HeightOneSpectrum (𝓞 K)) // ∀ v ∈ m, v ∈ T} := fun m =>
    ⟨m.1.1, hF m.1 m.2⟩
  have hf : Function.Injective f := fun a b hab => Subtype.ext (Subtype.ext (by
    simpa [f] using hab))
  calc ∑ m ∈ F, weight K s m.1 = ∑' m : F, weight K s (f m).1 := by
        rw [Finset.tsum_subtype F fun m => weight K s m.1]
    _ ≤ zetaSum K s (· ∈ T) := ENNReal.tsum_comp_le_tsum_of_injective hf fun m => weight K s m.1
    _ = ENNReal.ofReal (Real.exp (∑ v ∈ T, logFactor s v)) := zetaSum_mem_finset_eq_exp hs T
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hsum.sum_le_tsum T fun v _ =>
        (rpow_absNorm_mem v hs).1.le.trans (logFactor_mem v hs).1))

variable (K) in
/-- Near `1` the logarithms of the geometric series of the primes are summable and their sum is
`log (1 / (s - 1))` up to a bounded function. -/
theorem exists_abs_tsum_logFactor_sub_le :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), (Summable fun v : HeightOneSpectrum (𝓞 K) => logFactor s v) ∧
      |(∑' v : HeightOneSpectrum (𝓞 K), logFactor s v) - Real.log (1 / (s - 1))| ≤ C := by
  obtain ⟨r, hr, hres⟩ := exists_residue (K := K)
  refine ⟨max |Real.log (2 * r)| |Real.log (r / 2)|, ?_⟩
  filter_upwards [hres, self_mem_nhdsWithin] with s ⟨hlo, hhi⟩ (hs1 : 1 < s)
  have hs0 : 0 < s - 1 := sub_pos.2 hs1
  have hnn : ∀ v : HeightOneSpectrum (𝓞 K), 0 ≤ logFactor s v := fun v =>
    (rpow_absNorm_mem v hs1.le).1.le.trans (logFactor_mem v hs1.le).1
  have hT : ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
      ∑ v ∈ T, logFactor s v ≤ Real.log (2 * r / (s - 1)) := fun T => by
    have h := (zetaSum_mem_finset_eq_exp hs1.le T).symm.le.trans
      ((zetaSum_mono s fun v _ => trivial).trans hhi)
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    exact (Real.le_log_iff_exp_le (by positivity)).2 h
  have hsum : Summable fun v : HeightOneSpectrum (𝓞 K) => logFactor s v :=
    summable_of_sum_le hnn hT
  refine ⟨hsum, ?_⟩
  have hup := Real.tsum_le_of_sum_le hnn hT
  have hlow := hlo.trans (zetaSum_true_le hs1.le hsum)
  rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
    ← Real.log_le_iff_le_exp (by positivity)] at hlow
  rw [show 2 * r / (s - 1) = 2 * r * (1 / (s - 1)) by ring,
    Real.log_mul (by positivity) (by positivity)] at hup
  rw [show r / (2 * (s - 1)) = r / 2 * (1 / (s - 1)) by field_simp,
    Real.log_mul (by positivity) (by positivity)] at hlow
  rw [abs_le]
  constructor
  · have := neg_abs_le (Real.log (r / 2))
    have := le_max_right |Real.log (2 * r)| |Real.log (r / 2)|
    linarith
  · have := le_abs_self (Real.log (2 * r))
    have := le_max_left |Real.log (2 * r)| |Real.log (r / 2)|
    linarith

/-- The terms of the primes are summable to the right of `1`. -/
theorem summable_rpow_absNorm {s : ℝ} (hs : 1 < s) :
    Summable fun v : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-s) := by
  obtain ⟨C, hC⟩ := exists_abs_tsum_logFactor_sub_le K
  obtain ⟨t, ⟨ht, -⟩, ht1, hts⟩ := (hC.and (Ioo_mem_nhdsGT hs)).exists
  refine Summable.of_nonneg_of_le (fun v => (rpow_absNorm_mem v hs.le).1.le) (fun v => ?_) ht
  have h2 : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := by exact_mod_cast two_le_absNorm v
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans
    (logFactor_mem v ht1.le).1

variable (K) in
/-- The sum of `N(v)^(-s)` over the primes is `log (1 / (s - 1))` up to a bounded function. -/
theorem isBigO_tsum_sub_log :
    (fun s : ℝ => (∑' v : HeightOneSpectrum (𝓞 K), (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)) -
      Real.log (1 / (s - 1))) =O[𝓝[>] 1] fun _ => (1 : ℝ) := by
  obtain ⟨C, hC⟩ := exists_abs_tsum_logFactor_sub_le K
  have h2 := (summable_rpow_absNorm (K := K) one_lt_two).mul_left 2
  refine IsBigO.of_bound (C + ∑' v : HeightOneSpectrum (𝓞 K),
    2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ)) ?_
  filter_upwards [hC, self_mem_nhdsWithin] with s ⟨hsum, habs⟩ (hs1 : 1 < s)
  have hx := summable_rpow_absNorm (K := K) hs1
  have hle := hx.tsum_le_tsum (fun v => (logFactor_mem v hs1.le).1) hsum
  have hge := hsum.tsum_le_tsum (fun v => (logFactor_mem v hs1.le).2) (hx.add h2)
  rw [hx.tsum_add h2] at hge
  rw [norm_one, mul_one, Real.norm_eq_abs, abs_le]
  obtain ⟨h3, h4⟩ := abs_le.1 habs
  have h5 : 0 ≤ ∑' v : HeightOneSpectrum (𝓞 K), 2 * (Ideal.absNorm v.asIdeal : ℝ) ^ (-2 : ℝ) :=
    tsum_nonneg fun v => by positivity
  constructor <;> linarith

end ComplementaryLemmas.FrobeniusDensity
