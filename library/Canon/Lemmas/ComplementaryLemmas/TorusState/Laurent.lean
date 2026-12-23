/-
Laurent expansions of functions.
-/
import Canon.Algebra.Vertex.FreeFermion.ChiralState

/-!
# Laurent expansions of functions

A function has at most one Laurent expansion at a point, a meromorphic function has one, and the
expansion of the derivative is the derivative of the expansion.

## Main results

* `ComplementaryLemmas.Laurent.hasLaurentSeriesAt_iff`: the expansion as a sum over the integers.
* `ComplementaryLemmas.Laurent.eq_of_hasLaurentSeriesAt`: uniqueness.
* `ComplementaryLemmas.Laurent.exists_hasLaurentSeriesAt`: existence.
* `ComplementaryLemmas.Laurent.hasLaurentSeriesAt_deriv`: the derivative.
-/

open Filter FormalMultilinearSeries
open scoped Topology

noncomputable section

namespace ComplementaryLemmas.Laurent

variable {f g : ℂ → ℂ} {F G : LaurentSeries ℂ} {x : ℂ}

/-- A sum over the integers from a sum over the natural numbers. -/
theorem hasSum_int_iff {N : ℕ} (h0 : ∀ n : ℤ, n < -N → F.coeff n = 0) (w a : ℂ) :
    HasSum (fun k : ℕ => F.coeff (k - N) * w ^ ((k : ℤ) - N)) a ↔
      HasSum (fun n : ℤ => F.coeff n * w ^ n) a := by
  have hi : Function.Injective fun k : ℕ => (k : ℤ) - N := fun k l h =>
    Int.natCast_inj.1 (sub_left_injective h)
  refine hi.hasSum_iff (f := fun n : ℤ => F.coeff n * w ^ n) fun n hn => ?_
  have hlt : n < -N := by
    by_contra hlt
    refine hn ⟨(n + N).toNat, ?_⟩
    show ((n + N).toNat : ℤ) - N = n
    omega
  show F.coeff n * w ^ n = 0
  rw [h0 n hlt, zero_mul]

/-- A Laurent series has finitely many negative terms. -/
theorem exists_coeff_eq_zero (F : LaurentSeries ℂ) : ∃ N : ℕ, ∀ n : ℤ, n < -N → F.coeff n = 0 :=
  ⟨(-F.order).toNat, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

/-- The expansion as a sum over the integers. -/
theorem hasLaurentSeriesAt_iff : HasLaurentSeriesAt f F x ↔
    ∀ᶠ w in 𝓝[≠] x, HasSum (fun n : ℤ => F.coeff n * (w - x) ^ n) (f w) := by
  constructor
  · rintro ⟨N, h0, h1⟩
    exact h1.mono fun w hw => (hasSum_int_iff h0 _ _).1 hw
  · intro h
    obtain ⟨N, h0⟩ := exists_coeff_eq_zero F
    exact ⟨N, h0, h.mono fun w hw => (hasSum_int_iff h0 _ _).2 hw⟩

/-- The expansion as a power series, after multiplication by a power of the coordinate that clears
the pole. -/
theorem hasLaurentSeriesAt_iff_hasSum {N : ℕ} (h0 : ∀ n : ℤ, n < -N → F.coeff n = 0) :
    HasLaurentSeriesAt f F x ↔ ∀ᶠ w in 𝓝[≠] x,
      HasSum (fun k : ℕ => F.coeff (k - N) * (w - x) ^ k) ((w - x) ^ N * f w) := by
  rw [hasLaurentSeriesAt_iff]
  refine eventually_congr ?_
  filter_upwards [self_mem_nhdsWithin] with w hwx
  have hne : w - x ≠ 0 := sub_ne_zero.2 hwx
  rw [← hasSum_int_iff h0, ← hasSum_mul_left_iff (pow_ne_zero N hne)]
  refine Iff.of_eq (congrArg (HasSum · _) (funext fun k => ?_))
  rw [zpow_sub₀ hne, zpow_natCast, zpow_natCast]
  field_simp

/-- A power series that converges near a point is analytic there. -/
theorem hasFPowerSeriesAt_tsum {a : ℕ → ℂ}
    (h : ∀ᶠ w in 𝓝[≠] x, Summable fun k => a k * (w - x) ^ k) :
    HasFPowerSeriesAt (fun w => ∑' k, a k * (w - x) ^ k) (ofScalars ℂ a) x := by
  rw [hasFPowerSeriesAt_iff']
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with w hw
  have hs : Summable fun k => a k * (w - x) ^ k := by
    by_cases hwx : w = x
    · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      rw [hwx, sub_self, zero_pow (Finset.notMem_singleton.1 hk), mul_zero]
    · exact hw hwx
  simpa only [coeff_ofScalars, smul_eq_mul, mul_comm] using hs.hasSum

/-- The expansion as that of an analytic function, after multiplication by a power of the coordinate
that clears the pole. -/
theorem exists_hasFPowerSeriesAt (h : HasLaurentSeriesAt f F x) {N : ℕ}
    (h0 : ∀ n : ℤ, n < -N → F.coeff n = 0) : ∃ p : ℂ → ℂ,
      HasFPowerSeriesAt p (ofScalars ℂ fun k => F.coeff (k - N)) x ∧
        ∀ᶠ w in 𝓝[≠] x, (w - x) ^ N * f w = p w := by
  have h1 := (hasLaurentSeriesAt_iff_hasSum h0).1 h
  exact ⟨_, hasFPowerSeriesAt_tsum (h1.mono fun w hw => hw.summable),
    h1.mono fun w hw => hw.tsum_eq.symm⟩

/-- A function with a Laurent expansion is meromorphic. -/
theorem meromorphicAt (h : HasLaurentSeriesAt f F x) : MeromorphicAt f x := by
  obtain ⟨N, h0⟩ := exists_coeff_eq_zero F
  obtain ⟨p, hp, he⟩ := exists_hasFPowerSeriesAt h h0
  have h1 : AnalyticAt ℂ (fun w => (w - x) ^ N) x := by fun_prop
  refine (h1.meromorphicAt.inv.mul hp.analyticAt.meromorphicAt).congr ?_
  filter_upwards [he, self_mem_nhdsWithin] with w hw hwx
  have hne : w - x ≠ 0 := sub_ne_zero.2 hwx
  rw [Pi.mul_apply, Pi.inv_apply, ← hw, inv_mul_cancel_left₀ (pow_ne_zero N hne)]

/-- A function whose expansion has no negative terms extends analytically. -/
theorem exists_analyticAt (h : HasLaurentSeriesAt f F x) (h0 : ∀ n : ℤ, n < 0 → F.coeff n = 0) :
    ∃ p, AnalyticAt ℂ p x ∧ f =ᶠ[𝓝[≠] x] p := by
  obtain ⟨p, hp, he⟩ := exists_hasFPowerSeriesAt (N := 0) h (by simpa using h0)
  exact ⟨p, hp.analyticAt, he.mono fun w hw => by rw [← hw, pow_zero, one_mul]⟩

/-- **Uniqueness of the Laurent expansion.** -/
theorem eq_of_hasLaurentSeriesAt (hF : HasLaurentSeriesAt f F x) (hG : HasLaurentSeriesAt g G x)
    (h : f =ᶠ[𝓝[≠] x] g) : F = G := by
  obtain ⟨N₁, h1⟩ := exists_coeff_eq_zero F
  obtain ⟨N₂, h2⟩ := exists_coeff_eq_zero G
  have h3 : ∀ n : ℤ, n < -(N₁ + N₂ : ℕ) → F.coeff n = 0 := fun n hn => h1 n (by omega)
  have h4 : ∀ n : ℤ, n < -(N₁ + N₂ : ℕ) → G.coeff n = 0 := fun n hn => h2 n (by omega)
  obtain ⟨p, hp, hpf⟩ := exists_hasFPowerSeriesAt hF h3
  obtain ⟨q, hq, hqg⟩ := exists_hasFPowerSeriesAt hG h4
  have e : p =ᶠ[𝓝 x] q := by
    refine (hp.analyticAt.frequently_eq_iff_eventually_eq hq.analyticAt).1
      (Eventually.frequently ?_)
    filter_upwards [hpf, hqg, h] with w h5 h6 h7
    rw [← h5, ← h6, h7]
  have e1 := (ofScalars_series_eq_iff ℂ _ _).1 (hp.eq_formalMultilinearSeries_of_eventually hq e)
  ext n
  by_cases hn : n < -(N₁ + N₂ : ℕ)
  · rw [h3 n hn, h4 n hn]
  · have e2 := congrFun e1 (n + (N₁ + N₂ : ℕ)).toNat
    beta_reduce at e2
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel_right] at e2

/-- Functions that agree near the point have the same expansion. -/
theorem congr (hF : HasLaurentSeriesAt f F x) (h : f =ᶠ[𝓝[≠] x] g) : HasLaurentSeriesAt g F x := by
  rw [hasLaurentSeriesAt_iff] at hF ⊢
  filter_upwards [hF, h] with w hw he
  rwa [← he]

/-- The expansion of a sum. -/
theorem add (hF : HasLaurentSeriesAt f F x) (hG : HasLaurentSeriesAt g G x) :
    HasLaurentSeriesAt (fun w => f w + g w) (F + G) x := by
  rw [hasLaurentSeriesAt_iff] at hF hG ⊢
  filter_upwards [hF, hG] with w h1 h2
  simpa only [HahnSeries.coeff_add, add_mul] using h1.add h2

/-- The expansion of a multiple. -/
theorem smul (c : ℂ) (hF : HasLaurentSeriesAt f F x) :
    HasLaurentSeriesAt (fun w => c * f w) (c • F) x := by
  rw [hasLaurentSeriesAt_iff] at hF ⊢
  filter_upwards [hF] with w hw
  simpa only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc] using hw.mul_left c

/-- The expansion of a finite sum. -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {F : ι → LaurentSeries ℂ}
    (h : ∀ i ∈ s, HasLaurentSeriesAt (f i) (F i) x) :
    HasLaurentSeriesAt (fun w => ∑ i ∈ s, f i w) (∑ i ∈ s, F i) x := by
  simp only [hasLaurentSeriesAt_iff] at h ⊢
  filter_upwards [(s.eventually_all).2 h] with w hw
  simpa only [HahnSeries.coeff_sum, Finset.sum_mul] using hasSum_sum hw

/-- The expansion of a power of the coordinate. -/
theorem hasLaurentSeriesAt_single (n : ℤ) (c : ℂ) :
    HasLaurentSeriesAt (fun w => c * (w - x) ^ n) (HahnSeries.single n c) x := by
  refine hasLaurentSeriesAt_iff.2 (Eventually.of_forall fun w => ?_)
  convert hasSum_ite_eq n (c * (w - x) ^ n) using 2 with m
  by_cases h : m = n
  · rw [if_pos h, h, HahnSeries.coeff_single_same]
  · rw [if_neg h, HahnSeries.coeff_single_of_ne h, zero_mul]

/-- A function that the `N`-th power of the coordinate makes analytic has an expansion with no terms
below `-N`. -/
theorem exists_hasLaurentSeriesAt_of_analyticAt {N : ℕ}
    (h : AnalyticAt ℂ (fun z => (z - x) ^ N • f z) x) :
    ∃ F, HasLaurentSeriesAt f F x ∧ ∀ n : ℤ, n < -N → F.coeff n = 0 := by
  let a : ℤ → ℂ := fun n => if n < -N then 0 else
    iteratedDeriv (n + N).toNat (fun z => (z - x) ^ N • f z) x / (n + N).toNat.factorial
  have ha : BddBelow (Function.support a) := ⟨-N, fun n hn => by
    by_contra hlt
    exact hn (if_pos (not_le.1 hlt))⟩
  have h0 : ∀ n : ℤ, n < -N → (HahnSeries.ofSuppBddBelow a ha).coeff n = 0 := fun n hn => if_pos hn
  refine ⟨HahnSeries.ofSuppBddBelow a ha, (hasLaurentSeriesAt_iff_hasSum h0).2 ?_, h0⟩
  have h1 := hasFPowerSeriesAt_iff'.1 h.hasFPowerSeriesAt
  filter_upwards [nhdsWithin_le_nhds h1] with w hw
  refine hw.congr_fun fun k => ?_
  rw [HahnSeries.coeff_ofSuppBddBelow, coeff_ofScalars, smul_eq_mul, mul_comm]
  show _ * (if _ then _ else _) = _
  rw [if_neg (by omega), sub_add_cancel, Int.toNat_natCast]

/-- **A meromorphic function has a Laurent expansion.** -/
theorem exists_hasLaurentSeriesAt (h : MeromorphicAt f x) : ∃ F, HasLaurentSeriesAt f F x := by
  obtain ⟨N, h⟩ := h
  obtain ⟨F, hF, -⟩ := exists_hasLaurentSeriesAt_of_analyticAt h
  exact ⟨F, hF⟩

/-- An even or odd function has an even or odd expansion: the expansion of `f (-w)`. -/
theorem hasLaurentSeriesAt_neg (hF : HasLaurentSeriesAt f F 0) :
    HasLaurentSeriesAt (fun w => f (-w)) (LaurentSeries.negVar ℂ F) 0 := by
  rw [hasLaurentSeriesAt_iff] at hF ⊢
  have ht : Tendsto (fun w : ℂ => -w) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left
      nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0) using neg_ne_zero.2 hw⟩
  filter_upwards [ht.eventually hF] with w hw
  refine hw.congr_fun fun n => ?_
  show (-1) ^ n * F.coeff n * (w - 0) ^ n = _
  rw [sub_zero, sub_zero, ← neg_one_mul w, mul_zpow]
  ring

/-- The coefficients of the derivative of a Laurent series. -/
theorem coeff_derivative (F : LaurentSeries ℂ) (n : ℤ) :
    (LaurentSeries.derivative ℂ F).coeff n = (n + 1) * F.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one,
    Ring.choose_one_right, zsmul_eq_mul]
  push_cast
  rfl

/-- Series with the same derivative differ by a constant. -/
theorem eq_add_single_of_derivative_eq
    (h : LaurentSeries.derivative ℂ F = LaurentSeries.derivative ℂ G) :
    F = G + HahnSeries.single 0 (F.coeff 0 - G.coeff 0) := by
  ext n
  rw [HahnSeries.coeff_add]
  by_cases hn : n = 0
  · rw [hn, HahnSeries.coeff_single_same, add_sub_cancel]
  · have h1 := congrArg (fun F => HahnSeries.coeff F (n - 1)) h
    simp only [coeff_derivative, sub_add_cancel] at h1
    have h2 : (((n - 1 : ℤ) : ℂ) + 1) ≠ 0 := by
      push_cast
      rw [sub_add_cancel]
      exact_mod_cast hn
    rw [HahnSeries.coeff_single_of_ne hn, add_zero, mul_left_cancel₀ h2 h1]

/-- The Taylor coefficients of the function `(w - x) p'`. -/
theorem hasSum_sub_mul_deriv {p : ℂ → ℂ} {a : ℕ → ℂ} (hp : HasFPowerSeriesAt p (ofScalars ℂ a) x) :
    ∀ᶠ w in 𝓝 x, HasSum (fun k : ℕ => k * a k * (w - x) ^ k) ((w - x) * deriv p w) := by
  have h1 := hp.analyticAt
  have h2 := (ofScalars_series_eq_iff ℂ _ _).1 (hp.eq_formalMultilinearSeries h1.hasFPowerSeriesAt)
  filter_upwards [hasFPowerSeriesAt_iff'.1 h1.deriv.hasFPowerSeriesAt] with w hw
  have hi : Function.Injective fun k : ℕ => k + 1 := add_left_injective 1
  refine (hi.hasSum_iff fun k hk => ?_).1 ((hw.mul_left (w - x)).congr_fun fun k => ?_)
  · obtain rfl : k = 0 := by
      by_contra h0
      exact hk ⟨k - 1, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h0)⟩
    rw [Nat.cast_zero, zero_mul, zero_mul]
  · have h3 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k.succ_ne_zero
    rw [Function.comp_apply, congrFun h2 (k + 1), coeff_ofScalars, smul_eq_mul, iteratedDeriv_succ',
      Nat.factorial_succ, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ h3]
    ring

/-- **The expansion of the derivative.** -/
theorem hasLaurentSeriesAt_deriv (hF : HasLaurentSeriesAt f F x) :
    HasLaurentSeriesAt (deriv f) (LaurentSeries.derivative ℂ F) x := by
  obtain ⟨N, h0⟩ := exists_coeff_eq_zero F
  obtain ⟨p, hp, he⟩ := exists_hasFPowerSeriesAt hF h0
  rw [hasLaurentSeriesAt_iff_hasSum (N := N + 1) fun n hn => by
    rw [coeff_derivative, h0 _ (by push_cast at hn; omega), mul_zero]]
  have e : f =ᶠ[𝓝[≠] x] fun w => ((w - x) ^ N)⁻¹ * p w := by
    filter_upwards [he, self_mem_nhdsWithin] with w hw hwx
    rw [← hw, inv_mul_cancel_left₀ (pow_ne_zero N (sub_ne_zero.2 hwx))]
  filter_upwards [e.nhdsNE_deriv, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hasSum_sub_mul_deriv hp), nhdsWithin_le_nhds (hasFPowerSeriesAt_iff'.1 hp),
    nhdsWithin_le_nhds hp.analyticAt.eventually_analyticAt] with w h1 hwx h2 h3 h4
  have hne : w - x ≠ 0 := sub_ne_zero.2 hwx
  have h5 : HasDerivAt (fun w => ((w - x) ^ N)⁻¹ * p w)
      (-(N * (w - x) ^ (N - 1) * 1) / ((w - x) ^ N) ^ 2 * p w + ((w - x) ^ N)⁻¹ * deriv p w) w :=
    ((((hasDerivAt_id w).sub_const x).pow N).inv (pow_ne_zero N hne)).mul
      h4.differentiableAt.hasDerivAt
  have h6 : (w - x) ^ (N + 1) * (-(N * (w - x) ^ (N - 1) * 1) / ((w - x) ^ N) ^ 2 * p w +
      ((w - x) ^ N)⁻¹ * deriv p w) = -N * p w + (w - x) * deriv p w := by
    rcases N with _ | N
    · simp
    · rw [Nat.add_sub_cancel]
      field_simp
      ring
  rw [h1, h5.deriv, h6]
  refine ((h3.mul_left (-N : ℂ)).add h2).congr_fun fun k => ?_
  rw [coeff_derivative, coeff_ofScalars, smul_eq_mul]
  push_cast
  rw [show (k : ℤ) - (N + 1) + 1 = k - N by ring]
  ring

/-- The coefficients of the iterated derivatives of a Laurent series. -/
theorem coeff_iterate_derivative (F : LaurentSeries ℂ) (k : ℕ) (n : ℤ) :
    ((LaurentSeries.derivative ℂ)^[k] F).coeff n =
      (∏ j ∈ Finset.range k, ((n : ℂ) + 1 + j)) * F.coeff (n + k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_derivative, ih, Finset.prod_range_succ']
    push_cast
    rw [show n + 1 + (k : ℤ) = n + (k + 1) by ring, add_zero, ← mul_assoc, mul_comm ((n : ℂ) + 1)]
    congr 2
    refine Finset.prod_congr rfl fun j _ => ?_
    ring

/-- The polar part of the iterated derivatives of a series with a simple pole. -/
theorem coeff_iterate_derivative_neg (hF : ∀ n : ℤ, n < -1 → F.coeff n = 0)
    (k m : ℕ) : ((LaurentSeries.derivative ℂ)^[k] F).coeff (-(m : ℤ) - 1) =
      if k = m then (-1) ^ k * k.factorial * F.coeff (-1) else 0 := by
  rw [coeff_iterate_derivative]
  split_ifs with h
  · subst h
    rw [show -(k : ℤ) - 1 + k = -1 by ring]
    congr 1
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ', Nat.factorial_succ, pow_succ]
      push_cast at ih ⊢
      have h1 : ∏ j ∈ Finset.range k, (-((k : ℂ) + 1) - 1 + 1 + (j + 1)) =
          ∏ j ∈ Finset.range k, (-(k : ℂ) - 1 + 1 + j) :=
        Finset.prod_congr rfl fun j _ => by ring
      rw [h1, ih]
      ring
  · rcases lt_or_gt_of_ne h with h | h
    · rw [hF _ (by omega), mul_zero]
    · rw [Finset.prod_eq_zero (Finset.mem_range.2 h) (by push_cast; ring), zero_mul]

/-- The expansion of the iterated derivatives. -/
theorem hasLaurentSeriesAt_iterate (hF : HasLaurentSeriesAt f F x) (k : ℕ) :
    HasLaurentSeriesAt (deriv^[k] f) ((LaurentSeries.derivative ℂ)^[k] F) x := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hasLaurentSeriesAt_deriv ih

end ComplementaryLemmas.Laurent

end
