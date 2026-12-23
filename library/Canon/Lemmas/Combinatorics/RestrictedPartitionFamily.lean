import Canon.Lemmas.Combinatorics.PartitionBoxSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Pigeonhole

/-!
# Many partitions of one size into a fixed number of bounded parts

For every `c < π √(2/3)` and every large `n` there is a splitting `2 * b + S + k = n`, with `S`
even, for which more than `exp (c √n)` multisets of `k` numbers between `2` and `b` have sum `S`.
The constant is the one of the Hardy–Ramanujan asymptotics; only an elementary large deviation
estimate for `PartitionBox.weight` is used.
-/

open Real Finset Filter Topology

namespace PartitionBox

variable {a : ℕ}

/-- Chernoff's bound: for `s < t`, the part of the sum of `exp (-t * weight)` on which
`s * weight ≥ s * M` is at most `exp (π² / 6 / (t - s) - s * M)`. -/
theorem sum_tail_le (ha : 1 ≤ a) (K R : ℕ) {s t : ℝ} (hst : s < t) (M : ℝ) :
    ∑ f : ↥(Finset.Icc a K) → Fin (R + 1) with s * M ≤ s * weight f, exp (-(t * weight f)) ≤
      exp (π ^ 2 / 6 / (t - s) - s * M) := by
  rw [sub_eq_add_neg _ (s * M), exp_add, mul_comm (exp _)]
  calc ∑ f : ↥(Finset.Icc a K) → Fin (R + 1) with s * M ≤ s * weight f, exp (-(t * weight f))
      ≤ ∑ f : ↥(Finset.Icc a K) → Fin (R + 1) with s * M ≤ s * weight f,
          exp (-(s * M)) * exp (-((t - s) * weight f)) := by
        refine Finset.sum_le_sum fun f hf => ?_
        rw [← exp_add]
        exact exp_le_exp.2 (by linarith [(Finset.mem_filter.1 hf).2])
    _ ≤ exp (-(s * M)) *
          ∑ f : ↥(Finset.Icc a K) → Fin (R + 1), exp (-((t - s) * weight f)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) fun f _ _ => (exp_pos _).le) (exp_pos _).le
    _ ≤ _ := by
        gcongr
        exact sum_exp_neg_weight_le ha K R (sub_pos.2 hst)

/-- If both tails of the sum of `exp (-t * weight)` are at most a quarter of it, the weights up to
`M` number at least `exp (t * M₀) * Z / 2`, for `Z` the whole sum. -/
theorem half_le_card_mul (a K R : ℕ) {t : ℝ} (ht : 0 ≤ t) (M₀ M : ℝ)
    (hup : ∑ f : ↥(Finset.Icc a K) → Fin (R + 1) with M < weight f, exp (-(t * weight f)) ≤
      (∑ f : ↥(Finset.Icc a K) → Fin (R + 1), exp (-(t * weight f))) / 4)
    (hlow : ∑ f : ↥(Finset.Icc a K) → Fin (R + 1) with (weight f : ℕ) < M₀,
        exp (-(t * weight f)) ≤
      (∑ f : ↥(Finset.Icc a K) → Fin (R + 1), exp (-(t * weight f))) / 4) :
    exp (t * M₀) * (∑ f : ↥(Finset.Icc a K) → Fin (R + 1), exp (-(t * weight f))) / 2 ≤
      ((Finset.univ : Finset (↥(Finset.Icc a K) → Fin (R + 1))).filter
        fun f => ((weight f : ℕ) : ℝ) ≤ M).card := by
  set F := fun f : ↥(Finset.Icc a K) → Fin (R + 1) => exp (-(t * weight f))
  set G : Finset (↥(Finset.Icc a K) → Fin (R + 1)) := {f | ((weight f : ℕ) : ℝ) ≤ M}
  have hpt : ∀ f ∈ (Finset.univ : Finset (↥(Finset.Icc a K) → Fin (R + 1))), F f ≤
      (if M < weight f then F f else 0) + (if (weight f : ℕ) < M₀ then F f else 0) +
        if (weight f : ℕ) ≤ M then exp (-(t * M₀)) else 0 := fun f _ => by
    have : 0 ≤ F f := (exp_pos _).le
    have := (exp_pos (-(t * M₀))).le
    have hle : M₀ ≤ weight f → F f ≤ exp (-(t * M₀)) := fun h =>
      exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h ht))
    split_ifs with h1 h2 h3 h2 h3 <;>
      first | linarith | linarith [hle (by linarith)]
  have h := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at h
  have h2 : (∑ f, F f) / 2 ≤ G.card * exp (-(t * M₀)) := by linarith
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at h2
  linarith

/-- The parameter of the estimate exists: as `ρ → 0⁺` the exponent tends to `π √(2/3)`. -/
theorem exists_slope {c : ℝ} (hc : c < π * √(2 / 3)) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 / 2 ∧
    c < 2 * (1 - ρ) * (√(π ^ 2 / 6) * √((1 - ρ) / (1 + ρ))) := by
  have h0 : 2 * (1 - (0 : ℝ)) * (√(π ^ 2 / 6) * √((1 - 0) / (1 + 0))) = π * √(2 / 3) := by
    rw [sub_zero, add_zero, div_one, sqrt_one, mul_one, mul_one,
      show π ^ 2 / 6 = (π / 2) ^ 2 * (2 / 3) by ring, sqrt_mul (by positivity),
      sqrt_sq (by positivity)]
    ring
  have hcont : ContinuousAt
      (fun ρ : ℝ => 2 * (1 - ρ) * (√(π ^ 2 / 6) * √((1 - ρ) / (1 + ρ)))) 0 := by
    fun_prop (disch := norm_num)
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), c < 2 * (1 - ρ) * (√(π ^ 2 / 6) * √((1 - ρ) / (1 + ρ))) :=
    nhdsWithin_le_nhds (hcont.eventually (lt_mem_nhds (hc.trans_eq h0.symm)))
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ < 1 / 2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  exact ((eventually_mem_nhdsWithin.and (h2.and h1))).exists

/-- A partial sum of `∑ 1 / k²`, damped by `1 - exp (-Q)`, comes arbitrarily close to `π² / 6`. -/
theorem exists_partial_sum {e : ℝ} (he : e < π ^ 2 / 6) :
    ∃ Q : ℕ, e < (∑ k ∈ Finset.Icc 1 Q, 1 / (k : ℝ) ^ 2) * (1 - exp (-Q)) := by
  have h1 : Tendsto (fun Q : ℕ => ∑ k ∈ Finset.Icc 1 Q, 1 / (k : ℝ) ^ 2) atTop
      (𝓝 (π ^ 2 / 6)) := by
    refine (hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun Q => ?_
    simp only [Function.comp_apply]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos Q)]
    simp [← Finset.Ico_add_one_right_eq_Icc]
  have h2 : Tendsto (fun Q : ℕ => 1 - exp (-(Q : ℝ))) atTop (𝓝 1) := by
    simpa using
      (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_sub (1 : ℝ)
  have h3 := h1.mul h2
  rw [mul_one] at h3
  exact (h3.eventually (lt_mem_nhds he)).exists

/-- For `c < π √(2/3)` there is `θ < 1` such that, for large `n`, more than `exp (c √n)`
multiplicity functions on parts between `a` and `O(√n)` have weight at most `θ n`. -/
theorem eventually_exp_lt_card_weight_le {c : ℝ} (hc : c < π * √(2 / 3)) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ a : ℕ, 1 ≤ a →
      ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∃ K : ℕ, (K : ℝ) ≤ B * √n ∧
      exp (c * √n) < ((Finset.univ : Finset (↥(Finset.Icc a K) → Fin (n + 1))).filter
        fun f => ((weight f : ℕ) : ℝ) ≤ θ * n).card := by
  obtain ⟨ρ, hρ0, hρ1, hρc⟩ := exists_slope hc
  set A : ℝ := π ^ 2 / 6 with hA
  have hA0 : 0 < A := by positivity
  set θ := 1 - ρ with hθ
  have hθ0 : 0 < θ := by linarith
  set φ := θ * (1 - ρ) / (1 + ρ) with hφ
  set η := ρ / 2 with hη
  set a₀ := √(A * (1 + ρ) / θ) with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  have ha₀2 : a₀ ^ 2 * θ = A * (1 + ρ) := by
    rw [ha₀, sq_sqrt (by positivity)]; field_simp
  set u := A / a₀ with hu
  have hu0 : 0 < u := by positivity
  have huθ : a₀ * θ = (1 + ρ) * u := by
    rw [hu]; field_simp; linear_combination ha₀2
  have huφ : a₀ * φ = (1 - ρ) * u := by
    rw [hφ, mul_div_assoc', ← mul_assoc, huθ]; field_simp
  have huc : c < 2 * (1 - ρ) * u := by
    suffices h : u = √A * √((1 - ρ) / (1 + ρ)) by rwa [h]
    rw [← sqrt_mul hA0.le, eq_comm, sqrt_eq_iff_eq_sq (by positivity) (by positivity), hu, div_pow,
      ha₀, sq_sqrt (by positivity), hθ]
    field_simp
  -- the two tails lose a fixed multiple of `√n`
  obtain ⟨γ, hγ0, hγρ, hγ1, hγ2⟩ : ∃ γ : ℝ, 0 < γ ∧ γ ≤ ρ ∧
      1 / (1 - η) - η * (1 + ρ) ≤ 1 - 2 * γ ∧ 1 / (1 + η) + η * (1 - ρ) ≤ 1 - 2 * γ := by
    refine ⟨ρ ^ 2 / 32, by positivity, by nlinarith, ?_, ?_⟩
    · rw [sub_le_iff_le_add, div_le_iff₀ (by linarith), hη]
      nlinarith [mul_nonneg (sq_nonneg ρ) (show (0 : ℝ) ≤ 1 / 2 - ρ by linarith),
        pow_pos hρ0 3, pow_pos hρ0 2]
    · rw [← le_sub_iff_add_le, div_le_iff₀ (by linarith), hη]
      nlinarith [mul_nonneg (sq_nonneg ρ) (show (0 : ℝ) ≤ 1 / 2 - ρ by linarith),
        pow_pos hρ0 3, pow_pos hρ0 2]
  refine ⟨θ, by linarith, fun a ha => ?_⟩
  obtain ⟨Q, hQ⟩ := exists_partial_sum (e := (1 - γ / 2) * A) (by rw [← hA]; nlinarith)
  refine ⟨Q / a₀ + a, ?_⟩
  -- what is needed of `√n`
  have he1 : Tendsto (fun x : ℝ => x * exp (-(a₀ * x))) atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop ha₀0)).const_mul a₀⁻¹
    rw [mul_zero] at h
    refine h.congr fun x => ?_
    simp only [Function.comp_apply, id, pow_one]
    field_simp
  have hev : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ a * Q + 1 ≤ γ / 2 * u * x ∧ log 4 ≤ γ * u * x ∧
      log 2 < (2 * (1 - ρ) * u - c) * x ∧
      2 * (Q / a₀ + a + 1) * (x * exp (-(a₀ * x))) ≤ 1 / 2 := by
    refine (eventually_ge_atTop 1).and <| ((tendsto_id.const_mul_atTop ?_).eventually_ge_atTop
      _).and <| ((tendsto_id.const_mul_atTop ?_).eventually_ge_atTop _).and <|
        ((tendsto_id.const_mul_atTop ?_).eventually_gt_atTop _).and ?_
    · positivity
    · positivity
    · linarith
    · have := he1.const_mul (2 * (Q / a₀ + a + 1))
      rw [mul_zero] at this
      exact this.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [(tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually hev]
    with n ⟨hx1, hx2, hx3, hx4, hx5⟩
  simp only [Function.comp_apply] at hx1 hx2 hx3 hx4 hx5
  set x := √(n : ℝ) with hx
  have hn : (n : ℝ) = x ^ 2 := (sq_sqrt n.cast_nonneg).symm
  have hx0 : 0 < x := by linarith
  set t := a₀ / x with ht
  have ht0 : 0 < t := by positivity
  set K := ⌊Q / t⌋₊ + a with hK
  have hAt : A / t = u * x := by rw [ht, hu]; field_simp
  have hQt : (Q : ℝ) / t = Q / a₀ * x := by rw [ht]; field_simp
  have hKb : (K : ℝ) ≤ (Q / a₀ + a) * x := by
    have h1 : (⌊(Q : ℝ) / t⌋₊ : ℝ) ≤ Q / t := Nat.floor_le (by positivity)
    have h2 : (a : ℝ) ≤ a * x := le_mul_of_one_le_right a.cast_nonneg hx1
    rw [hK, Nat.cast_add]
    linarith
  refine ⟨K, hKb, ?_⟩
  have hKt : (Q : ℝ) ≤ t * (K + 1) := by
    have h1 := Nat.lt_floor_add_one ((Q : ℝ) / t)
    rw [div_lt_iff₀ ht0] at h1
    have h2 : (0 : ℝ) ≤ a * t := by positivity
    rw [hK, Nat.cast_add]
    linarith
  have htn : ∀ r : ℝ, t * (r * n) = a₀ * r * x := fun r => by rw [ht, hn]; field_simp
  have hexp : exp (-(t * (n + 1))) ≤ exp (-(a₀ * x)) :=
    exp_le_exp.2 (by linarith [htn 1])
  have hsmall : 2 * ((K : ℝ) + 1) * exp (-(a₀ * x)) ≤ 1 / 2 := by
    refine le_trans ?_ hx5
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    linarith
  have hK1 : (1 : ℝ) ≤ K + 1 := by linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
  have hhalf : exp (-(t * (n + 1))) ≤ 1 / 2 := by
    linarith [mul_le_mul_of_nonneg_right hK1 (exp_pos (-(a₀ * x))).le, exp_pos (-(a₀ * x))]
  set Z := ∑ f : ↥(Finset.Icc a K) → Fin (n + 1), exp (-(t * weight f)) with hZ
  have hZlo : exp ((1 - γ) * (u * x)) ≤ Z := by
    refine le_trans (exp_le_exp.2 ?_)
      (le_log_sum_exp_neg_weight ha (by omega) Q ht0 hKt hhalf)
    have h1 : (1 - γ / 2) * A / t ≤
        (∑ k ∈ Finset.Icc 1 Q, 1 / (k : ℝ) ^ 2) * (1 - exp (-Q)) / t := by gcongr
    rw [mul_div_assoc, hAt] at h1
    have h3 : 2 * ((K : ℝ) + 1) * exp (-(t * (n + 1))) ≤
        2 * ((K : ℝ) + 1) * exp (-(a₀ * x)) := by gcongr
    linarith
  have hquarter : exp ((1 - 2 * γ) * (u * x)) ≤ Z / 4 := by
    rw [le_div_iff₀ (by norm_num)]
    refine le_trans ?_ hZlo
    rw [← exp_log (show (0 : ℝ) < 4 by norm_num), ← exp_add]
    exact exp_le_exp.2 (by linarith)
  have hux : 0 ≤ u * x := by positivity
  -- both tails, by Chernoff's bound with `s = ± η t`
  have htail : ∀ s r : ℝ, s < t → A / (t - s) - s * (r * n) ≤ (1 - 2 * γ) * (u * x) →
      ∑ f : ↥(Finset.Icc a K) → Fin (n + 1) with s * (r * n) ≤ s * weight f,
        exp (-(t * weight f)) ≤ Z / 4 := fun s r hs h =>
    ((sum_tail_le ha K n hs _).trans (exp_le_exp.2 h)).trans hquarter
  have hup : ∑ f : ↥(Finset.Icc a K) → Fin (n + 1) with θ * n < weight f,
      exp (-(t * weight f)) ≤ Z / 4 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun f hf => ?_)
      fun f _ _ => (exp_pos _).le) (htail (η * t) θ ?_ ?_)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ f,
        mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hf).2.le (by positivity)⟩
    · exact mul_lt_of_lt_one_left ht0 (by linarith)
    · rw [← one_sub_mul, div_mul_eq_div_div_swap, hAt, mul_assoc, htn, huθ]
      refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hγ1 hux)
  have hlow : ∑ f : ↥(Finset.Icc a K) → Fin (n + 1) with (weight f : ℕ) < φ * n,
      exp (-(t * weight f)) ≤ Z / 4 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun f hf => ?_)
      fun f _ _ => (exp_pos _).le) (htail (-(η * t)) φ ?_ ?_)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ f,
        mul_le_mul_of_nonpos_left (Finset.mem_filter.1 hf).2.le (by
          rw [neg_nonpos]; positivity)⟩
    · linarith [mul_pos (show 0 < η by linarith) ht0]
    · rw [sub_neg_eq_add, ← one_add_mul, div_mul_eq_div_div_swap, hAt, neg_mul, sub_neg_eq_add,
        mul_assoc, htn, huφ]
      refine le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hγ2 hux)
  have hfin := half_le_card_mul a K n ht0.le (φ * n) (θ * n) hup hlow
  rw [htn, huφ] at hfin
  refine lt_of_lt_of_le ?_ hfin
  calc exp (c * x) < exp (2 * (1 - ρ) * (u * x) - log 2) := exp_lt_exp.2 (by linarith)
    _ = exp ((1 - ρ) * u * x) * exp ((1 - ρ) * (u * x)) / 2 := by
        rw [exp_sub, exp_log two_pos, ← exp_add]; ring_nf
    _ ≤ exp ((1 - ρ) * u * x) * exp ((1 - γ) * (u * x)) / 2 := by gcongr
    _ ≤ exp ((1 - ρ) * u * x) * Z / 2 := by gcongr

/-- For `c < π √(2/3)`, a shift `d` and large `n`: some `b`, `k ≥ 1`, `S` with
`2 * b + S + k + d = n`, `k < 2 * b` and `S` even have more than `exp (c √n)` multisets of `k`
numbers in `[2, b]` with sum `S`. -/
theorem exists_multiset_family {c : ℝ} (hc : c < π * √(2 / 3)) (d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ b k S : ℕ, ∃ F : Finset (Multiset ℕ),
      2 * b + S + k + d = n ∧ Even S ∧ 0 < k ∧ k < 2 * b ∧
        (∀ s ∈ F, s.card = k ∧ s.sum = S ∧ ∀ r ∈ s, 2 ≤ r ∧ r ≤ b) ∧ exp (c * √n) < F.card := by
  obtain ⟨c', hcc', hc'⟩ := exists_between hc
  obtain ⟨θ, hθ, hθa⟩ := eventually_exp_lt_card_weight_le hc'
  set a := ⌈2 / (1 - θ)⌉₊ + 3 with ha
  obtain ⟨B, hB⟩ := hθa a (by omega)
  have haθ : 2 ≤ (a : ℝ) * (1 - θ) := by
    have := (div_le_iff₀ (sub_pos.2 hθ)).1 (Nat.le_ceil (2 / (1 - θ)))
    rw [ha]; push_cast; linarith [sub_pos.2 hθ]
  have hs : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hd : 0 < c' - c := sub_pos.2 hcc'
  have hev : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ 4 * |B| + 2 * d + 80 ≤ (1 - θ) * x ∧
      4 / (c' - c) ^ 4 ≤ exp ((c' - c) * x) / ((c' - c) * x) ^ 4 :=
    (eventually_ge_atTop 1).and <|
      ((tendsto_id.const_mul_atTop (sub_pos.2 hθ)).eventually_ge_atTop _).and
        (((tendsto_exp_div_pow_atTop 4).comp
          (tendsto_id.const_mul_atTop hd)).eventually_ge_atTop _)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hs.eventually hev).and hB)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨hx1, hx2, hx3⟩, K, hK, hcard⟩ := hN n hn
  set x := √(n : ℝ) with hx
  have hnx : (n : ℝ) = x ^ 2 := (sq_sqrt n.cast_nonneg).symm
  set G : Finset (↥(Finset.Icc a K) → Fin (n + 1)) :=
    {f | ((weight f : ℕ) : ℝ) ≤ θ * n} with hG
  -- multisets of the decreased parts
  let Φ : (↥(Finset.Icc a K) → Fin (n + 1)) → Multiset ℕ := fun f =>
    ∑ j : ↥(Finset.Icc a K), Multiset.replicate (f j) ((j : ℕ) - 1)
  have hΦ : Function.Injective Φ := fun f g h => funext fun i => Fin.ext <| by
    have key : ∀ f : ↥(Finset.Icc a K) → Fin (n + 1),
        (Φ f).count ((i : ℕ) - 1) = (f i : ℕ) := fun f => by
      simp only [Φ, Multiset.count_sum', Multiset.count_replicate]
      rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun e => hj (Subtype.ext ?_))
        (fun h => absurd (Finset.mem_univ i) h), if_pos rfl]
      have h1 := (Finset.mem_Icc.1 i.2).1
      have h2 := (Finset.mem_Icc.1 j.2).1
      omega
    rw [← key f, ← key g, h]
  have hstat : ∀ f, (Φ f).sum + (Φ f).card = weight f := fun f => by
    simp only [Φ, weight, Multiset.sum_sum, Multiset.card_sum, Multiset.sum_replicate,
      Multiset.card_replicate, smul_eq_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le
      (le_trans (by omega) (Finset.mem_Icc.1 j.2).1 : 1 ≤ (j : ℕ))
    rw [hi, Nat.add_sub_cancel_left]; ring
  have hmem : ∀ f, ∀ r ∈ Φ f, 2 ≤ r ∧ r ≤ K := fun f r hr => by
    obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 hr
    have := Finset.mem_Icc.1 j.2
    rw [Multiset.eq_of_mem_replicate hj]
    omega
  have hfew : ∀ f, a * (Φ f).card ≤ weight f := fun f => by
    simp only [Φ, weight, Multiset.card_sum, Multiset.card_replicate, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (Finset.mem_Icc.1 j.2).1
  have hwn : ∀ f ∈ G, weight f ≤ n := fun f hf => by
    have h := (Finset.mem_filter.1 hf).2
    exact_mod_cast h.trans (by nlinarith : θ * (n : ℝ) ≤ n)
  -- the most frequent sum and cardinality
  set key : (↥(Finset.Icc a K) → Fin (n + 1)) → ℕ × ℕ := fun f => ((Φ f).sum, (Φ f).card)
  set m := ⌊exp (c * x)⌋₊ with hm
  have hmaps : ∀ f ∈ G, key f ∈ range (n + 1) ×ˢ range (n + 1) := fun f hf => by
    have := hwn f hf
    have := hstat f
    simp only [key, Finset.mem_product, Finset.mem_range]
    omega
  have hbig : (range (n + 1) ×ˢ range (n + 1)).card * m < G.card := by
    rw [Finset.card_product, Finset.card_range, ← Nat.cast_lt (α := ℝ)]
    refine lt_of_le_of_lt ?_ hcard
    have h1 : 4 * x ^ 4 ≤ exp ((c' - c) * x) := by
      rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity)] at hx3
      refine le_of_mul_le_mul_right ?_ (pow_pos hd 4)
      linarith
    push_cast
    calc ((n : ℝ) + 1) * ((n : ℝ) + 1) * m ≤ exp ((c' - c) * x) * exp (c * x) := by
          refine mul_le_mul (le_trans ?_ h1) (Nat.floor_le (exp_pos _).le) m.cast_nonneg
            (exp_pos _).le
          rw [hnx]; nlinarith [one_le_pow₀ hx1 (n := 2)]
      _ = exp (c' * x) := by rw [← exp_add]; ring_nf
  obtain ⟨⟨S₀, k₀⟩, -, hfib⟩ :=
    Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hbig
  set H := {f ∈ G | key f = (S₀, k₀)} with hH
  obtain ⟨f₀, hf₀⟩ := Finset.card_pos.1 (Nat.zero_le _ |>.trans_lt hfib)
  have hw₀ : S₀ + k₀ = weight f₀ ∧ ((weight f₀ : ℕ) : ℝ) ≤ θ * n ∧
      a * k₀ ≤ weight f₀ := by
    obtain ⟨hg, hk⟩ := Finset.mem_filter.1 hf₀
    simp only [key, Prod.mk.injEq] at hk
    exact ⟨by rw [← hstat f₀, hk.1, hk.2], (Finset.mem_filter.1 hg).2, hk.2 ▸ hfew f₀⟩
  -- padding fixes both parities
  obtain ⟨P, hP, hPS, hPk, hPw, hP0⟩ : ∃ P : Multiset ℕ, (∀ r ∈ P, 2 ≤ r ∧ r ≤ 3) ∧
      (S₀ + P.sum) % 2 = 0 ∧ (n + d + k₀ + P.card) % 2 = 0 ∧ P.sum + P.card ≤ 14 ∧ 0 < P.card := by
    refine ⟨Multiset.replicate (S₀ % 2) 3 +
      Multiset.replicate (2 - (n + d + k₀ + S₀ % 2) % 2) 2, fun r hr => ?_, ?_⟩
    · rcases Multiset.mem_add.1 hr with h | h <;> rw [Multiset.eq_of_mem_replicate h] <;> simp
    · simp only [Multiset.sum_add, Multiset.card_add, Multiset.sum_replicate,
        Multiset.card_replicate, smul_eq_mul]
      omega
  set S := S₀ + P.sum with hS
  set k := k₀ + P.card with hk
  have hSk : 2 * (K + 3) + (S + k + d) + k + 1 ≤ n := by
    have h2 : ((S + k : ℕ) : ℝ) ≤ ((weight f₀ + 14 : ℕ) : ℝ) :=
      Nat.cast_le.2 (by omega)
    push_cast at h2
    have h3 : (K : ℝ) ≤ |B| * x :=
      hK.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith))
    have h4 : (4 * |B| + 2 * d + 80) * x ≤ (1 - θ) * n := by
      rw [hnx, sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hx2 (by linarith)
    have h5 : 2 * (k₀ : ℝ) ≤ (1 - θ) * n := by
      have h6 : (a : ℝ) * k₀ ≤ n := by
        exact_mod_cast hw₀.2.2.trans (hwn f₀ (Finset.mem_filter.1 hf₀).1)
      calc 2 * (k₀ : ℝ) ≤ a * (1 - θ) * k₀ :=
            mul_le_mul_of_nonneg_right haθ k₀.cast_nonneg
        _ ≤ _ := by
            rw [mul_comm (a : ℝ), mul_assoc]
            exact mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 hθ.le)
    have h7 : ((k : ℕ) : ℝ) ≤ k₀ + 14 := by exact_mod_cast (by omega : k ≤ k₀ + 14)
    have h8 : (d : ℝ) ≤ d * x := le_mul_of_one_le_right d.cast_nonneg hx1
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    linarith [hw₀.2.1]
  obtain ⟨b, hb⟩ : Even (n - (S + k + d)) := Nat.even_iff.2 (by omega)
  refine ⟨b, k, S, H.image fun f => Φ f + P, by omega, Nat.even_iff.2 hPS, by omega, by omega,
    fun s hs => ?_, ?_⟩
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨-, hfk⟩ := Finset.mem_filter.1 hf
    simp only [key, Prod.mk.injEq] at hfk
    refine ⟨by rw [Multiset.card_add, hfk.2], by rw [Multiset.sum_add, hfk.1], fun r hr => ?_⟩
    rcases Multiset.mem_add.1 hr with h | h
    · have := hmem f r h; omega
    · have := hP r h; omega
  · rw [Finset.card_image_of_injective _ fun f g h => hΦ (add_right_cancel h)]
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hfib)

/-- For `c < π √(2/3)`, a shift `d` and large `n`: some `b`, `k < 2 * b` and even `M` with
`2 * b + M + k + d = n` have more than `exp (c √n)` partitions of `M` into `k` parts, none above
`b`. -/
theorem exists_many_partitions {c : ℝ} (hc : c < π * √(2 / 3)) (d : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ b k M : ℕ, 2 * b + M + k + d = n ∧ k < 2 * b ∧ Even M ∧
      exp (c * √n) < ((Finset.univ : Finset (Nat.Partition M)).filter
        fun p => p.parts.card = k ∧ ∀ i ∈ p.parts, i ≤ b).card := by
  obtain ⟨N, hN⟩ := exists_multiset_family hc d
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨b, k, S, F, hn, hS, -, hk, hF, hcard⟩ := hN n hn
  refine ⟨b, k, S, hn, hk, hS, hcard.trans_le (Nat.cast_le.2 ?_)⟩
  rw [← Finset.card_image_of_injective _ (fun p q : Nat.Partition S => Nat.Partition.ext)]
  refine Finset.card_le_card fun s hs => ?_
  obtain ⟨h1, h2, h3⟩ := hF s hs
  exact Finset.mem_image.2 ⟨⟨s, fun hi => lt_of_lt_of_le two_pos (h3 _ hi).1, h2⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, fun i hi => (h3 i hi).2⟩, rfl⟩

end PartitionBox
