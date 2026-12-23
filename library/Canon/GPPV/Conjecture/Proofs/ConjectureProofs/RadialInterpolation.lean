import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.BoundedSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Integer power series with prescribed radial limits

There is a power series with integer coefficients, convergent on the unit disc, whose radial
limits at the points `exp (2 π i / k)`, `k ≥ 2`, are prescribed numbers, real at `k = 2`.

The series is a sum of corrections `q ^ N * P_k(q) ^ 2 * (G_x (q ^ k) + q * G_y (q ^ k))`, where
`P_k = ∏ (1 - X ^ j)` over `1 ≤ j < k` and `G_x` has bounded integer coefficients, radial limits
at every root of unity and the limit `x` at `1`.

## Main statements

* `ConjectureProofs.GPPV.exists_intSeries_tendsto_radial`: the interpolation theorem.
-/

open Filter Finset
open scoped Topology Nat

noncomputable section

namespace ConjectureProofs.GPPV

/-- The point `exp (2 π i / k)`. -/
def root (k : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / k)

/-- It is a primitive root. -/
theorem isPrimitiveRoot_root {k : ℕ} (hk : k ≠ 0) : IsPrimitiveRoot (root k) k :=
  Complex.isPrimitiveRoot_exp k hk

/-- The product of the `1 - X ^ j`, `1 ≤ j < k`, which vanishes at the earlier points. -/
def killer (k : ℕ) : Polynomial ℤ := ∏ j ∈ Ico 1 k, (1 - Polynomial.X ^ j)

/-- The killer vanishes to first order at the earlier points. -/
theorem exists_norm_killer_le {j k : ℕ} (hj : 0 < j) (hjk : j < k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖Polynomial.aeval ((r : ℂ) * root j) (killer k)‖ ≤ D * (1 - r) := by
  refine ⟨(2 : ℝ) ^ ((Ico 1 k).erase j).card * j, by positivity, fun r ⟨h0, h1⟩ => ?_⟩
  have hn : ‖(r : ℂ) * root j‖ = r := by
    rw [norm_mul, (isPrimitiveRoot_root hj.ne').norm'_eq_one hj.ne', mul_one, Complex.norm_real,
      Real.norm_of_nonneg h0]
  rw [killer, map_prod, norm_prod, ← mul_prod_erase _ _ (mem_Ico.2 ⟨hj, hjk⟩)]
  rw [mul_comm, mul_assoc]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
  · rw [← prod_const]
    refine prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
    rw [map_sub, map_one, map_pow, Polynomial.aeval_X]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow, hn]
    linarith [pow_le_one₀ (n := i) h0 h1]
  · rw [map_sub, map_one, map_pow, Polynomial.aeval_X, mul_pow,
      (isPrimitiveRoot_root hj.ne').pow_eq_one, mul_one, ← Complex.ofReal_pow,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (pow_le_one₀ h0 h1)), ← geom_sum_mul_neg]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 h1)
    exact (sum_le_sum fun i _ => pow_le_one₀ (n := i) h0 h1).trans (by simp)

/-- The killer does not vanish at its own point. -/
theorem killer_root_ne_zero (k : ℕ) : Polynomial.aeval (root k) (killer k) ≠ 0 := by
  rw [killer, map_prod, prod_ne_zero_iff]
  intro i hi
  obtain ⟨h1, h2⟩ := mem_Ico.1 hi
  rw [map_sub, map_one, map_pow, Polynomial.aeval_X, sub_ne_zero]
  exact fun h => (isPrimitiveRoot_root (by omega)).pow_ne_one_of_pos_of_lt (by omega) h2 h.symm

/-- The elementary bound `(N + 1) * r ^ N * (1 - r) ≤ 1`. -/
theorem succ_mul_pow_mul_one_sub_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (N : ℕ) :
    ((N : ℝ) + 1) * (r ^ N * (1 - r)) ≤ 1 := by
  have h : ((N : ℝ) + 1) * r ^ N ≤ ∑ i ∈ range (N + 1), r ^ i := by
    refine le_trans ?_ (card_nsmul_le_sum (range (N + 1)) _ (r ^ N) fun i hi =>
      pow_le_pow_of_le_one h0 h1 (Nat.lt_succ_iff.1 (mem_range.1 hi)))
    simp
  calc ((N : ℝ) + 1) * (r ^ N * (1 - r)) = ((N : ℝ) + 1) * r ^ N * (1 - r) := by ring
    _ ≤ (∑ i ∈ range (N + 1), r ^ i) * (1 - r) :=
      mul_le_mul_of_nonneg_right h (sub_nonneg.2 h1)
    _ ≤ 1 := by rw [geom_sum_mul_neg]; linarith [pow_nonneg h0 (N + 1)]

/-- A correction at `exp (2 π i / k)`: an integer series `b` and a shift `N`, with radial limits
at all the points, `w` at the `k`-th, and `0` and uniformly small on the earlier radii. -/
theorem exists_correction {k : ℕ} (hk : 2 ≤ k) (w : ℂ) (hw : k = 2 → w.im = 0) :
    ∃ (b : ℕ → ℤ) (N : ℕ) (L : ℕ → ℂ),
      k ≤ N ∧ (∀ n, (b n).natAbs ≤ N) ∧ L k = w ∧ (∀ j, 2 ≤ j → j < k → L j = 0) ∧
      (∀ j, 2 ≤ j → HasRadialLimit (fun q => q ^ N * ∑' n, (b n : ℂ) * q ^ n) (root j) (L j)) ∧
      ∀ j, 2 ≤ j → j < k → ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        ‖((r : ℂ) * root j) ^ N * ∑' n, (b n : ℂ) * ((r : ℂ) * root j) ^ n‖ ≤ (1 / 2) ^ k := by
  set ζ := root k with hζdef
  set P : ℂ → ℂ := fun q => Polynomial.aeval q (killer k) with hPdef
  set w' : ℂ := w / P ζ ^ 2 with hw'
  have him : ζ.im = 0 → w'.im = 0 := by
    intro h
    rcases eq_or_lt_of_le hk with rfl | hk3
    · have hr : ζ = -1 := by
        rw [hζdef, root, show (2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ)) =
          Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
      have : P ζ ^ 2 = ((4 : ℝ) : ℂ) := by
        rw [hPdef, hr]; norm_num [killer]
      rw [hw', this, Complex.div_ofReal_im, hw rfl, zero_div]
    · exfalso
      rw [hζdef, root, show (2 * (Real.pi : ℂ) * Complex.I / (k : ℂ)) =
        ((2 * Real.pi / k : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_im] at h
      refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne' h
      rw [div_lt_iff₀ (by positivity)]
      have : (2 : ℝ) < k := by exact_mod_cast hk3
      nlinarith [Real.pi_pos]
  set y : ℝ := w'.im / ζ.im with hy
  set x : ℝ := w'.re - y * ζ.re with hx
  have hxy : (x : ℂ) + ζ * (y : ℂ) = w' := by
    apply Complex.ext
    · simp [hx]; ring
    · rcases eq_or_ne ζ.im 0 with h | h
      · simp [h, him h]
      · simp [hy]; field_simp
  obtain ⟨G, hG, hGlim, hG1⟩ := exists_series_tendsto_one x
  obtain ⟨G', hG', hG'lim, hG'1⟩ := exists_series_tendsto_one y
  set H : ℂ → ℂ := fun q => G (q ^ k) + q * G' (q ^ k) with hHdef
  have hH : IsBoundedSeries H := (hG.comp_pow (by omega)).add (hG'.comp_pow (by omega)).var_mul
  have hf : IsBoundedSeries fun q => P q * (P q * H q) :=
    (hH.poly_mul (killer k)).poly_mul (killer k)
  obtain ⟨b, B, hB, hb⟩ := hf
  have key : ∀ {f : ℂ → ℂ} {z L : ℂ}, HasRadialLimit f (z ^ k) L →
      HasRadialLimit (fun q => f (q ^ k)) z L := by
    intro f z L h
    have hp : Tendsto (fun r : ℝ => r ^ k) (𝓝[<] 1) (𝓝[<] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨Tendsto.mono_left
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r ⟨h0, h1⟩
      exact pow_lt_one₀ h0.le h1 (by omega)
    refine (h.comp hp).congr fun r => ?_
    simp [Function.comp_apply, mul_pow]
  have hHlim : ∀ z : ℂ, ∀ j, 0 < j → z ^ j = 1 → ∀ A A', HasRadialLimit G (z ^ k) A →
      HasRadialLimit G' (z ^ k) A' → HasRadialLimit H z (A + z * A') := by
    intro z j _ _ A A' h h'
    have hz : Tendsto (fun r : ℝ => (r : ℂ) * z) (𝓝[<] 1) (𝓝 z) :=
      Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds
    exact (key h).add (hz.mul (key h'))
  have hex : ∀ j, 2 ≤ j → ∃ A, HasRadialLimit H (root j) A := by
    intro j hj
    have h1 : (root j ^ k) ^ j = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, (isPrimitiveRoot_root (by omega)).pow_eq_one, one_pow]
    obtain ⟨A, hA⟩ := hGlim _ j (by omega) h1
    obtain ⟨A', hA'⟩ := hG'lim _ j (by omega) h1
    exact ⟨_, hHlim _ j (by omega) (isPrimitiveRoot_root (by omega)).pow_eq_one A A' hA hA'⟩
  choose! A hA using hex
  have hAk : HasRadialLimit H ζ w' := by
    have hζk : ζ ^ k = 1 := (isPrimitiveRoot_root (by omega)).pow_eq_one
    rw [← hxy]
    exact hHlim ζ k (by omega) hζk _ _ (by rwa [hζk]) (by rwa [hζk])
  have hAk' : A k = w' := tendsto_nhds_unique (hA k hk) hAk
  -- the earlier radii
  have hsmall : ∀ j, 2 ≤ j → j < k → ∃ K : ℝ, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ‖∑' n, (b n : ℂ) * ((r : ℂ) * root j) ^ n‖ ≤ K * (1 - r) := by
    intro j hj hjk
    obtain ⟨D, hD0, hD⟩ := exists_norm_killer_le (by omega : 0 < j) hjk
    obtain ⟨C, hC0, hC⟩ := hH.exists_norm_le
    refine ⟨D * D * C, fun r ⟨h0, h1⟩ => ?_⟩
    have hn : ‖(r : ℂ) * root j‖ = r := by
      rw [norm_mul, (isPrimitiveRoot_root (by omega : j ≠ 0)).norm'_eq_one (by omega), mul_one,
        Complex.norm_real, Real.norm_of_nonneg h0.le]
    have hq : ‖(r : ℂ) * root j‖ < 1 := by rwa [hn]
    rw [(hb _ hq).tsum_eq, norm_mul, norm_mul]
    have hp := hD r ⟨h0.le, h1.le⟩
    have hh := hC _ hq
    rw [hn] at hh
    have hs : 0 < 1 - r := by linarith
    calc _ ≤ D * (1 - r) * (D * (1 - r) * (C / (1 - r))) :=
          mul_le_mul hp (mul_le_mul hp hh (norm_nonneg _) (by positivity))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
      _ = _ := by field_simp
  choose! K hK using hsmall
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((∑ j ∈ range k, |K j|) * 2 ^ k)
  set N := k * (M₀ + B + 1) with hN
  have hNk : k ≤ N := Nat.le_mul_of_pos_right k (by omega)
  have hNB : B ≤ N := le_trans (by omega) (Nat.le_mul_of_pos_left (M₀ + B + 1) (by omega : 0 < k))
  have hNM : M₀ ≤ N := le_trans (by omega) (Nat.le_mul_of_pos_left (M₀ + B + 1) (by omega : 0 < k))
  refine ⟨b, N, fun j => root j ^ N * (P (root j) * (P (root j) * A j)), hNk,
    fun n => (hB n).trans hNB, ?_, fun j hj hjk => ?_, fun j hj => ?_, fun j hj hjk r hr => ?_⟩
  · dsimp only
    rw [hAk', hw', ← hζdef, hN, pow_mul, (isPrimitiveRoot_root (by omega)).pow_eq_one, one_pow]
    have := killer_root_ne_zero k
    simp only [hPdef, hζdef]
    field_simp
  · obtain ⟨D, -, hD⟩ := exists_norm_killer_le (by omega : 0 < j) hjk
    have h0 := hD 1 ⟨zero_le_one, le_rfl⟩
    rw [sub_self, mul_zero, Complex.ofReal_one, one_mul, norm_le_zero_iff] at h0
    simp [hPdef, h0]
  · have hz : Tendsto (fun r : ℝ => (r : ℂ) * root j) (𝓝[<] 1) (𝓝 (root j)) :=
      Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds
    have hPc : Tendsto (fun r : ℝ => P ((r : ℂ) * root j)) (𝓝[<] 1) (𝓝 (P (root j))) :=
      (((killer k).continuous_aeval).tendsto _).comp hz
    refine ((hz.pow N).mul (hPc.mul (hPc.mul (hA j hj)))).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r ⟨h0, h1⟩
    have hq : ‖(r : ℂ) * root j‖ < 1 := by
      rwa [norm_mul, (isPrimitiveRoot_root (by omega : j ≠ 0)).norm'_eq_one (by omega), mul_one,
        Complex.norm_real, Real.norm_of_nonneg h0.le]
    simp only [(hb _ hq).tsum_eq]
  · obtain ⟨h0, h1⟩ := hr
    rw [norm_mul, norm_pow, norm_mul, (isPrimitiveRoot_root (by omega : j ≠ 0)).norm'_eq_one
      (by omega), mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
    refine (mul_le_mul_of_nonneg_left (hK j hj hjk r ⟨h0, h1⟩) (pow_nonneg h0.le N)).trans ?_
    have e := succ_mul_pow_mul_one_sub_le h0.le h1.le N
    have hKj : |K j| ≤ ∑ i ∈ range k, |K i| :=
      single_le_sum (fun i _ => abs_nonneg (K i)) (mem_range.2 hjk)
    have hX : 0 ≤ r ^ N * (1 - r) := mul_nonneg (pow_nonneg h0.le N) (by linarith)
    have hMN : (∑ i ∈ range k, |K i|) * 2 ^ k ≤ (N : ℝ) + 1 := by
      have : (M₀ : ℝ) ≤ N := by exact_mod_cast hNM
      linarith
    rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
    calc r ^ N * (K j * (1 - r)) * 2 ^ k = K j * 2 ^ k * (r ^ N * (1 - r)) := by ring
      _ ≤ ((N : ℝ) + 1) * (r ^ N * (1 - r)) := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hMN) hX
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hKj) (by positivity)
      _ ≤ 1 := e

/-- The limits at the later points that corrections chosen for the values `v` leave. -/
theorem exists_corrections (v : ℕ → ℂ) (h2 : (v 2).im = 0) :
    ∃ (b : ℕ → ℕ → ℤ) (N : ℕ → ℕ) (L : ℕ → ℕ → ℂ),
      (∀ i, i + 2 ≤ N i ∧ ∀ n, (b i n).natAbs ≤ N i) ∧
      (∀ i j, i < j → L j (i + 2) = 0) ∧
      (∀ i, ∑ j ∈ range (i + 1), L j (i + 2) = v (i + 2)) ∧
      (∀ i j, 2 ≤ j →
        HasRadialLimit (fun q => q ^ N i * ∑' n, (b i n : ℂ) * q ^ n) (root j) (L i j)) ∧
      ∀ i j, 2 ≤ j → j < i + 2 → ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        ‖((r : ℂ) * root j) ^ N i * ∑' n, (b i n : ℂ) * ((r : ℂ) * root j) ^ n‖
          ≤ (1 / 2) ^ (i + 2) := by
  have step : ∀ (i : ℕ) (prev : Fin i → ℕ → ℂ),
      ∃ (d : (ℕ → ℤ) × ℕ × (ℕ → ℂ)), i + 2 ≤ d.2.1 ∧ (∀ n, (d.1 n).natAbs ≤ d.2.1) ∧
        d.2.2 (i + 2) = v (i + 2) - ∑ j, prev j (i + 2) ∧
        (∀ j, 2 ≤ j → j < i + 2 → d.2.2 j = 0) ∧
        (∀ j, 2 ≤ j →
          HasRadialLimit (fun q => q ^ d.2.1 * ∑' n, (d.1 n : ℂ) * q ^ n) (root j) (d.2.2 j)) ∧
        ∀ j, 2 ≤ j → j < i + 2 → ∀ r ∈ Set.Ioo (0 : ℝ) 1,
          ‖((r : ℂ) * root j) ^ d.2.1 * ∑' n, (d.1 n : ℂ) * ((r : ℂ) * root j) ^ n‖
            ≤ (1 / 2) ^ (i + 2) := by
    intro i prev
    obtain ⟨b, N, L, h⟩ := exists_correction (k := i + 2) (by omega)
      (v (i + 2) - ∑ j, prev j (i + 2)) (fun h => by
        obtain rfl : i = 0 := by omega
        simpa using h2)
    exact ⟨(b, N, L), h⟩
  choose d hd using step
  let e : ℕ → (ℕ → ℤ) × ℕ × (ℕ → ℂ) :=
    WellFoundedLT.fix fun i ih => d i fun j => (ih j.1 j.2).2.2
  have he : ∀ i, e i = d i fun j => (e j.1).2.2 := fun i => WellFoundedLT.fix_eq _ i
  refine ⟨fun i => (e i).1, fun i => (e i).2.1, fun i => (e i).2.2, fun i => ?_, fun i j hij => ?_,
    fun i => ?_, fun i => ?_, fun i => ?_⟩
  · dsimp only; rw [he i]; exact ⟨(hd i _).1, (hd i _).2.1⟩
  · dsimp only; rw [he j]; exact (hd j _).2.2.2.1 (i + 2) (by omega) (by omega)
  · have := (hd i fun j => (e j.1).2.2).2.2.1
    rw [← he i, Fin.sum_univ_eq_sum_range (fun j => (e j).2.2 (i + 2))] at this
    dsimp only
    rw [sum_range_succ, this, add_sub_cancel]
  · dsimp only; rw [he i]; exact (hd i _).2.2.2.2.1
  · dsimp only; rw [he i]; exact (hd i _).2.2.2.2.2

/-- **Radial interpolation.** For numbers `v k`, real at `k = 2`, there is a power series with
integer coefficients which converges on the unit disc and has the radial limit `v k` at
`exp (2 π i / k)` for every `k ≥ 2`. -/
theorem exists_intSeries_tendsto_radial (v : ℕ → ℂ) (h2 : (v 2).im = 0) :
    ∃ a : ℕ → ℤ, (∀ q : ℂ, ‖q‖ < 1 → Summable fun n => (a n : ℂ) * q ^ n) ∧
      ∀ k : ℕ, 2 ≤ k → Tendsto
        (fun r : ℝ => ∑' n, (a n : ℂ) * ((r : ℂ) * Complex.exp (2 * Real.pi * Complex.I / k)) ^ n)
        (𝓝[<] 1) (𝓝 (v k)) := by
  obtain ⟨b, N, L, hN, hzero, hsum, hlim, hsmall⟩ := exists_corrections v h2
  let c : ℕ → ℕ → ℤ := fun i n => if N i ≤ n then b i (n - N i) else 0
  have hc0 : ∀ n i, i ∉ range (n + 1) → c i n = 0 := fun n i hi => by
    have := (hN i).1
    rw [mem_range] at hi
    exact if_neg (by omega)
  have hcn : ∀ i n, ((c i n).natAbs : ℝ) ≤ n := fun i n => by
    simp only [c]; split_ifs with h
    · exact_mod_cast ((hN i).2 _).trans h
    · simp
  let a : ℕ → ℤ := fun n => ∑ i ∈ range (n + 1), c i n
  have hrow : ∀ i (q : ℂ), ‖q‖ < 1 →
      HasSum (fun n => (c i n : ℂ) * q ^ n) (q ^ N i * ∑' n, (b i n : ℂ) * q ^ n) := by
    intro i q hq
    have hs : Summable fun n => (b i n : ℂ) * q ^ n :=
      Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
        (N i : ℝ)) fun n => by
          rw [norm_mul, norm_pow, Complex.norm_intCast]
          gcongr
          rw [← Int.cast_abs, ← Nat.cast_natAbs]
          exact_mod_cast (hN i).2 n
    refine ((add_left_injective (N i)).hasSum_iff fun n hn => ?_).1 ?_
    · have : n < N i := by
        by_contra h
        exact hn ⟨n - N i, Nat.sub_add_cancel (not_lt.1 h)⟩
      simp [c, Nat.not_le.2 this]
    · simpa [Function.comp_def, c, pow_add, mul_comm, mul_assoc, mul_left_comm] using
        hs.hasSum.mul_left (q ^ N i)
  have hprod : ∀ q : ℂ, ‖q‖ < 1 → Summable fun p : ℕ × ℕ => (c p.2 p.1 : ℂ) * q ^ p.1 := by
    intro q hq
    refine Summable.of_norm ((summable_prod_of_nonneg fun p => norm_nonneg _).2 ⟨fun n => ?_, ?_⟩)
    · exact summable_of_ne_finset_zero (s := range (n + 1)) fun i hi => by simp [hc0 n i hi]
    · refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun i => norm_nonneg _) (fun n => ?_)
        ((summable_pow_mul_geometric_of_norm_lt_one 2 (r := ‖q‖) (by rwa [norm_norm])).add
          (summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖q‖) (by rwa [norm_norm])))
      rw [tsum_eq_sum (s := range (n + 1)) fun i hi => by simp [hc0 n i hi]]
      refine (sum_le_card_nsmul _ _ ((n : ℝ) * ‖q‖ ^ n) fun i _ => ?_).trans_eq ?_
      · rw [norm_mul, norm_pow, Complex.norm_intCast]
        gcongr
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact_mod_cast hcn i n
      · simp; ring
  have hcol : ∀ q : ℂ, ∀ n, HasSum (fun i => (c i n : ℂ) * q ^ n) ((a n : ℂ) * q ^ n) := by
    intro q n
    have : HasSum (fun i => (c i n : ℂ) * q ^ n) (∑ i ∈ range (n + 1), (c i n : ℂ) * q ^ n) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by simp [hc0 n i hi]
    simpa [a, sum_mul] using this
  have hmain : ∀ q : ℂ, ‖q‖ < 1 → ∃ S, HasSum (fun n => (a n : ℂ) * q ^ n) S ∧
      HasSum (fun i => q ^ N i * ∑' n, (b i n : ℂ) * q ^ n) S := by
    intro q hq
    have hS := (hprod q hq).hasSum
    exact ⟨_, hS.prod_fiberwise fun n => hcol q n,
      ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hS).prod_fiberwise fun i => hrow i q hq⟩
  refine ⟨a, fun q hq => (hmain q hq).choose_spec.1.summable, fun k hk => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
  have hval : ∑' j, L j (i + 2) = v (i + 2) := by
    rw [← hsum i, tsum_eq_sum]
    intro j hj
    rw [mem_range] at hj
    exact hzero i j (by omega)
  let F : ℝ → ℕ → ℂ := fun r j =>
    ((r : ℂ) * root (i + 2)) ^ N j * ∑' n, (b j n : ℂ) * ((r : ℂ) * root (i + 2)) ^ n
  have hF : Tendsto (fun r => ∑' j, F r j) (𝓝[<] 1) (𝓝 (v (i + 2))) := by
    rw [← hval]
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun j => (if j ≤ i then ‖L j (i + 2)‖ + 1 else 0) + (1 / 2 : ℝ) ^ (j + 2))
      ?_ (fun j => hlim j (i + 2) (by omega)) ?_
    · refine (summable_of_ne_finset_zero (s := range (i + 1)) fun j hj => ?_).add
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
          (add_left_injective 2))
      rw [mem_range] at hj
      exact if_neg (by omega)
    · have hfin : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ j ∈ range (i + 1), ‖F r j‖ < ‖L j (i + 2)‖ + 1 := by
        refine (eventually_all_finset _).2 fun j _ => ?_
        exact (hlim j (i + 2) (by omega)).norm.eventually (eventually_lt_nhds (by linarith))
      filter_upwards [hfin, Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr hr' j
      by_cases hj : j ≤ i
      · rw [if_pos hj]
        have := hr j (mem_range.2 (by omega))
        have : (0 : ℝ) < (1 / 2) ^ (j + 2) := by positivity
        linarith
      · rw [if_neg hj, zero_add]
        exact hsmall j (i + 2) (by omega) (by omega) r hr'
  refine hF.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r ⟨h0, h1⟩
  have hq : ‖(r : ℂ) * root (i + 2)‖ < 1 := by
    rwa [norm_mul, (isPrimitiveRoot_root (by omega : i + 2 ≠ 0)).norm'_eq_one (by omega), mul_one,
      Complex.norm_real, Real.norm_of_nonneg h0.le]
  obtain ⟨S, hS1, hS2⟩ := hmain _ hq
  exact hS2.tsum_eq.trans hS1.tsum_eq.symm

/-- The radial limit in the variable `τ = 1 / k + i t` of `2 ^ (-c) q ^ Δ` times a series. -/
theorem exists_intSeries_tendsto_tau (Δ : ℚ) (c : ℕ) (R : ℕ → ℂ)
    (h2 : (R 2 * Complex.exp (-(Real.pi * Complex.I * (Δ : ℂ)))).im = 0) :
    ∃ a : ℕ → ℤ, (∀ q : ℂ, ‖q‖ < 1 → Summable fun n => (a n : ℂ) * q ^ n) ∧
      ∀ k : ℕ, 2 ≤ k → Tendsto (fun t : ℝ =>
          Complex.exp (2 * Real.pi * Complex.I * (Δ : ℂ) * (1 / (k : ℂ) + t * Complex.I)) / 2 ^ c *
            ∑' n, (a n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (1 / (k : ℂ) + t * Complex.I)) ^ n)
        (𝓝[>] 0) (𝓝 (R k)) := by
  obtain ⟨a, ha, hlim⟩ := exists_intSeries_tendsto_radial
    (fun k => 2 ^ c * (R k * Complex.exp (-(2 * Real.pi * Complex.I * (Δ : ℂ) / (k : ℂ))))) (by
      have e : (-(2 * (Real.pi : ℂ) * Complex.I * (Δ : ℂ) / ((2 : ℕ) : ℂ))) =
          -(Real.pi * Complex.I * (Δ : ℂ)) := by push_cast; ring
      rw [e, show (2 : ℂ) ^ c = (((2 : ℝ) ^ c : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul,
        h2, mul_zero])
  refine ⟨a, ha, fun k hk => ?_⟩
  have hr : Tendsto (fun t : ℝ => Real.exp (-(2 * Real.pi * t))) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Tendsto.mono_left
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_Iio, Real.exp_lt_one_iff]
    have := Real.pi_pos
    have : (0 : ℝ) < t := ht
    nlinarith
  have hexp : Tendsto (fun t : ℝ =>
      Complex.exp (2 * Real.pi * Complex.I * (Δ : ℂ) * (1 / (k : ℂ) + t * Complex.I)) / 2 ^ c)
      (𝓝[>] 0) (𝓝 (Complex.exp (2 * Real.pi * Complex.I * (Δ : ℂ) / (k : ℂ)) / 2 ^ c)) :=
    Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp [div_eq_mul_inv]))
      nhdsWithin_le_nhds
  convert (hexp.mul ((hlim k hk).comp hr)).congr' (Eventually.of_forall fun t => ?_) using 2
  · rw [Complex.exp_neg]
    field_simp [Complex.exp_ne_zero]
  · simp only [Function.comp_apply]
    congr 1
    refine tsum_congr fun n => ?_
    congr 2
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring_nf
    simp [Complex.I_sq]

end ConjectureProofs.GPPV
