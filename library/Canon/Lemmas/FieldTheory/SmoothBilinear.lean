/-
Bounded linear and bilinear maps of convenient vector spaces are the smooth ones.
-/
import Canon.FieldTheory.ConvenientSpace
import Canon.Lemmas.Analysis.SpecialCurve

/-!
# Smooth bilinear maps of convenient vector spaces

A curve in a convenient vector space is smooth when its values under the linear forms are smooth.
A bilinear form on two such spaces is bounded on all products of bounded sets exactly when it is
smooth along all smooth curves.

## Main results

* `ConvenientCurves.exists_deriv`: smooth curves have derivatives in the space.
* `ConvenientCurves.exists_curve_through`: a smooth curve through multiples of a bounded sequence.
* `ConvenientCurves.forall_bounded_iff_forall_contDiff`: **bounded bilinear forms are the smooth
  ones**.
-/

open Filter Topology Set
open scoped ContDiff

namespace ConvenientCurves

/-- A smooth function differs from its tangent by a multiple of the square. -/
theorem exists_abs_sub_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    ∃ C, ∀ h, |h| ≤ 1 → |f (t + h) - f t - h * deriv f t| ≤ C * h ^ 2 := by
  have h1 : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  obtain ⟨K, hK⟩ := ((h1.of_le (by norm_cast) :
    ContDiff ℝ 1 (deriv f)).locallyLipschitz.locallyLipschitzOn
      (s := Metric.closedBall t 1)).exists_lipschitzOnWith_of_compact (isCompact_closedBall t 1)
  refine ⟨K, fun h hh => ?_⟩
  have hd (s : ℝ) : HasDerivAt (fun s => f s - s * deriv f t) (deriv f s - 1 * deriv f t) s :=
    ((hf.differentiable (by simp)) s).hasDerivAt.sub ((hasDerivAt_id s).mul_const _)
  have h2 := (convex_closedBall t |h|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := K * |h|) (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => ?_)
    (Metric.mem_closedBall_self (abs_nonneg h)) (y := t + h) (by simp)
  · have e : f (t + h) - (t + h) * deriv f t - (f t - t * deriv f t) =
      f (t + h) - f t - h * deriv f t := by ring
    rw [e, Real.norm_eq_abs, add_sub_cancel_left, Real.norm_eq_abs, mul_assoc, ← abs_mul,
      ← sq, abs_of_nonneg (sq_nonneg h)] at h2
    exact h2
  · have h3 := hK.dist_le_mul s (Metric.closedBall_subset_closedBall hh hs) t
      (Metric.mem_closedBall_self zero_le_one)
    rw [Real.dist_eq] at h3
    rw [one_mul]
    exact h3.trans (mul_le_mul_of_nonneg_left hs K.2)

variable {V W ι κ : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {φ : ι → V → ℝ} {ψ : κ → W → ℝ} {S : Set V} {T : Set W}

section Space

variable (hS : IsConvenientOn φ S)
include hS

theorem sub_mem {x y : V} (hx : x ∈ S) (hy : y ∈ S) : x - y ∈ S := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y]
  exact hS.add_mem _ hx _ (hS.smul_mem _ _ hy)

theorem map_sub (i : ι) {x y : V} (hx : x ∈ S) (hy : y ∈ S) : φ i (x - y) = φ i x - φ i y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y, hS.map_add i _ hx _ (hS.smul_mem _ _ hy),
    hS.map_smul i _ _ hy]
  ring

/-- **Smooth curves have derivatives** in a convenient vector space. -/
theorem exists_deriv {c : ℝ → V} (hc : ∀ t, c t ∈ S)
    (hs : ∀ i, ContDiff ℝ ∞ fun t => φ i (c t)) (t : ℝ) :
    ∃ a ∈ S, ∀ i, φ i a = deriv (fun t => φ i (c t)) t := by
  choose C hC using fun i => exists_abs_sub_le (hs i) t
  let δ (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hδ (k) : 0 < δ k := Nat.one_div_pos_of_nat
  have hδ1 (k) : |δ k| ≤ 1 := by
    rw [abs_of_pos (hδ k), div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let q (k : ℕ) : V := (δ k)⁻¹ • (c (t + δ k) - c t)
  have hq (k) : q k ∈ S := hS.smul_mem _ _ (sub_mem hS (hc _) (hc _))
  have hqD (i k) : |φ i (q k) - deriv (fun t => φ i (c t)) t| ≤ C i * δ k := by
    have h1 := hC i (δ k) (hδ1 k)
    have h2 : φ i (q k) - deriv (fun t => φ i (c t)) t =
        (δ k)⁻¹ * (φ i (c (t + δ k)) - φ i (c t) - δ k * deriv (fun t => φ i (c t)) t) := by
      rw [hS.map_smul i _ _ (sub_mem hS (hc _) (hc _)), map_sub hS i (hc _) (hc _)]
      have := (hδ k).ne'
      field_simp
    rw [h2, abs_mul, abs_of_pos (inv_pos.2 (hδ k))]
    calc (δ k)⁻¹ * _ ≤ (δ k)⁻¹ * (C i * δ k ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (inv_pos.2 (hδ k)).le
      _ = C i * δ k := by have := (hδ k).ne'; field_simp
  have key := hS.exists_tendsto q (fun k l => δ k + δ l)
    (range fun p : ℕ × ℕ => (δ p.1 + δ p.2)⁻¹ • (q p.1 - q p.2)) hq ?_ (fun i => ⟨C i, ?_⟩) ?_
    fun k l => ⟨_, ⟨(k, l), rfl⟩, (smul_inv_smul₀ (add_pos (hδ k) (hδ l)).ne' _).symm⟩
  · obtain ⟨a, ha, h1⟩ := key
    refine ⟨a, ha, fun i => tendsto_nhds_unique (h1 i) ?_⟩
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun k => hqD i k) ?_)
    simpa using hδ0.const_mul (C i)
  · rintro _ ⟨p, rfl⟩
    exact hS.smul_mem _ _ (sub_mem hS (hq _) (hq _))
  · rintro _ ⟨p, rfl⟩
    have h2 : 0 < δ p.1 + δ p.2 := add_pos (hδ _) (hδ _)
    rw [hS.map_smul i _ _ (sub_mem hS (hq _) (hq _)), map_sub hS i (hq _) (hq _), abs_mul,
      abs_of_pos (inv_pos.2 h2), inv_mul_le_iff₀ h2]
    have h3 := abs_sub_le (φ i (q p.1)) (deriv (fun t => φ i (c t)) t) (φ i (q p.2))
    rw [abs_sub_comm (deriv _ t) (φ i (q p.2))] at h3
    linarith [hqD i p.1, hqD i p.2]
  · rw [← prod_atTop_atTop_eq]
    simpa using (hδ0.comp tendsto_fst).add (hδ0.comp tendsto_snd)

/-- **A smooth curve through multiples of a bounded sequence.** -/
theorem exists_curve_through {x : ℕ → V} (hx : ∀ j, x j ∈ S)
    (hb : IsScalarlyBounded φ (range x)) : ∃ c : ℝ → V, (∀ t, c t ∈ S) ∧
      (∀ i, ContDiff ℝ ∞ fun t => φ i (c t)) ∧
        ∀ j, c (2⁻¹ ^ j) = SpecialCurve.size j • x j := by
  classical
  let y (j : ℕ) : V := SpecialCurve.size j • x j
  have hy (j) : y j ∈ S := hS.smul_mem _ _ (hx j)
  let c (t : ℝ) : V := if h : ∃ j, SpecialCurve.weight j t ≠ 0 then
    SpecialCurve.weight h.choose t • y h.choose else 0
  have hc {j t} (h : SpecialCurve.weight j t ≠ 0) : c t = SpecialCurve.weight j t • y j := by
    have h1 : ∃ j, SpecialCurve.weight j t ≠ 0 := ⟨j, h⟩
    rw [show c t = _ from dif_pos h1, SpecialCurve.eq_of_weight_ne_zero h1.choose_spec h]
  have h0 (i) : φ i 0 = 0 := by simpa using hS.map_smul i 0 0 hS.zero_mem
  refine ⟨c, fun t => ?_, fun i => ?_, fun j => ?_⟩
  · by_cases h : ∃ j, SpecialCurve.weight j t ≠ 0
    · obtain ⟨j, h⟩ := h
      exact hc h ▸ hS.smul_mem _ _ (hy j)
    · rw [show c t = 0 from dif_neg h]
      exact hS.zero_mem
  · obtain ⟨C, hC⟩ := hb i
    have hC0 : 0 < |C| + 1 := by positivity
    let u (j : ℕ) (_ : ℝ) : ℝ := (|C| + 1)⁻¹ * φ i (y j)
    have h1 := SpecialCurve.contDiff_tsum_weight (u := u) (fun _ => contDiff_const)
      fun j k _ s => ?_
    · have h2 : ContDiff ℝ ∞ fun t => (|C| + 1) * ∑' j, SpecialCurve.weight j t • u j 0 :=
        contDiff_const.mul (h1.comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))))
      convert h2 using 2 with t
      by_cases h : ∃ j, SpecialCurve.weight j t ≠ 0
      · obtain ⟨j, h⟩ := h
        rw [SpecialCurve.tsum_weight_of_ne_zero h fun j => u j 0, hc h, hS.map_smul i _ _ (hy j)]
        simp only [u, smul_eq_mul]
        field_simp
      · have h2 : ∀ j, SpecialCurve.weight j t = 0 := by simpa using h
        rw [show c t = 0 from dif_neg h, h0]
        simp [h2]
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · have h2 := hC _ ⟨j, rfl⟩
        rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hC0),
          inv_mul_le_iff₀ hC0, hS.map_smul i _ _ (hx j), abs_mul,
          abs_of_pos (SpecialCurve.size_pos j), mul_comm]
        exact mul_le_mul_of_nonneg_right (h2.trans ((le_abs_self C).trans (by linarith)))
          (SpecialCurve.size_pos j).le
      · rw [iteratedFDeriv_const_of_ne hk.ne', Pi.zero_apply, norm_zero]
        exact (SpecialCurve.size_pos j).le
  · rw [hc ((SpecialCurve.weight_self j).trans_ne one_ne_zero), SpecialCurve.weight_self, one_smul]

end Space

section Form

variable (hS : IsConvenientOn φ S) (hT : IsConvenientOn ψ T) {b : V → W → ℝ}
  (hl : ∀ (r : ℝ), ∀ x ∈ S, ∀ x' ∈ S, ∀ y ∈ T, b (r • x + x') y = r * b x y + b x' y)
  (hr : ∀ (r : ℝ), ∀ x ∈ S, ∀ y ∈ T, ∀ y' ∈ T, b x (r • y + y') = r * b x y + b x y')

include hS in
/-- A curve that is smooth under the linear forms is near its tangent, to second order. -/
theorem exists_remainder {c : ℝ → V} (hc : ∀ t, c t ∈ S)
    (hs : ∀ i, ContDiff ℝ ∞ fun t => φ i (c t)) {t : ℝ} {a : V} (ha : a ∈ S)
    (hd : ∀ i, φ i a = deriv (fun t => φ i (c t)) t) : ∃ r : ℝ → V, (∀ h, r h ∈ S) ∧
      (∀ h, c (t + h) = h ^ 2 • r h + (h • a + c t)) ∧
      IsScalarlyBounded φ (r '' {h : ℝ | |h| ≤ 1}) ∧
      IsScalarlyBounded φ ((fun h => h • a + c t) '' {h : ℝ | |h| ≤ 1}) ∧
      IsScalarlyBounded φ ((fun h => c (t + h)) '' {h : ℝ | |h| ≤ 1}) := by
  have hm (h : ℝ) : h • a + c t ∈ S := hS.add_mem _ (hS.smul_mem _ _ ha) _ (hc t)
  have hφ (i) (h : ℝ) : φ i (h • a + c t) = h * deriv (fun t => φ i (c t)) t + φ i (c t) := by
    rw [hS.map_add i _ (hS.smul_mem _ _ ha) _ (hc t), hS.map_smul i _ _ ha, hd]
  refine ⟨fun h => (h ^ 2)⁻¹ • (c (t + h) - (h • a + c t)),
    fun h => hS.smul_mem _ _ (sub_mem hS (hc _) (hm h)), fun h => ?_, fun i => ?_, fun i => ?_,
    fun i => ?_⟩
  · rcases eq_or_ne h 0 with rfl | h0
    · simp
    · rw [smul_inv_smul₀ (pow_ne_zero 2 h0), sub_add_cancel]
  · obtain ⟨C, hC⟩ := exists_abs_sub_le (hs i) t
    refine ⟨|C|, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    rw [hS.map_smul i _ _ (sub_mem hS (hc _) (hm h)), map_sub hS i (hc _) (hm h), hφ, abs_mul,
      abs_of_nonneg (inv_nonneg.2 (sq_nonneg h)), ← sub_sub, sub_right_comm]
    rcases eq_or_ne h 0 with rfl | h0
    · simp
    · rw [inv_mul_le_iff₀ (by positivity)]
      refine (hC h hh).trans ?_
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (le_abs_self C) (sq_nonneg h)
  · refine ⟨|deriv (fun t => φ i (c t)) t| + |φ i (c t)|, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    rw [hφ]
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hh
  · obtain ⟨C, hC⟩ := (isCompact_closedBall t 1).exists_bound_of_continuousOn
      (hs i).continuous.continuousOn
    refine ⟨C, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    exact hC (t + h) (by simpa using hh)

include hS hT hl hr

/-- **The product rule** for a bounded bilinear form. -/
theorem hasDerivAt_bilinear (hb : ∀ A ⊆ S, IsScalarlyBounded φ A → ∀ B ⊆ T, IsScalarlyBounded ψ B →
      ∃ C, ∀ x ∈ A, ∀ y ∈ B, |b x y| ≤ C) {u : ℝ → V} {v : ℝ → W} (hu : ∀ t, u t ∈ S)
    (hv : ∀ t, v t ∈ T) (hus : ∀ i, ContDiff ℝ ∞ fun t => φ i (u t))
    (hvs : ∀ j, ContDiff ℝ ∞ fun t => ψ j (v t)) {t : ℝ} {a : V} (ha : a ∈ S)
    (had : ∀ i, φ i a = deriv (fun t => φ i (u t)) t) {a' : W} (ha' : a' ∈ T)
    (had' : ∀ j, ψ j a' = deriv (fun t => ψ j (v t)) t) :
    HasDerivAt (fun t => b (u t) (v t)) (b a (v t) + b (u t) a') t := by
  obtain ⟨r, hr1, hr2, hr3, hr4, -⟩ := exists_remainder hS hu hus ha had
  obtain ⟨s, hs1, hs2, hs3, -, hs5⟩ := exists_remainder hT hv hvs ha' had'
  obtain ⟨C, hC⟩ := hb _ (image_subset_iff.2 fun h _ => hr1 h) hr3 _
    (image_subset_iff.2 fun h _ => hv _) hs5
  obtain ⟨C', hC'⟩ := hb _ (image_subset_iff.2 fun h _ => hS.add_mem _ (hS.smul_mem _ _ ha) _
    (hu t)) hr4 _ (image_subset_iff.2 fun h _ => hs1 h) hs3
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ => h ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound (|b a a'| + C + C') ?_
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with h hh
    replace hh : |h| ≤ 1 := by simpa using hh
    have hU : h • a + u t ∈ S := hS.add_mem _ (hS.smul_mem _ _ ha) _ (hu t)
    have hV : h • a' + v t ∈ T := hT.add_mem _ (hT.smul_mem _ _ ha') _ (hv t)
    have e1 : b (u (t + h)) (v (t + h)) = h ^ 2 * b (r h) (v (t + h)) +
        b (h • a + u t) (v (t + h)) := by
      conv_lhs => rw [hr2 h]
      exact hl _ _ (hr1 h) _ hU _ (hv _)
    have e2 : b (h • a + u t) (v (t + h)) = h ^ 2 * b (h • a + u t) (s h) +
        b (h • a + u t) (h • a' + v t) := by
      conv_lhs => rw [hs2 h]
      exact hr _ _ hU _ (hs1 h) _ hV
    have e3 : b (h • a + u t) (h • a' + v t) = h * (h * b a a' + b a (v t)) +
        (h * b (u t) a' + b (u t) (v t)) := by
      rw [hl _ _ ha _ (hu t) _ hV, hr _ _ ha _ ha' _ (hv t), hr _ _ (hu t) _ ha' _ (hv t)]
    have e4 : b (u (t + h)) (v (t + h)) - b (u t) (v t) - h • (b a (v t) + b (u t) a') =
        (b a a' + b (r h) (v (t + h)) + b (h • a + u t) (s h)) * h ^ 2 := by
      rw [e1, e2, e3, smul_eq_mul]
      ring
    rw [e4, norm_mul]
    refine mul_le_mul_of_nonneg_right ((norm_add₃_le ..).trans ?_) (norm_nonneg _)
    exact add_le_add (add_le_add le_rfl (hC _ (mem_image_of_mem _ hh) _ (mem_image_of_mem _ hh)))
      (hC' _ (mem_image_of_mem _ hh) _ (mem_image_of_mem _ hh))
  · simpa using Asymptotics.isLittleO_pow_pow (𝕜 := ℝ) one_lt_two

/-- **Bounded bilinear forms are the smooth ones**: a bilinear form on convenient vector spaces is
bounded on the products of bounded sets exactly when it is smooth along all smooth curves. -/
theorem forall_bounded_iff_forall_contDiff :
    (∀ A ⊆ S, IsScalarlyBounded φ A → ∀ B ⊆ T, IsScalarlyBounded ψ B →
      ∃ C, ∀ x ∈ A, ∀ y ∈ B, |b x y| ≤ C) ↔
    ∀ (u : ℝ → V) (v : ℝ → W), (∀ t, u t ∈ S) → (∀ i, ContDiff ℝ ∞ fun t => φ i (u t)) →
      (∀ t, v t ∈ T) → (∀ j, ContDiff ℝ ∞ fun t => ψ j (v t)) →
        ContDiff ℝ ∞ fun t => b (u t) (v t) := by
  refine ⟨fun hb u v hu hus hv hvs => contDiff_infty.2 fun n => ?_, fun h A hA hAb B hB hBb => ?_⟩
  · induction n generalizing u v with
    | zero =>
      refine contDiff_zero.2 (continuous_iff_continuousAt.2 fun t => ?_)
      obtain ⟨a, ha, had⟩ := exists_deriv hS hu hus t
      obtain ⟨a', ha', had'⟩ := exists_deriv hT hv hvs t
      exact (hasDerivAt_bilinear hS hT hl hr hb hu hv hus hvs ha had ha' had').continuousAt
    | succ n ih =>
      choose a ha had using exists_deriv hS hu hus
      choose a' ha' had' using exists_deriv hT hv hvs
      have h1 (t) :=
        hasDerivAt_bilinear hS hT hl hr hb hu hv hus hvs (ha t) (had t) (ha' t) (had' t)
      refine (contDiff_succ_iff_deriv (n := (n : ℕ∞))).2
        ⟨fun t => (h1 t).differentiableAt, by simp, ?_⟩
      rw [funext fun t => (h1 t).deriv]
      have h2 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
        (contDiff_infty_iff_deriv.1 hf).2
      refine (ih a v ha (fun i => ?_) hv hvs).add (ih u a' hu hus ha' fun j => ?_)
      · simpa only [had] using h2 (hus i)
      · simpa only [had'] using h2 (hvs j)
  · by_contra! h0
    choose x hx y hy hxy using fun n : ℕ => h0 (n / SpecialCurve.size n ^ 2)
    obtain ⟨u, hu, hus, hux⟩ := exists_curve_through hS (fun j => hA (hx j))
      fun i => (hAb i).imp fun C hC => by rintro _ ⟨j, rfl⟩; exact hC _ (hx j)
    obtain ⟨v, hv, hvs, hvy⟩ := exists_curve_through hT (fun j => hB (hy j))
      fun i => (hBb i).imp fun C hC => by rintro _ ⟨j, rfl⟩; exact hC _ (hy j)
    have h1 := ((h u v hu hus hv hvs).continuous.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num))
    have hl0 (r : ℝ) {x} (hx : x ∈ S) {y} (hy : y ∈ T) : b (r • x) y = r * b x y := by
      have h2 := hl 1 0 hS.zero_mem 0 hS.zero_mem y hy
      have h3 := hl r x hx 0 hS.zero_mem y hy
      rw [smul_zero, add_zero] at h2
      rw [add_zero] at h3
      linarith
    have hr0 (r : ℝ) {x} (hx : x ∈ S) {y} (hy : y ∈ T) : b x (r • y) = r * b x y := by
      have h2 := hr 1 x hx 0 hT.zero_mem 0 hT.zero_mem
      have h3 := hr r x hx y hy 0 hT.zero_mem
      rw [smul_zero, add_zero] at h2
      rw [add_zero] at h3
      linarith
    obtain ⟨C, hC⟩ := h1.norm.isBoundedUnder_le
    obtain ⟨j, hj, hj'⟩ := ((eventually_map.1 hC).and (eventually_ge_atTop ⌈C⌉₊)).exists
    have h2 := SpecialCurve.size_pos j
    rw [Function.comp_apply, hux, hvy, hl0 _ (hA (hx j)) (hT.smul_mem _ _ (hB (hy j))),
      hr0 _ (hA (hx j)) (hB (hy j)), ← mul_assoc, ← sq, norm_mul,
      Real.norm_of_nonneg (by positivity), Real.norm_eq_abs] at hj
    have h3 := (div_lt_iff₀' (by positivity)).1 (hxy j)
    linarith [Nat.ceil_le.1 hj']

end Form

end ConvenientCurves
