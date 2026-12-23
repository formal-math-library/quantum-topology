/-
Uniqueness of oscillating expansions in powers of the level.
-/
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Oscillating sums of powers

A finite sum `∑ aᵢ wᵢ ^ k rᵢ` of unimodular phases times real powers `rᵢ = (k + c) ^ eᵢ` that is
`o((k + c) ^ d)` has vanishing total coefficient at each phase and each exponent `e ≥ d`.

## Main results

* `ConjectureProofs.AsymptoticExpansion.sum_fibre_eq_zero`: the vanishing.
* `ConjectureProofs.AsymptoticExpansion.exists_taylor_inv`: an analytic function of `1 / r` has
  an expansion in powers of `1 / r`.
-/

noncomputable section

open Filter Asymptotics Topology Finset

namespace ConjectureProofs.AsymptoticExpansion

/-- If a finite combination of unimodular geometric sequences tends to zero, applying the
difference operators of all but one phase shows that each coefficient is zero. -/
theorem coeff_eq_zero_of_tendsto_zero (W : Finset ℂ) (hW : ∀ w ∈ W, ‖w‖ = 1) (c : ℂ → ℂ)
    (h : Tendsto (fun k : ℕ => ∑ w ∈ W, c w * w ^ k) atTop (𝓝 0)) :
    ∀ w ∈ W, c w = 0 := by
  classical
  have key : ∀ S : Finset ℂ,
      Tendsto (fun k : ℕ => ∑ w ∈ W, c w * (∏ v ∈ S, (w - v)) * w ^ k) atTop (𝓝 0) := fun S => by
    induction S using Finset.induction_on with
    | empty => simpa using h
    | @insert v S hv ih =>
      have h2 := (ih.comp (tendsto_add_atTop_nat 1)).sub (ih.const_mul v)
      simp only [mul_zero, sub_zero] at h2
      refine h2.congr fun k => ?_
      simp only [Function.comp_apply, mul_sum, ← sum_sub_distrib, prod_insert hv, pow_succ]
      exact sum_congr rfl fun w _ => by ring
  intro w hw
  have h1 := key (W.erase w)
  have hsum : ∀ k : ℕ, ∑ x ∈ W, c x * (∏ v ∈ W.erase w, (x - v)) * x ^ k =
      c w * (∏ v ∈ W.erase w, (w - v)) * w ^ k := fun k => by
    refine sum_eq_single_of_mem w hw fun x hx hne => ?_
    rw [prod_eq_zero (mem_erase.2 ⟨hne, hx⟩) (sub_self x), mul_zero, zero_mul]
  simp only [hsum] at h1
  have h2 := h1.norm
  simp only [norm_mul, norm_pow, hW w hw, one_pow, mul_one, norm_zero] at h2
  have h3 := tendsto_nhds_unique h2 tendsto_const_nhds
  rcases mul_eq_zero.1 h3.symm with h4 | h4
  · exact norm_eq_zero.1 h4
  · exfalso
    rw [norm_eq_zero, prod_eq_zero_iff] at h4
    obtain ⟨v, hv, hwv⟩ := h4
    exact (mem_erase.1 hv).1 (sub_eq_zero.1 hwv).symm

variable {c : ℝ}

/-- A larger power of the level is negligible against no smaller one. -/
theorem isLittleO_level_rpow (c : ℝ) {p q : ℝ} (h : p < q) :
    (fun k : ℕ => ((k : ℝ) + c) ^ p) =o[atTop] fun k : ℕ => ((k : ℝ) + c) ^ q :=
  (show (fun x : ℝ => x ^ p) =o[atTop] fun x : ℝ => x ^ q by
    rw [isLittleO_iff_tendsto' ((eventually_gt_atTop 0).mono fun x hx h0 =>
      absurd h0 (Real.rpow_pos_of_pos hx _).ne')]
    refine (tendsto_rpow_neg_atTop (sub_pos.2 h)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_sub hx, neg_sub]).comp_tendsto
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- The level is eventually positive. -/
theorem eventually_level_pos (c : ℝ) : ∀ᶠ k : ℕ in atTop, 0 < (k : ℝ) + c :=
  (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).eventually_gt_atTop 0

/-- **Uniqueness**: in a sum of phases times powers that is negligible against the `d`-th power,
the coefficients of one phase and one exponent `e ≥ d` cancel. -/
theorem sum_fibre_eq_zero {ι : Type*} [Fintype ι] (a : ι → ℂ) (w : ι → ℂ) (e : ι → ℝ)
    (hw : ∀ i, ‖w i‖ = 1) {d : ℝ}
    (h : (fun k : ℕ => ∑ i, a i * w i ^ k * ((((k : ℝ) + c) ^ e i : ℝ) : ℂ))
      =o[atTop] fun k : ℕ => ((k : ℝ) + c) ^ d)
    (w₀ : ℂ) (e₀ : ℝ) (he₀ : d ≤ e₀) :
    ∑ i ∈ univ.filter (fun i => w i = w₀ ∧ e i = e₀), a i = 0 := by
  classical
  let g : ℂ × ℝ → ℂ := fun p => ∑ i ∈ univ.filter (fun i => (w i, e i) = p), a i
  let S := (univ.image fun i => (w i, e i)).filter fun p => d ≤ p.2 ∧ g p ≠ 0
  suffices hS : S = ∅ by
    by_contra hne
    obtain ⟨i, hi, -⟩ := exists_ne_zero_of_sum_ne_zero hne
    have hmem : (w₀, e₀) ∈ S := by
      refine mem_filter.2 ⟨mem_image.2 ⟨i, mem_univ _, ?_⟩, he₀, ?_⟩
      · obtain ⟨h1, h2⟩ := (mem_filter.1 hi).2
        rw [h1, h2]
      · simpa [g, Prod.ext_iff] using hne
    rw [hS] at hmem
    exact notMem_empty _ hmem
  by_contra hne
  obtain ⟨⟨w₁, e₁⟩, hp, hmax⟩ := S.exists_max_image Prod.snd (nonempty_iff_ne_empty.2 hne)
  obtain ⟨himg, hde, hg⟩ := mem_filter.1 hp
  set X := univ.image fun i => (w i, e i)
  have hgroup : ∀ k : ℕ, ∑ i, a i * w i ^ k * ((((k : ℝ) + c) ^ e i : ℝ) : ℂ) =
      ∑ p ∈ X, g p * p.1 ^ k * ((((k : ℝ) + c) ^ p.2 : ℝ) : ℂ) := fun k => by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := X) (g := fun i => (w i, e i))
      fun i hi => mem_image_of_mem _ hi]
    refine sum_congr rfl fun p _ => ?_
    simp only [g, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [← (mem_filter.1 hi).2]
  have hlow : (fun k : ℕ => ∑ p ∈ X.filter (fun p => p.2 ≠ e₁),
      g p * p.1 ^ k * ((((k : ℝ) + c) ^ p.2 : ℝ) : ℂ))
        =o[atTop] fun k : ℕ => ((k : ℝ) + c) ^ e₁ := by
    have hterm : ∀ p ∈ X.filter (fun p => p.2 ≠ e₁),
        (fun k : ℕ => g p * p.1 ^ k * ((((k : ℝ) + c) ^ p.2 : ℝ) : ℂ))
          =o[atTop] fun k : ℕ => ((k : ℝ) + c) ^ e₁ := by
      intro p hpX
      obtain ⟨hpX, hpe⟩ := mem_filter.1 hpX
      rcases lt_or_gt_of_ne hpe with hlt | hgt
      · have hb : (fun k : ℕ => g p * p.1 ^ k * ((((k : ℝ) + c) ^ p.2 : ℝ) : ℂ))
            =O[atTop] fun k : ℕ => ((k : ℝ) + c) ^ p.2 := by
          refine IsBigO.of_bound ‖g p‖ (Eventually.of_forall fun k => ?_)
          obtain ⟨i, -, rfl⟩ := mem_image.1 hpX
          simp [norm_pow, hw, Complex.norm_real]
        exact hb.trans_isLittleO (isLittleO_level_rpow c hlt)
      · have : g p = 0 := by
          by_contra hgp
          exact (hgt.not_ge) (hmax p (mem_filter.2 ⟨hpX, hde.trans hgt.le, hgp⟩))
        simp [this]
    exact (IsLittleO.sum hterm).congr_left fun k => sum_apply k _ _
  have htot : (fun k : ℕ => ∑ p ∈ X, g p * p.1 ^ k * ((((k : ℝ) + c) ^ p.2 : ℝ) : ℂ))
      =o[atTop] fun k : ℕ => ((k : ℝ) + c) ^ e₁ := by
    simp only [← hgroup]
    rcases hde.lt_or_eq with hlt | heq
    · exact h.trans (isLittleO_level_rpow c hlt)
    · simp only at heq
      exact heq ▸ h
  have htop : (fun k : ℕ => ∑ p ∈ X.filter (fun p => p.2 = e₁),
      g p * p.1 ^ k * ((((k : ℝ) + c) ^ p.2 : ℝ) : ℂ))
        =o[atTop] fun k : ℕ => ((k : ℝ) + c) ^ e₁ := by
    refine (htot.sub hlow).congr_left fun k => ?_
    rw [← sum_filter_add_sum_filter_not X (fun p => p.2 = e₁), add_sub_cancel_right]
  set W := (X.filter fun p => p.2 = e₁).image Prod.fst
  have hWsum : ∀ k : ℕ, ∑ p ∈ X.filter (fun p => p.2 = e₁),
      g p * p.1 ^ k * ((((k : ℝ) + c) ^ p.2 : ℝ) : ℂ) =
        (∑ v ∈ W, g (v, e₁) * v ^ k) * ((((k : ℝ) + c) ^ e₁ : ℝ) : ℂ) := fun k => by
    rw [sum_image, sum_mul]
    · refine sum_congr rfl fun p hp => ?_
      rw [show p = (p.1, e₁) from Prod.ext rfl (mem_filter.1 hp).2]
    · intro p hp q hq hpq
      exact Prod.ext hpq ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm)
  have hzero : Tendsto (fun k : ℕ => ∑ v ∈ W, g (v, e₁) * v ^ k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := htop.norm_left.tendsto_div_nhds_zero
    refine h1.congr' ?_
    filter_upwards [eventually_level_pos c] with k hk
    rw [hWsum k, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hk _), mul_div_cancel_right₀ _
        (Real.rpow_pos_of_pos hk _).ne']
  refine hg (coeff_eq_zero_of_tendsto_zero W (fun v hv => ?_) (fun v => g (v, e₁)) hzero w₁
    (mem_image.2 ⟨(w₁, e₁), mem_filter.2 ⟨himg, rfl⟩, rfl⟩))
  obtain ⟨p, hp', rfl⟩ := mem_image.1 hv
  obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_filter.1 hp').1
  exact hw i

/-- **Expansion of an analytic function of the inverse of the level**, times a power. -/
theorem exists_taylor_inv (c s : ℝ) {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) :
    ∃ b : ℕ → ℂ, ∀ n : ℕ, (fun k : ℕ => ((((k : ℝ) + c) ^ s : ℝ) : ℂ) * φ (((k : ℝ) + c)⁻¹ : ℝ) -
        ∑ i ∈ range n, b i * ((((k : ℝ) + c) ^ (s - i) : ℝ) : ℂ))
      =O[atTop] fun k : ℕ => ((k : ℝ) + c) ^ (s - n) := by
  obtain ⟨p, hp⟩ := hφ
  refine ⟨fun i => p i fun _ => 1, fun n => ?_⟩
  have ht : Tendsto (fun k : ℕ => ((((k : ℝ) + c)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  obtain ⟨C, hC⟩ := ((hp.isBigO_sub_partialSum_pow n).comp_tendsto ht).bound
  refine IsBigO.of_bound C ?_
  filter_upwards [hC, eventually_level_pos c] with k hk hr
  simp only [Function.comp_apply, zero_add] at hk
  have hps : p.partialSum n ((((k : ℝ) + c)⁻¹ : ℝ) : ℂ) =
      ∑ i ∈ range n, (p i fun _ => 1) * (((((k : ℝ) + c)⁻¹ : ℝ) : ℂ)) ^ i := by
    simp only [FormalMultilinearSeries.partialSum]
    refine sum_congr rfl fun i _ => ?_
    rw [show (fun _ : Fin i => ((((k : ℝ) + c)⁻¹ : ℝ) : ℂ)) =
        fun _ => ((((k : ℝ) + c)⁻¹ : ℝ) : ℂ) • (1 : ℂ) from funext fun _ => by simp,
      ContinuousMultilinearMap.map_smul_univ, prod_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm]
  have hpow : ∀ i : ℕ, ((((k : ℝ) + c) ^ (s - i) : ℝ) : ℂ) =
      ((((k : ℝ) + c) ^ s : ℝ) : ℂ) * (((((k : ℝ) + c)⁻¹ : ℝ) : ℂ)) ^ i := fun i => by
    rw [Real.rpow_sub hr, Real.rpow_natCast, div_eq_mul_inv, ← inv_pow]
    push_cast
    ring
  have hsum : ∑ i ∈ range n, (p i fun _ => 1) * ((((k : ℝ) + c) ^ (s - i) : ℝ) : ℂ) =
      ((((k : ℝ) + c) ^ s : ℝ) : ℂ) * p.partialSum n ((((k : ℝ) + c)⁻¹ : ℝ) : ℂ) := by
    rw [hps, mul_sum]
    exact sum_congr rfl fun i _ => by rw [hpow]; ring
  rw [hsum, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hr _), Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hr _), Real.rpow_sub hr, Real.rpow_natCast, div_eq_mul_inv,
    ← inv_pow]
  refine (mul_le_mul_of_nonneg_left hk (Real.rpow_pos_of_pos hr _).le).trans (le_of_eq ?_)
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr)]
  ring

end ConjectureProofs.AsymptoticExpansion

end
