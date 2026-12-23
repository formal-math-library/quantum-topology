import Canon.Lemmas.JonesRep.LieClosure
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Lifting one-parameter subgroups along homomorphisms of compact groups

Let `f : G → 𝔸` and `R : G → 𝔹` be continuous multiplicative maps of a compact group into real
normed algebras of finite dimension. If every `exp (t P)` is a value of `R`, then there is an `X`
such that every `(exp (t X), exp (t P))` is a value of `(f, R)`: a one-parameter subgroup of
values of `R` lifts. No differentiable structure on `G` is used: `X` is a limit of rescaled
differences `f g - 1` at lifts `g` of `exp (P / k)` that minimise `‖f g - 1‖`.

## Main results

* `NormedSpace.tendsto_pow_exp`: if `mₖ (uₖ - 1) → X` then `uₖ ^ mₖ → exp X`.
* `JonesRep.mem_lieSet_of_tendsto`: rescaled approach to the unit inside a closed group of units
  gives elements of its Lie algebra.
* `JonesRep.exists_lieSet_lift`: the lifting of one-parameter subgroups.
-/

open NormedSpace Filter Topology

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- If `mₖ (uₖ - 1)` tends to `X` for natural numbers `mₖ` tending to infinity, then `uₖ ^ mₖ`
tends to `exp X`. -/
theorem NormedSpace.tendsto_pow_exp [CompleteSpace 𝔸] {u : ℕ → 𝔸} {m : ℕ → ℕ} {X : 𝔸}
    (hm : Tendsto m atTop atTop) (h : Tendsto (fun k => (m k : ℝ) • (u k - 1)) atTop (𝓝 X)) :
    Tendsto (fun k => u k ^ m k) atTop (𝓝 (exp X)) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  set b : ℝ → 𝔸 := fun s => exp (s • X) with hb
  have hv : Tendsto (fun k => (m k : ℝ) • (b (m k : ℝ)⁻¹ - 1)) atTop (𝓝 X) := by
    simpa [b, Function.comp_def] using ((JonesRep.hasDerivAt_exp_smul_zero X).tendsto_slope_zero.comp
      JonesRep.tendsto_inv_nat_nhdsNE_zero).comp hm
  set M : ℝ := ‖X‖ + 1
  have hbound : ∀ᶠ k in atTop, ‖u k ^ m k - exp X‖ ≤ ‖(1 : 𝔸)‖ * Real.exp M *
      ‖(m k : ℝ) • (u k - 1) - (m k : ℝ) • (b (m k : ℝ)⁻¹ - 1)‖ := by
    filter_upwards [hm.eventually (eventually_ge_atTop 1),
      h.norm.eventually (gt_mem_nhds (lt_add_one ‖X‖)),
      hv.norm.eventually (gt_mem_nhds (lt_add_one ‖X‖))] with k hk hku hkv
    have hk0 : (0 : ℝ) < m k := by exact_mod_cast hk
    have hbk : b (m k : ℝ)⁻¹ ^ m k = exp X := by
      rw [hb, ← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hk0.ne',
        one_smul]
    have hu : ‖u k - 1‖ ≤ M / m k := by
      rw [le_div_iff₀ hk0, mul_comm]
      simpa [norm_smul, abs_of_pos hk0] using hku.le
    have hv' : ‖b (m k : ℝ)⁻¹ - 1‖ ≤ M / m k := by
      rw [le_div_iff₀ hk0, mul_comm]
      simpa [norm_smul, abs_of_pos hk0] using hkv.le
    have hexp : (1 + M / m k) ^ m k ≤ Real.exp M := by
      calc (1 + M / m k) ^ m k ≤ Real.exp (M / m k) ^ m k := by
            gcongr
            linarith [Real.add_one_le_exp (M / m k)]
        _ = Real.exp M := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hk0.ne']
    have h' := JonesRep.norm_one_add_pow_sub_le hu hv' (m k)
    rw [add_sub_cancel, add_sub_cancel, hbk, sub_sub_sub_cancel_right] at h'
    calc ‖u k ^ m k - exp X‖
        ≤ m k * (‖(1 : 𝔸)‖ * (1 + M / m k) ^ m k * ‖u k - b (m k : ℝ)⁻¹‖) := h'
      _ ≤ m k * (‖(1 : 𝔸)‖ * Real.exp M * ‖u k - b (m k : ℝ)⁻¹‖) := by gcongr
      _ = _ := by
          rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos hk0]
          ring
  exact tendsto_sub_nhds_zero_iff.1
    (squeeze_zero_norm' hbound (by simpa using (h.sub hv).norm.const_mul (‖(1 : 𝔸)‖ * Real.exp M)))

namespace JonesRep

/-- If `H` is a closed set of units that contains `1` and is stable under products and inverses,
and `cₖ (aₖ - 1) → X` for elements `aₖ` of `H` and numbers `cₖ → ∞`, then the one-parameter
group of `X` lies in `H`. -/
theorem mem_lieSet_of_tendsto [CompleteSpace 𝔸] {H : Set 𝔸} (hcl : IsClosed H) (hone : 1 ∈ H)
    (hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H) (hinv : ∀ a ∈ H, ∃ b ∈ H, a * b = 1) {a : ℕ → 𝔸}
    {c : ℕ → ℝ} (ha : ∀ k, a k ∈ H) (hc : Tendsto c atTop atTop) {X : 𝔸}
    (h : Tendsto (fun k => c k • (a k - 1)) atTop (𝓝 X)) : X ∈ lieSet H := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hpos : ∀ t : ℝ, 0 < t → exp (t • X) ∈ H := by
    intro t ht
    have hm : Tendsto (fun k => ⌊t * c k⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop ht hc)
    have hr : Tendsto (fun k => (⌊t * c k⌋₊ : ℝ) / c k) atTop (𝓝 t) :=
      (tendsto_nat_floor_mul_div_atTop ht.le).comp hc
    refine hcl.mem_of_tendsto (NormedSpace.tendsto_pow_exp hm (u := a) ((hr.smul h).congr' ?_))
      (Eventually.of_forall fun k => ?_)
    · filter_upwards [hc.eventually (eventually_gt_atTop 0)] with k hk
      rw [smul_smul, div_mul_cancel₀ _ hk.ne']
    · induction ⌊t * c k⌋₊ with
      | zero => simpa using hone
      | succ j ih => rw [pow_succ]; exact hmul _ ih _ (ha k)
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · obtain ⟨b, hb, hab⟩ := hinv _ (hpos (-t) (neg_pos.2 ht))
    have h1 : exp (t • X) * exp ((-t) • X) = 1 := by
      rw [← exp_add_of_commute (((Commute.refl X).smul_left t).smul_right (-t))]
      simp
    exact left_inv_eq_right_inv h1 hab ▸ hb
  · simpa using hone
  · exact hpos t ht

variable [FiniteDimensional ℝ 𝔸] {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹]
  [FiniteDimensional ℝ 𝔹] {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]

/-- A one-parameter group of values of a continuous multiplicative map `R` of a compact group
lifts to one of values of `(f, R)`, for every continuous multiplicative map `f`. -/
theorem exists_lieSet_lift {f : G →* 𝔸} (hf : Continuous f) {R : G →* 𝔹} (hR : Continuous R)
    {P : 𝔹} (hP : ∀ t : ℝ, exp (t • P) ∈ Set.range R) :
    ∃ X : 𝔸, (X, P) ∈ lieSet (Set.range fun g => (f g, R g)) := by
  have := FiniteDimensional.complete ℝ 𝔸
  have := FiniteDimensional.complete ℝ 𝔹
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  let +nondep : NormedAlgebra ℚ 𝔹 := .restrictScalars ℚ ℝ 𝔹
  set H : Set (𝔸 × 𝔹) := Set.range fun g => (f g, R g) with hH
  have hK : IsCompact H := isCompact_range (hf.prodMk hR)
  have hone : (1 : 𝔸 × 𝔹) ∈ H := ⟨1, by simp⟩
  have hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H := by
    rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩
    exact ⟨g * g', by simp⟩
  have hinv : ∀ a ∈ H, ∃ b ∈ H, a * b = 1 := by
    rintro _ ⟨g, rfl⟩
    exact ⟨_, ⟨g⁻¹, rfl⟩, by simp [← map_mul]⟩
  rcases eq_or_ne P 0 with rfl | hP0
  · refine ⟨0, fun t => ?_⟩
    change exp (t • (0 : 𝔸 × 𝔹)) ∈ H
    simpa using hone
  let θ : ℕ → ℝ := fun k => ((k + 1 : ℕ) : ℝ)⁻¹
  have hθ0 : ∀ k, 0 < θ k := fun k => inv_pos.2 (by positivity)
  have hθ : Tendsto θ atTop (𝓝[≠] 0) :=
    tendsto_inv_nat_nhdsNE_zero.comp (tendsto_add_atTop_nat 1)
  let A : ℕ → 𝔹 := fun k => exp (θ k • P)
  have hA : Tendsto (fun k => (θ k)⁻¹ • (A k - 1)) atTop (𝓝 P) := by
    simpa [A, Function.comp_def] using (hasDerivAt_exp_smul_zero P).tendsto_slope_zero.comp hθ
  have hA1 : Tendsto A atTop (𝓝 1) := by
    simpa [A, Function.comp_def] using (hasDerivAt_exp_smul_zero P).continuousAt.tendsto.comp
      (tendsto_nhds_of_tendsto_nhdsWithin hθ)
  have hmin : ∀ k, ∃ g, R g = A k ∧ ∀ a, R a = A k → ‖f g - 1‖ ≤ ‖f a - 1‖ := fun k => by
    obtain ⟨g, hg, hg'⟩ := (isClosed_eq hR continuous_const).isCompact.exists_isMinOn
      (s := {g | R g = A k}) (hP (θ k)) (hf.sub continuous_const).norm.continuousOn
    exact ⟨g, hg, fun a ha => hg' ha⟩
  choose g hg hle using hmin
  have hlim : Tendsto (fun k => ‖f (g k) - 1‖) atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨p, ⟨b, rfl⟩, ms, hms, hp⟩ :=
      hK.tendsto_subseq (x := fun k => (f (g (ns k)), R (g (ns k)))) fun k => ⟨g (ns k), rfl⟩
    have hb : R b = 1 := tendsto_nhds_unique hp.snd_nhds
      ((hA1.comp (hns.comp hms.tendsto_atTop)).congr fun k => (hg _).symm)
    have hbi : R b⁻¹ = 1 := by
      have := map_mul R b b⁻¹
      rwa [mul_inv_cancel, map_one, hb, one_mul, eq_comm] at this
    refine ⟨ms, squeeze_zero (fun _ => norm_nonneg _)
      (fun k => hle _ (b⁻¹ * g (ns (ms k))) (by rw [map_mul, hbi, one_mul, hg])) ?_⟩
    have h1 := ((((tendsto_const_nhds (x := f b⁻¹)).mul hp.fst_nhds).sub
      (tendsto_const_nhds (x := (1 : 𝔸)))).norm)
    simp only [← map_mul, inv_mul_cancel, map_one, sub_self, norm_zero] at h1
    exact h1.congr fun k => by simp [map_mul]
  let δ : ℕ → ℝ := fun k => max ‖f (g k) - 1‖ (θ k)
  have hδ0 : ∀ k, 0 < δ k := fun k => lt_max_of_lt_right (hθ0 k)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using hlim.max (tendsto_nhds_of_tendsto_nhdsWithin hθ)
  have := FiniteDimensional.proper ℝ (𝔸 × ℝ)
  obtain ⟨⟨V, c⟩, -, ns, hns, hp⟩ := (isCompact_closedBall (0 : 𝔸 × ℝ) 1).tendsto_subseq
    (x := fun k => ((δ k)⁻¹ • (f (g k) - 1), (δ k)⁻¹ * θ k)) fun k => by
      rw [mem_closedBall_zero_iff, Prod.norm_mk, norm_smul, norm_mul,
        Real.norm_of_nonneg (inv_nonneg.2 (hδ0 k).le), Real.norm_of_nonneg (hθ0 k).le,
        ← mul_max_of_nonneg _ _ (inv_nonneg.2 (hδ0 k).le)]
      exact (inv_mul_cancel₀ (hδ0 k).ne').le
  have hV : Tendsto (fun j => (δ (ns j))⁻¹ • (f (g (ns j)) - 1)) atTop (𝓝 V) := hp.fst_nhds
  have hc' : Tendsto (fun j => (δ (ns j))⁻¹ * θ (ns j)) atTop (𝓝 c) := hp.snd_nhds
  have hinf : Tendsto (fun j => (δ (ns j))⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨hδ.comp hns.tendsto_atTop, Eventually.of_forall fun j => hδ0 (ns j)⟩)
  have hgen : ((V, c • P) : 𝔸 × 𝔹) ∈ lieSet H := by
    refine mem_lieSet_of_tendsto hK.isClosed hone hmul hinv
      (a := fun j => (f (g (ns j)), A (ns j))) (fun j => ⟨g (ns j), by simp [hg]⟩) hinf ?_
    refine hV.prodMk_nhds ((hc'.smul (hA.comp hns.tendsto_atTop)).congr fun j => ?_)
    simp only [Function.comp_apply, smul_smul, Prod.snd_sub, Prod.snd_one]
    rw [mul_assoc, mul_inv_cancel₀ (hθ0 (ns j)).ne', mul_one]
  rcases eq_or_ne c 0 with rfl | hc
  · exfalso
    rw [zero_smul] at hgen
    choose b hb using fun j => hgen (-δ (ns j))
    have hbf : ∀ j, f (b j) = exp ((-δ (ns j)) • V) := fun j => by
      have := congrArg Prod.fst (hb j)
      rwa [Prod.fst_exp] at this
    have hbR : ∀ j, R (b j) = 1 := fun j => by
      have := congrArg Prod.snd (hb j)
      simpa [Prod.snd_exp] using this
    have hdV : Tendsto (fun j => -δ (ns j)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa [Function.comp_def] using (hδ.comp hns.tendsto_atTop).neg,
        Eventually.of_forall fun j => neg_ne_zero.2 (hδ0 _).ne'⟩
    have hb1 : Tendsto (fun j => f (b j)) atTop (𝓝 1) := by
      simpa [hbf, Function.comp_def] using
        (hasDerivAt_exp_smul_zero V).continuousAt.tendsto.comp
          (tendsto_nhds_of_tendsto_nhdsWithin hdV)
    have hb2 : Tendsto (fun j => (δ (ns j))⁻¹ • (f (b j) - 1)) atTop (𝓝 (-V)) := by
      have h := ((hasDerivAt_exp_smul_zero V).tendsto_slope_zero.comp hdV).neg
      refine h.congr fun j => ?_
      simp only [hbf, Function.comp_apply, zero_add, zero_smul, exp_zero]
      rw [inv_neg, neg_smul (δ (ns j))⁻¹, _root_.neg_neg]
    have h0 : Tendsto (fun j => (δ (ns j))⁻¹ • (f (g (ns j) * b j) - 1)) atTop (𝓝 0) := by
      have := (hV.mul hb1).add hb2
      rw [mul_one, add_neg_cancel] at this
      refine this.congr fun j => ?_
      rw [smul_mul_assoc, ← smul_add, sub_mul, one_mul, sub_add_sub_cancel, map_mul]
    have hmax : Tendsto (fun j => (δ (ns j))⁻¹ * δ (ns j)) atTop (𝓝 0) := by
      refine squeeze_zero (fun j => mul_nonneg (inv_nonneg.2 (hδ0 _).le) (hδ0 _).le)
        (fun j => ?_) (by simpa using h0.norm.max hc')
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hδ0 _).le),
        ← mul_max_of_nonneg _ _ (inv_nonneg.2 (hδ0 _).le), ← map_mul f]
      exact mul_le_mul_of_nonneg_left
        (max_le_max (hle _ (g (ns j) * b j) (by rw [map_mul, hg, hbR, mul_one])) le_rfl)
        (inv_nonneg.2 (hδ0 _).le)
    exact one_ne_zero (tendsto_nhds_unique
      (tendsto_const_nhds.congr fun j => (inv_mul_cancel₀ (hδ0 _).ne').symm) hmax)
  · refine ⟨c⁻¹ • V, ?_⟩
    simpa [smul_smul, inv_mul_cancel₀ hc] using lieSet_smul_mem c⁻¹ hgen

end JonesRep
