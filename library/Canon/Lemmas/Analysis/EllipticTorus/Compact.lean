/-
Rellich's selection theorem and completeness for Sobolev norms of coefficient families.
-/
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Canon.Lemmas.Analysis.EllipticTorus.Sequence

/-!
# Compact inclusions of Sobolev spaces of coefficient families

A family of `sobNorm (s + 1)` at most `M` has a tail of `sobNorm s` at most `M / R` outside the
finitely many lattice points of weight at most `R`, so a bounded sequence of order `s + 1` with
values in a proper space has a subsequence that converges in order `s`.

## Main results

* `EllipticTorus.sobNorm_le_of_tendsto`: lower semicontinuity for coefficientwise limits.
* `EllipticTorus.exists_subseq_tendsto`: Rellich's selection theorem.
* `EllipticTorus.exists_tendsto_of_cauchy`: completeness in every order.
-/

open scoped ENNReal NNReal Topology
open Filter

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V]

/-- Only finitely many lattice points have weight at most `R`. -/
theorem finite_setOf_weight_le (R : ℝ) : {n : ι → ℤ | weight n ≤ R}.Finite := by
  classical
  refine Set.Finite.subset (Fintype.piFinset fun _ : ι => Finset.Icc (-⌈R⌉) ⌈R⌉).finite_toSet
    fun n hn => ?_
  simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h1 : |(n i : ℝ)| ≤ weight n :=
    (Finset.single_le_sum (f := fun j => |(n j : ℝ)|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have h2 : |(n i : ℝ)| ≤ (⌈R⌉ : ℤ) := (h1.trans hn).trans (Int.le_ceil R)
  rw [← Int.cast_abs, Int.cast_le] at h2
  exact abs_le.1 h2

/-- The weighted norm of one coefficient is at most the Sobolev norm. -/
theorem enorm_mul_le_sobNorm (s : ℤ) (c : (ι → ℤ) → V) (n : ι → ℤ) :
    ENNReal.ofReal (weight n ^ s) * ‖c n‖ₑ ≤ sobNorm s c :=
  le_ellTwo (fun m => ENNReal.ofReal (weight m ^ s) * ‖c m‖ₑ) n

/-- A finite Sobolev norm bounds each coefficient. -/
theorem norm_le_of_sobNorm_le {s : ℤ} {c : (ι → ℤ) → V} {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hc : sobNorm s c ≤ M) (n : ι → ℤ) : ‖c n‖ ≤ M.toReal / weight n ^ s := by
  have h := ENNReal.toReal_mono hM ((enorm_mul_le_sobNorm s c n).trans hc)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (zpow_nonneg (weight_pos n).le _), toReal_enorm,
    mul_comm] at h
  exact (le_div_iff₀ (zpow_pos (weight_pos n) _)).2 h

/-- A Sobolev norm is lower semicontinuous for coefficientwise convergence. -/
theorem sobNorm_le_of_tendsto {β : Type*} {l : Filter β} [l.NeBot] (s : ℤ)
    {c : β → (ι → ℤ) → V} {d : (ι → ℤ) → V} {M : ℝ≥0∞}
    (h : ∀ n, Tendsto (fun k => c k n) l (𝓝 (d n))) (hb : ∀ᶠ k in l, sobNorm s (c k) ≤ M) :
    sobNorm s d ≤ M := by
  rw [sobNorm, ellTwo, one_div, ENNReal.rpow_inv_le_iff two_pos, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  have hlim : Tendsto (fun k => ∑ n ∈ F, (ENNReal.ofReal (weight n ^ s) * ‖c k n‖ₑ) ^ (2 : ℝ)) l
      (𝓝 (∑ n ∈ F, (ENNReal.ofReal (weight n ^ s) * ‖d n‖ₑ) ^ (2 : ℝ))) :=
    tendsto_finsetSum _ fun n _ => (ENNReal.continuous_rpow_const.tendsto _).comp
      (ENNReal.Tendsto.const_mul ((continuous_enorm.tendsto _).comp (h n))
        (Or.inr ENNReal.ofReal_ne_top))
  refine le_of_tendsto hlim (hb.mono fun k hk => (ENNReal.sum_le_tsum F).trans ?_)
  rw [sobNorm, ellTwo, one_div] at hk
  exact (ENNReal.rpow_inv_le_iff two_pos).1 hk

/-- Outside the lattice points of weight at most `R` one order is worth a factor `1 / R`. -/
theorem sobNorm_le_indicator_add {R : ℝ} (hR : 0 < R) (s : ℤ) (c : (ι → ℤ) → V) :
    sobNorm s c ≤ sobNorm s (Set.indicator {n | weight n ≤ R} c) +
      ENNReal.ofReal R⁻¹ * sobNorm (s + 1) c := by
  have hsplit := sobNorm_add_le s (Set.indicator {n | weight n ≤ R} c)
    (Set.indicator {n | weight n ≤ R}ᶜ c)
  rw [Set.indicator_self_add_compl] at hsplit
  refine hsplit.trans (add_le_add le_rfl (sobNorm_le_of_le _ fun n => ?_))
  by_cases hn : n ∈ {n : ι → ℤ | weight n ≤ R}
  · simp [Set.indicator_of_notMem (show n ∉ {n : ι → ℤ | weight n ≤ R}ᶜ from not_not.2 hn)]
  · rw [Set.indicator_of_mem (Set.mem_compl hn), ← mul_assoc,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hR.le)]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    rw [zpow_add_one₀ (weight_pos n).ne', ← mul_assoc, mul_comm R⁻¹, mul_assoc]
    refine le_mul_of_one_le_right (zpow_nonneg (weight_pos n).le _) ?_
    rw [inv_mul_eq_div, one_le_div hR]
    exact (not_le.1 hn).le

/-- A family supported in a finite set is bounded by the sum of its coefficients. -/
theorem sobNorm_indicator_le {F : Set (ι → ℤ)} (hF : F.Finite) (s : ℤ) (c : (ι → ℤ) → V) :
    sobNorm s (F.indicator c) ≤
      ∑ n ∈ hF.toFinset, ENNReal.ofReal (weight n ^ s) * ‖c n‖ₑ := by
  classical
  have e : F.indicator c = ∑ n ∈ hF.toFinset, Pi.single n (c n) := by
    funext m
    rw [Finset.sum_apply]
    by_cases hm : m ∈ F
    · rw [Set.indicator_of_mem hm, Finset.sum_eq_single_of_mem m (hF.mem_toFinset.2 hm)
        fun n _ hnm => Pi.single_eq_of_ne hnm.symm _, Pi.single_eq_same]
    · rw [Set.indicator_of_notMem hm, Finset.sum_eq_zero fun n hn => Pi.single_eq_of_ne
        (fun hnm => hm (by rw [hnm]; exact hF.mem_toFinset.1 hn)) _]
  rw [e]
  refine (sobNorm_sum_le _ _ _).trans (Finset.sum_le_sum fun n _ => le_of_eq ?_)
  rw [sobNorm, ellTwo, tsum_eq_single n fun m hm => by simp [Pi.single_eq_of_ne hm],
    Pi.single_eq_same, ← ENNReal.rpow_mul]
  norm_num

/-- Coefficientwise convergence to zero with a bound of one order more gives convergence to zero
in the Sobolev norm. -/
theorem tendsto_sobNorm_zero {β : Type*} {l : Filter β} (s : ℤ) {c : β → (ι → ℤ) → V}
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (hb : ∀ k, sobNorm (s + 1) (c k) ≤ M)
    (h : ∀ n, Tendsto (fun k => c k n) l (𝓝 0)) :
    Tendsto (fun k => sobNorm s (c k)) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ≥0∞, 0 < δ ∧ δ + δ ≤ ε :=
    ⟨ε / 2, ENNReal.half_pos hε.ne', (ENNReal.add_halves ε).le⟩
  have hR : Tendsto (fun R : ℝ => ENNReal.ofReal R⁻¹ * M) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal tendsto_inv_atTop_zero)
      (Or.inr hM)
  obtain ⟨R, hR0, hRδ⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (ENNReal.tendsto_nhds_zero.1 hR δ hδ)).exists
  have hF := finite_setOf_weight_le (ι := ι) R
  have hlim : Tendsto (fun k => ∑ n ∈ hF.toFinset, ENNReal.ofReal (weight n ^ s) * ‖c k n‖ₑ) l
      (𝓝 (∑ _n ∈ hF.toFinset, (0 : ℝ≥0∞))) :=
    tendsto_finsetSum _ fun n _ => by
      simpa using ENNReal.Tendsto.const_mul ((continuous_enorm.tendsto _).comp (h n))
        (Or.inr (ENNReal.ofReal_ne_top (r := weight n ^ s)))
  rw [Finset.sum_const_zero] at hlim
  filter_upwards [ENNReal.tendsto_nhds_zero.1 hlim δ hδ] with k hk
  refine (sobNorm_le_indicator_add hR0 s (c k)).trans (le_trans ?_ hδε)
  exact add_le_add ((sobNorm_indicator_le hF s (c k)).trans hk)
    ((mul_le_mul' le_rfl (hb k)).trans hRδ)

/-- Rellich's selection theorem: a sequence bounded in order `s + 1` has a subsequence that
converges in order `s` to a family of order `s + 1`. -/
theorem exists_subseq_tendsto [ProperSpace V] (s : ℤ) {c : ℕ → (ι → ℤ) → V} {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hb : ∀ k, sobNorm (s + 1) (c k) ≤ M) :
    ∃ (d : (ι → ℤ) → V) (φ : ℕ → ℕ), StrictMono φ ∧ sobNorm (s + 1) d ≤ M ∧
      (∀ n, Tendsto (fun k => c (φ k) n) atTop (𝓝 (d n))) ∧
      Tendsto (fun k => sobNorm s (c (φ k) - d)) atTop (𝓝 0) := by
  obtain ⟨d, -, φ, hφ, hd⟩ := (isCompact_univ_pi fun n : ι → ℤ =>
    isCompact_closedBall (0 : V) (M.toReal / weight n ^ (s + 1))).tendsto_subseq (x := c)
      fun k n _ => mem_closedBall_zero_iff.2 (norm_le_of_sobNorm_le hM (hb k) n)
  have hpt : ∀ n, Tendsto (fun k => c (φ k) n) atTop (𝓝 (d n)) := tendsto_pi_nhds.1 hd
  have hdM : sobNorm (s + 1) d ≤ M :=
    sobNorm_le_of_tendsto (s + 1) hpt (Eventually.of_forall fun k => hb _)
  refine ⟨d, φ, hφ, hdM, hpt, tendsto_sobNorm_zero s (ENNReal.add_ne_top.2 ⟨hM, hM⟩)
    (fun k => (sobNorm_sub_le _ _ _).trans (add_le_add (hb _) hdM)) fun n => ?_⟩
  simpa using (hpt n).sub (tendsto_const_nhds (x := d n))

/-- Rellich's selection theorem in the form of a Cauchy subsequence. -/
theorem exists_subseq_cauchy [ProperSpace V] (s : ℤ) {c : ℕ → (ι → ℤ) → V} {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hb : ∀ k, sobNorm (s + 1) (c k) ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, sobNorm s (c (φ a) - c (φ b)) ≤ ε := by
  obtain ⟨d, φ, hφ, -, -, hlim⟩ := exists_subseq_tendsto s hM hb
  refine ⟨φ, hφ, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (ENNReal.tendsto_nhds_zero.1 hlim (ε / 2) (ENNReal.half_pos hε.ne'))
  refine ⟨N, fun a ha b hb' => ?_⟩
  rw [show c (φ a) - c (φ b) = (c (φ a) - d) - (c (φ b) - d) by abel]
  exact (sobNorm_sub_le _ _ _).trans ((add_le_add (hN a ha) (hN b hb')).trans_eq
    (ENNReal.add_halves ε))

/-- Completeness: a Cauchy sequence of order `s` converges to its coefficientwise limit, which
has finite norm. -/
theorem exists_tendsto_of_cauchy [CompleteSpace V] (s : ℤ) {c : ℕ → (ι → ℤ) → V}
    (hc : ∀ k, sobNorm s (c k) ≠ ⊤)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, ∀ b ≥ N, sobNorm s (c a - c b) ≤ ε) :
    ∃ d : (ι → ℤ) → V, sobNorm s d ≠ ⊤ ∧ (∀ n, Tendsto (fun k => c k n) atTop (𝓝 (d n))) ∧
      Tendsto (fun k => sobNorm s (c k - d)) atTop (𝓝 0) := by
  have hcauchy : ∀ n, CauchySeq fun k => c k n := fun n => by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    have hw := zpow_pos (weight_pos n) s
    obtain ⟨N, hN⟩ := h (ENNReal.ofReal (ε / 2 * weight n ^ s))
      (ENNReal.ofReal_pos.2 (mul_pos (half_pos hε) hw))
    refine ⟨N, fun a ha b hb => ?_⟩
    have := norm_le_of_sobNorm_le ENNReal.ofReal_ne_top (hN a ha b hb) n
    rw [ENNReal.toReal_ofReal (by positivity), mul_div_assoc, div_self hw.ne', mul_one] at this
    rw [dist_eq_norm]
    exact this.trans_lt (half_lt_self hε)
  choose d hd using fun n => cauchySeq_tendsto_of_complete (hcauchy n)
  have hsub : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ a ≥ N, sobNorm s (c a - d) ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun a ha => sobNorm_le_of_tendsto s (c := fun k => c a - c k)
      (fun n => tendsto_const_nhds.sub (hd n)) (eventually_atTop.2 ⟨N, fun b hb => hN a ha b hb⟩)⟩
  obtain ⟨N, hN⟩ := hsub 1 one_pos
  refine ⟨d, ?_, hd, ENNReal.tendsto_nhds_zero.2 fun ε hε => eventually_atTop.2 (hsub ε hε)⟩
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hc N, ENNReal.one_ne_top⟩) ?_
  calc sobNorm s d = sobNorm s (c N - (c N - d)) := by rw [sub_sub_cancel]
    _ ≤ _ := (sobNorm_sub_le _ _ _).trans (add_le_add le_rfl (hN N le_rfl))

end EllipticTorus
