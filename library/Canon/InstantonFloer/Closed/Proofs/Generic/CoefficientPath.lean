/-
A Banach space of paths of coefficients for the interpolating data of a continuation map.
-/
import Canon.InstantonFloer.Closed.Continuation
import Canon.InstantonFloer.Closed.Proofs.Generic.Linearise
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CoefficientElement
import Canon.Lemmas.InstantonFloer.PerturbationBanach
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Paths of coefficients

Interpolating data stay interpolating data when a smooth path of perturbations with support in
`[0, 1]` is added to their coefficients.  The sums `∑ λ_k χ_k • a k` over the summable sequences
`a` of perturbations, for bumps `χ_k` on the rational subintervals of `(0, 1)` with small weights
`λ_k`, are such paths, linear in `a` and bounded in every derivative by the norm of `a`.

## Main definitions and results

* `FarTopology.InstantonClosed.addPath`: the data with a path added to the coefficients.
* `FarTopology.InstantonClosed.timeBump`: the bump of an interval.
* `FarTopology.InstantonClosed.coefficientPath`: the path of a summable sequence.
* `FarTopology.InstantonClosed.eqOn_zero_of_integral_timeBump`: the bumps separate functions.
-/

open Set Filter Topology InstantonFloer.Closed MeasureTheory
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e e' : OrientedFrame o}

section AddPath

variable {P : PerturbationFamily e} {π : P.Element} {P' : PerturbationFamily e'} {π' : P'.Element}

omit [T2Space M] [CompactSpace M] in
/-- A coefficient of a perturbation, as a bounded linear form. -/
theorem exists_coefficient (P : PerturbationFamily e) (i : ℕ) :
    ∃ l : P.Element →L[ℝ] ℝ, ∀ ρ : P.Element, l ρ = ρ.1 i := by
  refine ⟨LinearMap.mkContinuous
    { toFun := fun ρ : P.Element => ρ.1 i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (P.weight i)⁻¹ fun ρ => ?_, fun ρ => rfl⟩
  rw [Real.norm_eq_abs, inv_mul_eq_div, le_div_iff₀ (P.weight_pos i), mul_comm]
  exact (PerturbationFamily.Element.summable P ρ).le_tsum i fun j _ =>
    mul_nonneg (P.weight_pos j).le (abs_nonneg _)

/-- Interpolating data with a path of perturbations added to the extra coefficients. -/
def addPath (H : Homotopy P π P' π') (c : ℝ → P.Element) (hc : ContDiff ℝ ∞ c)
    (hsupp : ∀ t, t ∉ Icc (0 : ℝ) 1 → c t = 0) : Homotopy P π P' π' where
  frame := H.frame
  coeff t i := H.coeff t i + (c t).1 i
  frame_left := H.frame_left
  frame_right := H.frame_right
  smooth_frame := H.smooth_frame
  smooth_coeff i := by
    obtain ⟨l, hl⟩ := exists_coefficient P i
    simpa [Function.comp_def, hl] using (H.smooth_coeff i).add (l.contDiff.comp hc)
  coeff_support t ht := by
    funext i
    simp only [H.coeff_support t ht, hsupp t ht, Pi.zero_apply, zero_add]
    rfl
  coeff_bound k := by
    obtain ⟨K, hK⟩ := H.coeff_bound k
    have hcs : HasCompactSupport fun t => iteratedFDeriv ℝ k c t :=
      (HasCompactSupport.intro isCompact_Icc hsupp).iteratedFDeriv k
    obtain ⟨L, hL⟩ := ((hc.continuous_iteratedFDeriv (m := k) (by exact_mod_cast le_top)).norm
      |>.bddAbove_range_of_hasCompactSupport hcs.norm)
    refine ⟨K + L, fun t => ?_⟩
    set d : P.Element := iteratedDeriv k c t
    have hd : ∀ i, iteratedDeriv k (fun s => H.coeff s i + (c s).1 i) t =
        iteratedDeriv k (H.coeff · i) t + d.1 i := fun i => by
      obtain ⟨l, hl⟩ := exists_coefficient P i
      rw [show (fun s => H.coeff s i + (c s).1 i) = (H.coeff · i) + (l ∘ c) from
          funext fun s => by simp [hl],
        iteratedDeriv_add ((H.smooth_coeff i).of_le (by exact_mod_cast le_top)).contDiffAt
          ((l.contDiff.comp hc).of_le (by exact_mod_cast le_top)).contDiffAt,
        ← hl d]
      simp only [d, iteratedDeriv,
        l.iteratedFDeriv_comp_left hc.contDiffAt (i := k) (by exact_mod_cast le_top)]
      rfl
    have hsum := (PerturbationFamily.Element.summable P d)
    have hle : ∀ i, P.weight i * |iteratedDeriv k (fun s => H.coeff s i + (c s).1 i) t| ≤
        P.weight i * |iteratedDeriv k (H.coeff · i) t| + P.weight i * |d.1 i| := fun i => by
      rw [hd i, ← mul_add]
      exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (P.weight_pos i).le
    have hs := Summable.of_nonneg_of_le
      (fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)) hle ((hK t).1.add hsum)
    refine ⟨hs, (hs.tsum_le_tsum hle ((hK t).1.add hsum)).trans ?_⟩
    rw [(hK t).1.tsum_add hsum]
    refine add_le_add (hK t).2 ?_
    show ‖d‖ ≤ L
    rw [show ‖d‖ = ‖iteratedFDeriv ℝ k c t‖ from norm_iteratedFDeriv_eq_norm_iteratedDeriv.symm]
    exact hL ⟨t, rfl⟩

omit [T2Space M] [CompactSpace M] in
/-- Adding a path adds its gradient to the gradient of the base frame. -/
theorem baseGradient_addPath (H : Homotopy P π P' π') (c : ℝ → P.Element) (hc : ContDiff ℝ ∞ c)
    (hsupp : ∀ t, t ∉ Icc (0 : ℝ) 1 → c t = 0) (t : ℝ) {A : Form M} (hA : IsConnection A) :
    (addPath H c hc hsupp).baseGradient t A = H.baseGradient t A + P.gradient (c t) A := by
  have h : P.gradient (coeffElement H t + c t) A =
      P.gradient (coeffElement H t) A + P.gradient (c t) A :=
    gradient_add_element P _ _ hA
  unfold Homotopy.baseGradient
  rw [add_assoc _ (fun a x => _ : Form M) (P.gradient (c t) A)]
  exact congrArg (_ + ·) h

end AddPath

/-- The bump of the interval `(p.1, p.2)`, cut down to `(0, 1)`. -/
def timeBump (p : ℚ × ℚ) (t : ℝ) : ℝ :=
  Real.smoothTransition (t - max (p.1 : ℝ) 0) * Real.smoothTransition (min (p.2 : ℝ) 1 - t)

/-- The bumps are smooth. -/
theorem contDiff_timeBump (p : ℚ × ℚ) : ContDiff ℝ ∞ (timeBump p) :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The bumps vanish outside their intervals. -/
theorem timeBump_eq_zero (p : ℚ × ℚ) {t : ℝ} (h : t ∉ Ioo (max (p.1 : ℝ) 0) (min (p.2 : ℝ) 1)) :
    timeBump p t = 0 := by
  simp only [mem_Ioo, not_and_or, not_lt] at h
  unfold timeBump
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := min (p.2 : ℝ) 1 - t) (by linarith), mul_zero]

/-- **The bumps separate** continuous functions on `(0, 1)`. -/
theorem eqOn_zero_of_integral_timeBump {f : ℝ → ℝ} (hf : ContinuousOn f (Ioo 0 1))
    (h : ∀ p, ∫ t, timeBump p t * f t = 0) : EqOn f 0 (Ioo 0 1) := by
  suffices H : ∀ g : ℝ → ℝ, ContinuousOn g (Ioo 0 1) → (∀ p, ∫ t, timeBump p t * g t = 0) →
      ∀ t ∈ Ioo (0 : ℝ) 1, ¬ 0 < g t by
    intro t ht
    refine le_antisymm (not_lt.1 (H f hf h t ht)) ?_
    have := H (fun s => -f s) hf.neg (fun p => by simp [integral_neg, h p]) t ht
    exact le_of_neg_le_neg (by simpa using not_lt.1 this)
  intro g hg h t ht hpos
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    ((((hg.continuousAt (Ioo_mem_nhds ht.1 ht.2)).eventually (lt_mem_nhds hpos)).and
      (Ioo_mem_nhds ht.1 ht.2)))
  obtain ⟨q₁, hq₁, hq₁'⟩ := exists_rat_btwn (show t - δ / 2 < t by linarith)
  obtain ⟨q₂, hq₂, hq₂'⟩ := exists_rat_btwn (show t < t + δ / 2 by linarith)
  set a := max (q₁ : ℝ) 0
  set b := min (q₂ : ℝ) 1
  have hat : a < t := max_lt hq₁' ht.1
  have htb : t < b := lt_min hq₂ ht.2
  have hin : ∀ s ∈ Icc a b, 0 < g s ∧ s ∈ Ioo (0 : ℝ) 1 := fun s hs => hball <| by
    rw [Real.dist_eq, abs_sub_lt_iff]
    have := le_max_left (q₁ : ℝ) 0
    have := min_le_left (q₂ : ℝ) 1
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hc : ContinuousOn (fun s => timeBump (q₁, q₂) s * g s) (Icc a b) :=
    (contDiff_timeBump _).continuous.continuousOn.mul (hg.mono fun s hs => (hin s hs).2)
  have hval : 0 < timeBump (q₁, q₂) t :=
    mul_pos (Real.smoothTransition.pos_of_pos (sub_pos.2 hat))
      (Real.smoothTransition.pos_of_pos (sub_pos.2 htb))
  have hint : ∫ s, timeBump (q₁, q₂) s * g s = ∫ s in a..b, timeBump (q₁, q₂) s * g s := by
    rw [intervalIntegral.integral_of_le (hat.trans htb).le, ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_).symm
    rw [timeBump_eq_zero, zero_mul]
    exact fun hs' => hs (Ioo_subset_Icc_self hs')
  refine (ne_of_gt ?_) (hint.symm.trans (h (q₁, q₂)))
  exact intervalIntegral.integral_pos (hat.trans htb) hc
    (fun s hs => mul_nonneg (mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _)) (hin s (Ioc_subset_Icc_self hs)).1.le)
    ⟨t, ⟨hat.le, htb.le⟩, mul_pos hval hpos⟩

/-- Weights that make the bumps summable in every derivative. -/
theorem exists_bumpWeight : ∃ (w : ℕ → ℝ) (q : ℕ → ℚ × ℚ), Function.Surjective q ∧
    (∀ k, 0 < w k) ∧ ∀ j : ℕ, ∃ C, 0 ≤ C ∧ ∀ k t,
      ‖iteratedFDeriv ℝ j (fun s => w k * timeBump (q k) s) t‖ ≤ C := by
  obtain ⟨q, hq⟩ := exists_surjective_nat (ℚ × ℚ)
  have hbd : ∀ k j : ℕ, ∃ B, 0 ≤ B ∧ ∀ t, ‖iteratedFDeriv ℝ j (timeBump (q k)) t‖ ≤ B := by
    intro k j
    have hs : HasCompactSupport (timeBump (q k)) :=
      HasCompactSupport.intro isCompact_Icc fun t ht =>
        timeBump_eq_zero _ fun h => ht (Ioo_subset_Icc_self h)
    obtain ⟨B, hB⟩ := (((contDiff_timeBump (q k)).continuous_iteratedFDeriv (m := j)
      (by exact_mod_cast le_top)).norm.bddAbove_range_of_hasCompactSupport
        (hs.iteratedFDeriv j).norm)
    exact ⟨max B 0, le_max_right _ _, fun t => (hB ⟨t, rfl⟩).trans (le_max_left _ _)⟩
  choose B hB0 hB using hbd
  set S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range (k + 1), B k j
  have hS : ∀ k, 0 ≤ S k := fun k => Finset.sum_nonneg fun j _ => hB0 k j
  set w : ℕ → ℝ := fun k => (1 + S k)⁻¹
  have hw : ∀ k, 0 < w k := fun k => inv_pos.2 (by linarith [hS k])
  refine ⟨w, q, hq, hw, fun j => ⟨1 + ∑ k ∈ Finset.range j, w k * B k j,
    add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => mul_nonneg (hw k).le (hB0 k j)),
    fun k t => ?_⟩⟩
  rw [show (fun s => w k * timeBump (q k) s) = w k • timeBump (q k) from rfl,
    iteratedFDeriv_const_smul_apply
      ((contDiff_timeBump _).of_le (by exact_mod_cast le_top)).contDiffAt,
    norm_smul, Real.norm_of_nonneg (hw k).le]
  refine (mul_le_mul_of_nonneg_left (hB k j t) (hw k).le).trans ?_
  by_cases hk : k < j
  · exact (Finset.single_le_sum (f := fun k => w k * B k j)
      (fun k _ => mul_nonneg (hw k).le (hB0 k j)) (Finset.mem_range.2 hk)).trans
        (le_add_of_nonneg_left zero_le_one)
  · refine le_add_of_le_of_nonneg ?_
      (Finset.sum_nonneg fun k _ => mul_nonneg (hw k).le (hB0 k j))
    have : B k j ≤ S k := Finset.single_le_sum (fun i _ => hB0 k i)
      (Finset.mem_range.2 (Nat.lt_succ_of_le (not_lt.1 hk)))
    rw [inv_mul_le_iff₀ (by linarith [hS k]), mul_one]
    linarith

/-- The weight of each bump. -/
def bumpWeight : ℕ → ℝ := exists_bumpWeight.choose

/-- An enumeration of the intervals. -/
def bumpInterval : ℕ → ℚ × ℚ := exists_bumpWeight.choose_spec.choose

variable (P : PerturbationFamily e)

/-- The path of a summable sequence of perturbations. -/
def coefficientPath (a : lp (fun _ : ℕ => P.Element) 1) (t : ℝ) : P.Element :=
  ∑' k, (bumpWeight k * timeBump (bumpInterval k) t) • a k

omit [T2Space M] [CompactSpace M] in
/-- The path vanishes outside `[0, 1]`. -/
theorem coefficientPath_eq_zero (a : lp (fun _ : ℕ => P.Element) 1) {t : ℝ}
    (ht : t ∉ Icc (0 : ℝ) 1) : coefficientPath P a t = 0 := by
  refine (tsum_congr fun k => ?_).trans tsum_zero
  rw [timeBump_eq_zero, mul_zero, zero_smul]
  exact fun h => ht ⟨(le_max_right _ _).trans h.1.le, h.2.le.trans (min_le_right _ _)⟩

omit [T2Space M] [CompactSpace M] in
/-- **The paths are smooth and bounded in every derivative** by the norm of the sequence. -/
theorem contDiff_coefficientPath [CompleteSpace P.Element] :
    (∀ a, ContDiff ℝ ∞ (coefficientPath P a)) ∧ ∀ j : ℕ, ∃ C, 0 ≤ C ∧
      ∀ a t, ‖iteratedFDeriv ℝ j (coefficientPath P a) t‖ ≤ C * ‖a‖ := by
  obtain ⟨-, -, hC⟩ := exists_bumpWeight.choose_spec.choose_spec
  choose C hC0 hC using hC
  have hsum : ∀ a : lp (fun _ : ℕ => P.Element) 1, HasSum (fun k => ‖a k‖) ‖a‖ := fun a => by
    simpa using lp.hasSum_norm (by norm_num) a
  have hf : ∀ (a : lp (fun _ : ℕ => P.Element) 1) (k : ℕ),
      ContDiff ℝ ∞ fun t => (bumpWeight k * timeBump (bumpInterval k) t) • a k := fun a k =>
    (contDiff_const.mul (contDiff_timeBump _)).smul contDiff_const
  have hv : ∀ (a : lp (fun _ : ℕ => P.Element) 1) (j k : ℕ) (t : ℝ),
      ‖iteratedFDeriv ℝ j (fun s => (bumpWeight k * timeBump (bumpInterval k) s) • a k) t‖ ≤
        C j * ‖a k‖ := fun a j k t => by
    set L : ℝ →L[ℝ] P.Element :=
      ContinuousLinearMap.toSpanSingleton ℝ (a k)
    rw [show (fun s => (bumpWeight k * timeBump (bumpInterval k) s) • a k) =
      L ∘ fun s => bumpWeight k * timeBump (bumpInterval k) s from rfl]
    refine (L.norm_iteratedFDeriv_comp_left
      (contDiff_const.mul (contDiff_timeBump _)).contDiffAt (by exact_mod_cast le_top)).trans ?_
    rw [ContinuousLinearMap.norm_toSpanSingleton, mul_comm (C j)]
    exact mul_le_mul_of_nonneg_left (hC j k t) (norm_nonneg _)
  refine ⟨fun a => contDiff_tsum (hf a) (v := fun j k => C j * ‖a k‖)
    (fun j _ => (hsum a).summable.mul_left _) fun j k t _ => hv a j k t,
    fun j => ⟨C j, hC0 j, fun a t => ?_⟩⟩
  have h := iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) (hf a) (v := fun j k => C j * ‖a k‖)
    (fun j _ => (hsum a).summable.mul_left _) (fun j k t _ => hv a j k t) (k := j) le_top t
  rw [show coefficientPath P a = fun y => ∑' k, (bumpWeight k *
    timeBump (bumpInterval k) y) • a k from rfl, h]
  refine (norm_tsum_le_tsum_norm ((hsum a).summable.mul_left _ |>.of_nonneg_of_le
    (fun k => norm_nonneg _) fun k => hv a j k t)).trans ?_
  rw [← (hsum a).tsum_eq, ← tsum_mul_left]
  exact ((hsum a).summable.mul_left _ |>.of_nonneg_of_le (fun k => norm_nonneg _)
    fun k => hv a j k t).tsum_le_tsum (fun k => hv a j k t) ((hsum a).summable.mul_left _)

omit [T2Space M] [CompactSpace M] in
/-- The path of a sequence with one entry. -/
theorem coefficientPath_single (k : ℕ) (ρ : P.Element) (t : ℝ) :
    coefficientPath P (lp.single 1 k ρ) t =
      (bumpWeight k * timeBump (bumpInterval k) t) • ρ := by
  rw [coefficientPath, tsum_eq_single k fun j hj => by simp [hj]]
  simp

omit [T2Space M] [CompactSpace M] in
/-- The series of a path converges. -/
theorem summable_coefficientPath [CompleteSpace P.Element] (a : lp (fun _ : ℕ => P.Element) 1)
    (t : ℝ) : Summable fun k => (bumpWeight k * timeBump (bumpInterval k) t) • a k := by
  obtain ⟨-, -, hC⟩ := exists_bumpWeight.choose_spec.choose_spec
  obtain ⟨C, -, hC⟩ := hC 0
  have hsum : HasSum (fun k => ‖a k‖) ‖a‖ := by simpa using lp.hasSum_norm (by norm_num) a
  refine Summable.of_norm_bounded (hsum.summable.mul_left C) fun k => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((norm_iteratedFDeriv_zero (f := fun s => bumpWeight k * timeBump (bumpInterval k) s)).symm.trans_le (hC k t)) (norm_nonneg _)

omit [T2Space M] [CompactSpace M] in
/-- The paths are linear in the sequence. -/
theorem coefficientPath_add_smul [CompleteSpace P.Element]
    (a b : lp (fun _ : ℕ => P.Element) 1) (r : ℝ) (t : ℝ) :
    coefficientPath P (a + r • b) t = coefficientPath P a t + r • coefficientPath P b t := by
  simp only [coefficientPath]
  rw [← (summable_coefficientPath P b t).tsum_const_smul r,
    ← (summable_coefficientPath P a t).tsum_add ((summable_coefficientPath P b t).const_smul r)]
  refine tsum_congr fun k => ?_
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_add]
  rw [smul_comm]

end FarTopology.InstantonClosed
