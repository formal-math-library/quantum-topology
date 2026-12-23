/-
Compactness of cut-off multiples by the distance to a pole.
-/
import Canon.Lemmas.Analysis.DiracSystem.Compact
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.Analysis.NahmPole.CutoffEstimate
import Canon.Lemmas.Analysis.NahmPole.SmoothApproximation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Compactness near a pole

A bounded family of functions with support in one compact set and weak first derivatives bounded
in square mean is compact in `L²`.  If such bounds only hold away from `t = 0`, but the functions
are bounded by `t` times a bounded family, the cut-offs at `t ≈ 1 / n` converge in norm, so the
family is still compact.  For the edge spaces this makes `u ↦ χ t u` compact when `u` and `t ∂u`
are square integrable.

## Main results

* `NahmPole.isCompactOperator_of_hasWeakDeriv`: Rellich compactness for weak derivatives.
* `NahmPole.isCompactOperator_of_le_pos`: the limit at a pole.
* `NahmPole.exists_isCompactOperator_edge`: compactness from edge derivatives.
-/

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace NahmPole

/-- An operator into a Banach space is compact when every sequence in the unit ball has a
subsequence whose image is Cauchy. -/
theorem isCompactOperator_of_forall_subseq_cauchy {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (T : X →L[ℝ] Y)
    (h : ∀ x : ℕ → X, (∀ n, ‖x n‖ ≤ 1) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq fun n => T (x (φ n))) :
    IsCompactOperator T := by
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall (T : X →ₗ[ℝ] Y) one_pos).2
    (IsSeqCompact.isCompact fun y hy => ?_)
  have hex : ∀ n : ℕ, ∃ x : X, ‖x‖ ≤ 1 ∧ dist (y n) (T x) < 1 / (n + 1) := fun n => by
    obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ :=
      Metric.mem_closure_iff.1 (hy n) (1 / (n + 1)) (by positivity)
    exact ⟨x, mem_closedBall_zero_iff.1 hx, hd⟩
  choose x hx hd using hex
  obtain ⟨φ, hφ, hc⟩ := h x hx
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, isClosed_closure.mem_of_tendsto ha (Eventually.of_forall fun n => subset_closure
    ⟨x (φ n), mem_closedBall_zero_iff.2 (hx _), rfl⟩), φ, hφ,
    (tendsto_iff_of_dist ?_).2 ha⟩
  exact squeeze_zero (fun n => dist_nonneg) (fun n => (hd (φ n)).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {ι : Type*}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
/-- The square of the norm of a square integrable class is the integral of the squared norms. -/
theorem norm_sq_eq_integral {ν : Measure E} (f : Lp F 2 ν) :
    ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun z => real_inner_self_eq_norm_sq _)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
/-- The squared norm of the class of a square integrable function. -/
theorem norm_toLp_sq {ν : Measure E} {f : E → F} (hf : MemLp f 2 ν) :
    ‖hf.toLp f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂ν := by
  rw [norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with z hz
  rw [hz]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
/-- Multiplication by a bounded function on a set, followed by extension by zero, is a bounded
map of the classes of square integrable functions. -/
theorem exists_clm_indicator_smul {U : Set E} (hU : MeasurableSet U) {ν : Measure E}
    (hν : ν.restrict U = μ.restrict U) {ζ : E → ℝ}
    (hm : AEStronglyMeasurable ζ (μ.restrict U)) {M : ℝ} (hM : ∀ x ∈ U, |ζ x| ≤ M) :
    ∃ Φ : Lp F 2 ν →L[ℝ] Lp F 2 μ, ∀ u, Φ u =ᵐ[μ] U.indicator fun x => ζ x • u x := by
  have hmem : ∀ u : Lp F 2 ν, MemLp (fun x => ζ x • u x) 2 (μ.restrict U) := fun u => by
    have hu : MemLp u 2 (μ.restrict U) := hν ▸ (Lp.memLp u).restrict U
    refine hu.of_le_mul (c := max M 0) (hm.smul hu.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' hU).2 (ae_of_all _ fun x hx => ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right ((hM x hx).trans (le_max_left _ _)) (norm_nonneg _)
  have hmem' := fun u => (memLp_indicator_iff_restrict hU).2 (hmem u)
  have hadd : ∀ {v v' : E → F}, v =ᵐ[ν] v' → v =ᵐ[μ.restrict U] v' := fun {v v'} h =>
    hν ▸ ae_restrict_of_ae h
  let Φ₀ : Lp F 2 ν →ₗ[ℝ] Lp F 2 μ :=
    { toFun := fun u => (hmem' u).toLp _
      map_add' := fun u v => by
        rw [← MemLp.toLp_add (hmem' u) (hmem' v)]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [(ae_restrict_iff' hU).1 (hadd (Lp.coeFn_add u v))] with x hx
        by_cases h : x ∈ U
        · simp only [indicator_of_mem h, Pi.add_apply, hx h, smul_add]
        · simp only [indicator_of_notMem h, Pi.add_apply, add_zero]
      map_smul' := fun r u => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul r (hmem' u)]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [(ae_restrict_iff' hU).1 (hadd (Lp.coeFn_smul r u))] with x hx
        by_cases h : x ∈ U
        · simp only [indicator_of_mem h, Pi.smul_apply, hx h, smul_comm r]
        · simp only [indicator_of_notMem h, Pi.smul_apply, smul_zero] }
  refine ⟨Φ₀.mkContinuous (max M 0) fun u => ?_, fun u => (hmem' u).coeFn_toLp⟩
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, show Φ₀ u = (hmem' u).toLp _ from rfl, norm_toLp_sq, norm_sq_eq_integral,
    ← integral_const_mul]
  have hu2 : Integrable (fun x => ‖u x‖ ^ 2) ν := (Lp.memLp u).norm.integrable_sq
  calc ∫ x, ‖U.indicator (fun x => ζ x • u x) x‖ ^ 2 ∂μ
      = ∫ x in U, ‖ζ x • u x‖ ^ 2 ∂μ := by
        rw [← integral_indicator hU]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        by_cases h : x ∈ U <;> simp [h]
    _ ≤ ∫ x in U, max M 0 ^ 2 * ‖u x‖ ^ 2 ∂μ := by
        refine integral_mono_ae (hmem u).norm.integrable_sq
          ((hν ▸ hu2.restrict : Integrable _ (μ.restrict U)).const_mul _) ?_
        refine (ae_restrict_iff' hU).2 (ae_of_all _ fun x hx => ?_)
        simp only [norm_smul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          ((hM x hx).trans (le_max_left _ _)) 2) (sq_nonneg _)
    _ ≤ ∫ x, max M 0 ^ 2 * ‖u x‖ ^ 2 ∂ν := by
        rw [← hν]
        exact setIntegral_le_integral (hu2.const_mul _) (ae_of_all _ fun x => by positivity)

variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A continuous function with compact support times a square integrable one is integrable. -/
theorem integrable_smul_of_hasCompactSupport {f : E → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) {u : E → F} (hu : MemLp u 2 μ) :
    Integrable (fun x => f x • u x) μ :=
  memLp_one_iff_integrable.1 (hu.smul (p := 2) (hf.memLp_of_hasCompactSupport hc))

variable [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] in
/-- A weak derivative may be tested by scalar functions alone. -/
theorem hasWeakDeriv_of_forall_scalar {u g : E → F} {v : E} (hu : MemLp u 2 μ)
    (hg : MemLp g 2 μ)
    (h : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ x, fderiv ℝ f x v • u x ∂μ = -∫ x, f x • g x ∂μ) :
    DiracSystem.HasWeakDeriv μ u v g := by
  intro ψ hψ hψs
  set e := stdOrthonormalBasis ℝ F
  set f : Fin (Module.finrank ℝ F) → E → ℝ := fun j x => ⟪e j, ψ x⟫ with hf
  have hfd : ∀ j, ContDiff ℝ ∞ (f j) := fun j => contDiff_const.inner ℝ hψ
  have hfs : ∀ j, HasCompactSupport (f j) := fun j => hψs.comp_left (inner_zero_right _)
  have hd : ∀ j x, fderiv ℝ (f j) x v = ⟪e j, fderiv ℝ ψ x v⟫ := fun j x => by
    simp [hf, fderiv_inner_apply ℝ (differentiableAt_const (e j)) (hψ.differentiable (by simp) x)]
  have hd' : ∀ j, (fun x => fderiv ℝ (f j) x v) = fun x => ⟪e j, fderiv ℝ ψ x v⟫ := fun j =>
    funext (hd j)
  have i1 : ∀ j, Integrable (fun x => fderiv ℝ (f j) x v • u x) μ := fun j =>
    integrable_smul_of_hasCompactSupport
      (((hfd j).continuous_fderiv (by simp)).clm_apply continuous_const)
      ((hfs j).fderiv_apply ℝ _) hu
  have i2 : ∀ j, Integrable (fun x => f j x • g x) μ := fun j =>
    integrable_smul_of_hasCompactSupport (hfd j).continuous (hfs j) hg
  have e1 : ∫ x, ⟪fderiv ℝ ψ x v, u x⟫ ∂μ = ∑ j, ⟪e j, ∫ x, fderiv ℝ (f j) x v • u x ∂μ⟫ := by
    rw [Finset.sum_congr rfl fun j _ => (integral_inner (i1 j) (e j)).symm,
      ← integral_finsetSum _ fun j _ => (i1 j).const_inner (e j)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hd, inner_smul_right]
    rw [← e.sum_inner_mul_inner]
    simp [real_inner_comm]
  have e2 : ∫ x, ⟪ψ x, g x⟫ ∂μ = ∑ j, ⟪e j, ∫ x, f j x • g x ∂μ⟫ := by
    rw [Finset.sum_congr rfl fun j _ => (integral_inner (i2 j) (e j)).symm,
      ← integral_finsetSum _ fun j _ => (i2 j).const_inner (e j)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hf, inner_smul_right]
    rw [← e.sum_inner_mul_inner]
    simp [real_inner_comm]
  simp [e1, e2, fun j => h (f j) (hfd j) (hfs j), inner_neg_right, Finset.sum_neg_distrib]

variable [Fintype ι]

/-- **Rellich compactness for weak derivatives.**  A bounded operator whose values vanish outside
one compact set and have weak first derivatives bounded in square mean is compact. -/
theorem isCompactOperator_of_hasWeakDeriv (b : Module.Basis ι ℝ E) {K : Set E} (hK : IsCompact K)
    (R : X →L[ℝ] Lp F 2 μ) (h0 : ∀ x, ∀ᵐ z ∂μ, z ∉ K → R x z = 0) {C : ℝ}
    (hd : ∀ x i, ∃ g : E → F, MemLp g 2 μ ∧ DiracSystem.HasWeakDeriv μ (R x) (b i) g ∧
      ∫ z, ‖g z‖ ^ 2 ∂μ ≤ (C * ‖x‖) ^ 2) :
    IsCompactOperator R := by
  refine isCompactOperator_of_forall_subseq_cauchy R fun x hx => ?_
  choose g hg hgd hgb using fun n i => hd (x n) i
  set u : ℕ → E → F := fun n => K.indicator (R (x n)) with hu_def
  have hue : ∀ n, u n =ᵐ[μ] R (x n) := fun n => by
    filter_upwards [h0 (x n)] with z hz
    by_cases hzK : z ∈ K
    · simp [hu_def, hzK]
    · simp [hu_def, hzK, hz hzK]
  have hu : ∀ n, MemLp (u n) 2 μ := fun n => (Lp.memLp _).ae_eq (hue n).symm
  have hud : ∀ n i, DiracSystem.HasWeakDeriv μ (u n) (b i) (g n i) := fun n i ψ hψ hψs => by
    rw [← hgd n i ψ hψ hψs]
    refine integral_congr_ae ?_
    filter_upwards [hue n] with z hz
    rw [hz]
  have hK' : IsCompact (cthickening 1 K) := hK.cthickening
  have hb : ∀ n, ∫ z, ‖u n z‖ ^ 2 ∂μ ≤ ‖R‖ ^ 2 := fun n => by
    refine (integral_congr_ae ((hue n).fun_comp fun p => ‖p‖ ^ 2)).trans_le ?_
    simp only [Function.comp_apply]
    rw [← norm_sq_eq_integral]
    exact pow_le_pow_left₀ (norm_nonneg _) ((R.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hx n))) 2
  -- smooth functions close to the members of the sequence
  have hap : ∀ n : ℕ, ∃ φ : E → F, ContDiff ℝ ∞ φ ∧ (∀ z ∉ cthickening 1 K, φ z = 0) ∧
      ∫ z, ‖φ z - u n z‖ ^ 2 ∂μ ≤ 1 / (n + 1) ∧
      ∀ i, ∫ z, ‖fderiv ℝ φ z (b i) - g n i z‖ ^ 2 ∂μ ≤ 1 := by
    intro n
    obtain ⟨φ, hφ, hφK, h1, h2⟩ := exists_smooth_approx (μ := μ) (r := 1) one_pos (hu n)
      (fun z hz => indicator_of_notMem hz _) (hg n) (hud n)
    obtain ⟨k, hk⟩ := ((h1.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / (n + 1) by positivity))).and
      (eventually_all.2 fun i => (h2 i).eventually (ge_mem_nhds zero_lt_one))).exists
    exact ⟨φ k, hφ k, fun z hz => image_eq_zero_of_notMem_tsupport fun h => hz (hφK k h),
      hk.1, hk.2⟩
  choose φ hφ hφ0 hφu hφg using hap
  have hcs : ∀ n, HasCompactSupport (φ n) := fun n => HasCompactSupport.intro hK' (hφ0 n)
  have hm : ∀ n, MemLp (φ n) 2 μ := fun n =>
    (hφ n).continuous.memLp_of_hasCompactSupport (hcs n)
  have hmd : ∀ n i, MemLp (fun z => fderiv ℝ (φ n) z (b i)) 2 μ := fun n i =>
    (((hφ n).continuous_fderiv (by simp)).clm_apply
      continuous_const).memLp_of_hasCompactSupport ((hcs n).fderiv_apply ℝ _)
  have two : ∀ {p q : E → F}, MemLp p 2 μ → MemLp q 2 μ →
      ∫ z, ‖p z‖ ^ 2 ∂μ ≤ 2 * ∫ z, ‖p z - q z‖ ^ 2 ∂μ + 2 * ∫ z, ‖q z‖ ^ 2 ∂μ := by
    intro p q hp hq
    rw [← integral_const_mul, ← integral_const_mul]
    have i1 : Integrable (fun z => ‖p z - q z‖ ^ 2) μ := (hp.sub hq).norm.integrable_sq
    rw [← integral_add (i1.const_mul 2) (hq.norm.integrable_sq.const_mul 2)]
    refine integral_mono hp.norm.integrable_sq
      ((i1.const_mul 2).add (hq.norm.integrable_sq.const_mul 2)) fun z => ?_
    have : ‖p z‖ ≤ ‖p z - q z‖ + ‖q z‖ := norm_le_norm_sub_add _ _
    nlinarith [sq_nonneg (‖p z - q z‖ - ‖q z‖), norm_nonneg (p z)]
  have hB2 : ∀ n, ∫ z, ‖φ n z‖ ^ 2 ∂μ ≤
      max (2 + 2 * ‖R‖ ^ 2) ((Fintype.card ι : ℝ) * (2 + 2 * C ^ 2)) := fun n => by
    refine (two (hm n) (hu n)).trans (le_max_of_le_left (add_le_add ?_ ?_))
    · have : (1 : ℝ) / (n + 1) ≤ 1 := div_le_self zero_le_one (by
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
      linarith [hφu n]
    · linarith [hb n]
  have hBD : ∀ n, ∑ i, ∫ z, ‖fderiv ℝ (φ n) z (b i)‖ ^ 2 ∂μ ≤
      max (2 + 2 * ‖R‖ ^ 2) ((Fintype.card ι : ℝ) * (2 + 2 * C ^ 2)) := fun n => by
    refine le_max_of_le_right ((Finset.sum_le_sum (g := fun _ => 2 + 2 * C ^ 2) fun i _ =>
      (two (hmd n i) (hg n i)).trans (add_le_add (by linarith [hφg n i]) ?_)).trans_eq (by simp; ring))
    have : (C * ‖x n‖) ^ 2 ≤ C ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hx n))
    linarith [hgb n i]
  obtain ⟨σ, hσ, hC⟩ := DiracSystem.exists_subseq_cauchy_integral_norm_sq_of_basis (μ := μ) b hK'
    (fun n => (hφ n).of_le (by simp)) hφ0 hB2 hBD
  have hcauchy : CauchySeq fun n => (hm (σ n)).toLp _ := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hC (ε ^ 2) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm, ← MemLp.toLp_sub]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
    rw [norm_toLp_sq]
    exact hN i hi j hj
  have hclose : Tendsto (fun n => dist (R (x (σ n))) ((hm (σ n)).toLp _)) atTop (𝓝 0) := by
    have hsq : ∀ n, dist (R (x n)) ((hm n).toLp _) ≤ Real.sqrt (1 / (n + 1)) := fun n => by
      refine Real.le_sqrt_of_sq_le ?_
      rw [dist_comm, dist_eq_norm, norm_sq_eq_integral]
      refine le_of_eq_of_le (integral_congr_ae ?_) (hφu n)
      filter_upwards [Lp.coeFn_sub ((hm n).toLp _) (R (x n)), (hm n).coeFn_toLp, hue n]
        with z h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => hsq (σ n)) ?_
    have h0 := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hσ.tendsto_atTop)
    simpa [Function.comp_def] using h0
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨σ, hσ, ((tendsto_iff_of_dist hclose).2 ha).cauchySeq⟩

/-- **The limit at a pole.**  If the values are bounded by `t` times those of a bounded operator
and their multiples by test functions of `t > 0` have bounded weak first derivatives, the operator
is compact. -/
theorem isCompactOperator_of_le_pos (t : E →L[ℝ] ℝ) (b : Module.Basis ι ℝ E) {K : Set E}
    (hK : IsCompact K) (T S : X →L[ℝ] Lp F 2 μ) (h0 : ∀ x, ∀ᵐ z ∂μ, z ∉ K → T x z = 0)
    (hle : ∀ x, ∀ᵐ z ∂μ, ‖T x z‖ ≤ max (t z) 0 * ‖S x z‖)
    (hd : ∀ ζ : E → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ {z | 0 < t z} →
      ∃ C : ℝ, ∀ x i, ∃ g : E → F, MemLp g 2 μ ∧
        DiracSystem.HasWeakDeriv μ (fun z => ζ z • T x z) (b i) g ∧
        ∫ z, ‖g z‖ ^ 2 ∂μ ≤ (C * ‖x‖) ^ 2) :
    IsCompactOperator T := by
  obtain ⟨χ, hχ, hχs, -, hχr, W, -, hKW, hone⟩ :=
    DiracSystem.exists_cutoff hK isOpen_univ (subset_univ K)
  have hpc : ∀ (n : ℕ) z, |poleCutoff t n z| ≤ 1 := fun n z => by
    rw [poleCutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  set ζ : ℕ → E → ℝ := fun n z => poleCutoff t n z * χ z with hζ_def
  have hζ : ∀ n, ContDiff ℝ ∞ (ζ n) := fun n => (contDiff_poleCutoff t n).mul hχ
  have hζs : ∀ n, HasCompactSupport (ζ n) := fun n => hχs.mul_left
  have hζt : ∀ n, tsupport (ζ n) ⊆ {z | 0 < t z} := fun n => by
    refine (closure_minimal (t := {z | 1 / ((n : ℝ) + 1) ≤ t z}) (fun z hz => ?_)
      (isClosed_le continuous_const t.continuous)).trans fun z hz =>
        lt_of_lt_of_le (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity) hz
    have hz' : poleCutoff t n z ≠ 0 := left_ne_zero_of_mul hz
    show 1 / ((n : ℝ) + 1) ≤ t z
    rw [div_le_iff₀ (show (0 : ℝ) < n + 1 by positivity)]
    by_contra hlt
    exact hz' (Real.smoothTransition.zero_of_nonpos (by linarith))
  have hζ1 : ∀ (n : ℕ) z, |ζ n z| ≤ 1 := fun n z => by
    rw [hζ_def, abs_mul]
    exact mul_le_one₀ (hpc n z) (abs_nonneg _) (abs_le.2 ⟨by linarith [(hχr z).1], (hχr z).2⟩)
  choose Φ hΦ using fun n => exists_clm_indicator_smul (μ := μ) (F := F) MeasurableSet.univ
    (ν := μ) rfl (hζ n).continuous.aestronglyMeasurable (fun z _ => hζ1 n z)
  have hval : ∀ n x, (Φ n).comp T x =ᵐ[μ] fun z => ζ n z • T x z := fun n x => by
    simpa using hΦ n (T x)
  refine isCompactOperator_of_tendsto (l := atTop) (F := fun n => (Φ n).comp T) ?_
    (Eventually.of_forall fun n => ?_)
  · refine (tendsto_iff_norm_sub_tendsto_zero (E := X →L[ℝ] Lp F 2 μ)).2 ?_
    refine squeeze_zero (fun n => ContinuousLinearMap.opNorm_nonneg _) (fun n => ?_)
      (g := fun n : ℕ => 2 * ‖S‖ * (1 / ((n : ℝ) + 1))) (by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 * ‖S‖))
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    calc ‖((Φ n).comp T - T) x‖ ≤ 2 / ((n : ℝ) + 1) * ‖S x‖ := by
          refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
          filter_upwards [Lp.coeFn_sub ((Φ n).comp T x) (T x), hval n x, h0 x, hle x]
            with z h1 h2 h3 h4
          rw [sub_apply, h1, Pi.sub_apply, h2]
          by_cases hz : z ∈ K
          · simp only [hζ_def]
            rw [hone z (hKW hz), mul_one, norm_sub_rev, ← norm_neg]
            rw [show -(T x z - poleCutoff t n z • T x z) =
              (poleCutoff t n z - 1) • T x z by rw [sub_smul, one_smul, neg_sub], norm_smul]
            by_cases ht : 2 / ((n : ℝ) + 1) ≤ t z
            · rw [div_le_iff₀ (show (0 : ℝ) < n + 1 by positivity)] at ht
              rw [poleCutoff, Real.smoothTransition.one_of_one_le (by linarith), sub_self,
                norm_zero, zero_mul]
              positivity
            · have hmax : max (t z) 0 ≤ 2 / ((n : ℝ) + 1) :=
                max_le (le_of_not_ge ht) (by positivity)
              have hp : ‖poleCutoff t n z - 1‖ ≤ 1 := by
                rw [Real.norm_eq_abs, poleCutoff, abs_le]
                constructor <;>
                  linarith [Real.smoothTransition.nonneg ((↑n + 1) * t z - 1),
                    Real.smoothTransition.le_one ((↑n + 1) * t z - 1)]
              calc ‖poleCutoff t n z - 1‖ * ‖T x z‖ ≤ 1 * (max (t z) 0 * ‖S x z‖) :=
                    mul_le_mul hp h4 (norm_nonneg _) zero_le_one
                _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_right hmax (norm_nonneg _)
          · simp only [h3 hz, smul_zero, sub_zero, norm_zero]
            positivity
      _ ≤ 2 / ((n : ℝ) + 1) * (‖S‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left (S.le_opNorm x) (by positivity)
      _ = _ := by ring
  · obtain ⟨C, hC⟩ := hd (ζ n) (hζ n) (hζs n) (hζt n)
    refine isCompactOperator_of_hasWeakDeriv b hK ((Φ n).comp T) (fun x => ?_)
      (C := C) fun x i => ?_
    · filter_upwards [hval n x, h0 x] with z h1 h2 hz
      rw [h1, h2 hz, smul_zero]
    · obtain ⟨g, hg, hgd, hgb⟩ := hC x i
      refine ⟨g, hg, fun ψ hψ hψs => ?_, hgb⟩
      rw [← hgd ψ hψ hψs]
      refine integral_congr_ae ?_
      filter_upwards [hval n x] with z hz
      rw [hz]

/-- **Compactness from edge derivatives.**  If `u` and `w i` depend boundedly on `x` in square mean
on an open set of `t > 0` and `t⁻¹ w i` is the weak derivative of `u`, then `x ↦ χ t u` is
compact for a smooth `χ` with compact support, which meets `t > 0` only in that set. -/
theorem exists_isCompactOperator_edge (t : E →L[ℝ] ℝ) (b : Module.Basis ι ℝ E) {U : Set E}
    (hU : IsOpen U) (hUt : U ⊆ {z | 0 < t z})
    (u : X →L[ℝ] Lp F 2 (μ.restrict U)) (w : ι → X →L[ℝ] Lp F 2 (μ.restrict U))
    (hw : ∀ x i, ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      ∫ z in U, fderiv ℝ f z (b i) • u x z ∂μ = -∫ z in U, f z • (t z)⁻¹ • w i x z ∂μ)
    {χ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ)
    (hχU : tsupport χ ∩ {z | 0 < t z} ⊆ U) :
    ∃ T : X →L[ℝ] Lp F 2 μ, IsCompactOperator T ∧
      ∀ x, T x =ᵐ[μ] U.indicator fun z => (χ z * t z) • u x z := by
  obtain ⟨M, hM⟩ := (hχ.continuous.mul t.continuous).bounded_above_of_compact_support
    hχs.mul_right
  obtain ⟨M', hM'⟩ := hχ.continuous.bounded_above_of_compact_support hχs
  have hself : (μ.restrict U).restrict U = μ.restrict U := by
    rw [Measure.restrict_restrict hU.measurableSet, inter_self]
  obtain ⟨Φ, hΦ⟩ := exists_clm_indicator_smul (F := F) (μ := μ) hU.measurableSet hself
    (hχ.continuous.mul t.continuous).aestronglyMeasurable (fun z _ => hM z)
  obtain ⟨Ψ, hΨ⟩ := exists_clm_indicator_smul (F := F) (μ := μ) hU.measurableSet hself
    hχ.continuous.aestronglyMeasurable (fun z _ => hM' z)
  refine ⟨Φ.comp u, isCompactOperator_of_le_pos t b hχs.isCompact (Φ.comp u) (Ψ.comp u)
    (fun x => ?_) (fun x => ?_) (fun ζ hζ hζs hζt => ?_), fun x => hΦ (u x)⟩
  · filter_upwards [hΦ (u x)] with z hz hzn
    rw [ContinuousLinearMap.comp_apply, hz]
    simp [image_eq_zero_of_notMem_tsupport hzn]
  · filter_upwards [hΦ (u x), hΨ (u x)] with z hz hz'
    simp only [ContinuousLinearMap.comp_apply, hz, hz']
    by_cases hzU : z ∈ U
    · have htz : 0 < t z := hUt hzU
      simp only [indicator_of_mem hzU, Pi.mul_apply, norm_smul, norm_mul, Real.norm_eq_abs,
        abs_of_pos htz, max_eq_left htz.le]
      exact le_of_eq (by ring)
    · simp [indicator_of_notMem hzU]
  · set ρ : E → ℝ := fun z => ζ z * (χ z * t z) with hρ_def
    have hρ : ContDiff ℝ ∞ ρ := hζ.mul (hχ.mul t.contDiff)
    have hρs : HasCompactSupport ρ := hζs.mul_right
    have hρU : tsupport ρ ⊆ U := fun z hz => hχU
      ⟨tsupport_mul_subset_left (tsupport_mul_subset_right hz), hζt (tsupport_mul_subset_left hz)⟩
    have hρ' : ∀ i, Continuous fun z => fderiv ℝ ρ z (b i) := fun i =>
      (hρ.continuous_fderiv (by simp)).clm_apply continuous_const
    choose D hD using fun i => (hρ' i).bounded_above_of_compact_support (hρs.fderiv_apply ℝ _)
    obtain ⟨N, hN⟩ := (hζ.continuous.mul hχ.continuous).bounded_above_of_compact_support
      hζs.mul_right
    choose A hA using fun i => exists_clm_indicator_smul (F := F) (μ := μ) hU.measurableSet hself
      (hρ' i).aestronglyMeasurable (fun z _ => hD i z)
    obtain ⟨B, hB⟩ := exists_clm_indicator_smul (F := F) (μ := μ) hU.measurableSet hself
      (hζ.continuous.mul hχ.continuous).aestronglyMeasurable (fun z _ => hN z)
    refine ⟨∑ i, ‖(A i).comp u + B.comp (w i)‖, fun x i => ⟨((A i).comp u + B.comp (w i)) x,
      Lp.memLp _, ?_, ?_⟩⟩
    · have hζT : (fun z => ζ z • (Φ.comp u) x z) =ᵐ[μ] U.indicator fun z => ρ z • u x z := by
        filter_upwards [hΦ (u x)] with z hz
        rw [ContinuousLinearMap.comp_apply, hz]
        by_cases hzU : z ∈ U <;> simp [hzU, hρ_def, smul_smul]
      have hsum : ⇑(((A i).comp u + B.comp (w i)) x) =ᵐ[μ] U.indicator fun z =>
          fderiv ℝ ρ z (b i) • u x z + (ζ z * χ z) • w i x z := by
        filter_upwards [Lp.coeFn_add (A i (u x)) (B (w i x)), hA i (u x), hB (w i x)]
          with z h1 h2 h3
        rw [show ((A i).comp u + B.comp (w i)) x = A i (u x) + B (w i x) from rfl, h1,
          Pi.add_apply, h2, h3]
        by_cases hzU : z ∈ U <;> simp [hzU]
      refine hasWeakDeriv_of_forall_scalar
        ((Lp.memLp (Φ (u x))).smul (hζ.continuous.memLp_top_of_hasCompactSupport hζs μ))
        (Lp.memLp _) fun f hf hfs => ?_
      have key := hw x i (fun z => f z * ρ z) (hf.mul hρ) hfs.mul_right
        (tsupport_mul_subset_right.trans hρU)
      have hm : ∀ (v : Lp F 2 (μ.restrict U)) {k : E → ℝ}, Continuous k → HasCompactSupport k →
          Integrable (fun z => k z • v z) (μ.restrict U) := fun v k hk hks =>
        memLp_one_iff_integrable.1 ((Lp.memLp v).smul (p := 2) (hk.memLp_of_hasCompactSupport hks))
      have j1 : Integrable (fun z => (fderiv ℝ f z (b i) * ρ z) • u x z) (μ.restrict U) :=
        hm (u x) (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul
          hρ.continuous) hρs.mul_left
      have j2 : Integrable (fun z => (f z * fderiv ℝ ρ z (b i)) • u x z) (μ.restrict U) :=
        hm (u x) (hf.continuous.mul (hρ' i)) hfs.mul_right
      have j3 : Integrable (fun z => (f z * (ζ z * χ z)) • w i x z) (μ.restrict U) :=
        hm (w i x) (hf.continuous.mul (hζ.continuous.mul hχ.continuous)) hfs.mul_right
      have hl : ∫ z, fderiv ℝ f z (b i) • ζ z • (Φ.comp u) x z ∂μ =
          ∫ z in U, (fderiv ℝ f z (b i) * ρ z) • u x z ∂μ := by
        rw [← integral_indicator hU.measurableSet]
        refine integral_congr_ae ?_
        filter_upwards [hζT] with z hz
        rw [hz]
        by_cases hzU : z ∈ U <;> simp [hzU, smul_smul]
      have hr : ∫ z, f z • ((A i).comp u + B.comp (w i)) x z ∂μ =
          ∫ z in U, ((f z * fderiv ℝ ρ z (b i)) • u x z +
            (f z * (ζ z * χ z)) • w i x z) ∂μ := by
        rw [← integral_indicator hU.measurableSet]
        refine integral_congr_ae ?_
        filter_upwards [hsum] with z hz
        rw [hz]
        by_cases hzU : z ∈ U <;> simp [hzU, smul_smul]
      have hk : ∫ z in U, fderiv ℝ (fun y => f y * ρ y) z (b i) • u x z ∂μ =
          (∫ z in U, (fderiv ℝ f z (b i) * ρ z) • u x z ∂μ) +
            ∫ z in U, (f z * fderiv ℝ ρ z (b i)) • u x z ∂μ := by
        rw [← integral_add j1 j2]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [fderiv_fun_mul (hf.differentiable (by simp) z) (hρ.differentiable (by simp) z),
          add_apply, smul_apply, smul_eq_mul, ← add_smul]
        congr 1
        ring
      have hk' : ∫ z in U, (f z * ρ z) • (t z)⁻¹ • w i x z ∂μ =
          ∫ z in U, (f z * (ζ z * χ z)) • w i x z ∂μ := by
        refine setIntegral_congr_fun hU.measurableSet fun z hz => ?_
        simp only [smul_smul, hρ_def]
        congr 1
        field_simp [(show 0 < t z from hUt hz).ne']
      rw [hl, hr, integral_add j2 j3, ← hk', eq_sub_of_add_eq (hk.symm.trans key)]
      abel
    · rw [← norm_sq_eq_integral]
      exact pow_le_pow_left₀ (norm_nonneg _) ((((A i).comp u + B.comp (w i)).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum
          (f := fun i => ‖(A i).comp u + B.comp (w i)‖) (fun j _ => ContinuousLinearMap.opNorm_nonneg _)
          (Finset.mem_univ i)) (norm_nonneg _))) 2

end NahmPole
