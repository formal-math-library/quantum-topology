/-
Convergence in every order of the scale is convergence of all derivatives of the readings.
-/
import Canon.Lemmas.Analysis.DiracSystem.Scale.Evaluation
import Canon.Lemmas.Gauge.Patching.SmoothConvergence

/-!
# Convergence on the scale and in the charts

Sections that converge in every order of the scale of an operator of Dirac type have readings
that converge with all derivatives near every point.  Conversely such convergence of the readings
gives convergence in every order: the differences are then bounded in every order and tend to
zero in square mean, and the order `m` is controlled by the orders `0` and `2 m`.

## Main results

* `DiracSystem.isBddSobolev_of_bound`: families with locally bounded derivatives.
* `DiracSystem.Readings.IsDirac.tendstoNear_read`: from the scale to the charts.
* `DiracSystem.Readings.IsDirac.tendsto_embed_of_read`: from the charts to the scale.
-/

open MeasureTheory Module Set Filter UniformSpace Metric
open scoped RealInnerProductSpace ContDiff Topology
open SmoothConvergence (TendstoNear DerivsTendsto)

noncomputable section

namespace DiracSystem

/-- A family whose derivatives up to order `k` are bounded on compact subsets is bounded to the
order `k`. -/
theorem isBddSobolev_of_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α ι : Type*} {v : ι → E} {U : Set E}
    (hU : IsOpen U) {k : ℕ} {u : α → E → F} (hu : ∀ n, ContDiffOn ℝ ∞ (u n) U)
    (h : ∀ K, IsCompact K → K ⊆ U → ∀ j ≤ k, ∃ M, ∀ n, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (u n) x‖ ≤ M) :
    IsBddSobolev μ v U k u := by
  have h0 : IsLocBdd μ 2 U u := isLocBdd_of_bound (fun n => (hu n).continuousOn) fun K hK hKU =>
    (h K hK hKU 0 (Nat.zero_le k)).imp fun M hM n x hx => by simpa using hM n x hx
  induction k generalizing u with
  | zero => exact ⟨hu, h0⟩
  | succ k ih =>
    refine ⟨⟨hu, h0⟩, fun i => ?_⟩
    have hd : ∀ n, ContDiffOn ℝ ∞ (fun x => fderiv ℝ (u n) x (v i)) U := fun n =>
      ((hu n).fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const
    have hb : ∀ K, IsCompact K → K ⊆ U → ∀ j ≤ k, ∃ M, ∀ n, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (fun y => fderiv ℝ (u n) y (v i)) x‖ ≤ M := fun K hK hKU j hj => by
      obtain ⟨M, hM⟩ := h K hK hKU (j + 1) (Nat.succ_le_succ hj)
      refine ⟨‖ContinuousLinearMap.apply ℝ F (v i)‖ * M, fun n x hx => ?_⟩
      refine ((ContinuousLinearMap.apply ℝ F (v i)).norm_iteratedFDeriv_comp_left
        (((hu n).fderiv_of_isOpen hU (m := ∞) le_rfl).contDiffAt (hU.mem_nhds (hKU hx)))
        (by exact_mod_cast le_top)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [norm_iteratedFDeriv_fderiv]
      exact hM n x hx
    exact ih hd hb (isLocBdd_of_bound (fun n => (hd n).continuousOn) fun K hK hKU =>
      (hb K hK hKU 0 (Nat.zero_le k)).imp fun M hM n x hx => by simpa using hM n x hx)

namespace Readings.IsDirac

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {κ : Type*} [Fintype κ]
  {ι : Type*} [Fintype ι] {X : Readings F S κ μ} {T : End ℝ S}
  {a : κ → ι → E → F →L[ℝ] F} {b : κ → E → F →L[ℝ] F} {bas : Basis ι ℝ E}
  (h : X.IsDirac bas T a b) {α : Type*} {l : Filter α} {u : α → S} {p : S}

include h

/-- **Convergence in every order gives convergence of all derivatives of the readings.** -/
theorem tendstoNear_read
    (hu : ∀ m, Tendsto (fun n => h.solvableOperator.embed m (u n)) l
      (𝓝 (h.solvableOperator.embed m p))) (c : κ) {x : E} (hx : x ∈ X.domain c) :
    TendstoNear l (fun n => X.read c (u n)) (X.read c p) x := by
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.mp ((X.isOpen_domain c).mem_nhds hx)
  have hB : ball x r ⊆ X.domain c := ball_subset_closedBall.trans hrU
  refine ⟨ball x r, isOpen_ball, mem_ball_self hr,
    Eventually.of_forall fun n => (X.contDiffOn_read c _).mono hB,
    (X.contDiffOn_read c p).mono hB, fun k j _ ε hε => ?_⟩
  obtain ⟨C, hC0, hC⟩ := h.exists_norm_iteratedFDeriv_read_le (j := j)
    (m := j + Fintype.card ι) le_rfl c (isCompact_closedBall x r) hrU
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp (hu (j + Fintype.card ι))).eventually
    (eventually_lt_nhds (show (0 : ℝ) < ε / (C + 1) by positivity))] with n hn y hy
  rw [← map_sub]
  refine (hC (u n - p) y (ball_subset_closedBall hy)).trans_lt ?_
  rw [← map_sub, SpectralFlow.SolvableOperator.norm_embed, lt_div_iff₀ (by positivity)] at hn
  nlinarith [norm_nonneg ((h.solvableOperator.shiftEquiv ^ (j + Fintype.card ι)) (u n - p))]

/-- **Convergence of all derivatives of the readings gives convergence in every order.** -/
theorem tendsto_embed_of_read [l.IsCountablyGenerated]
    (hu : ∀ c, ∀ x ∈ X.domain c, TendstoNear l (fun n => X.read c (u n)) (X.read c p) x)
    (m : ℕ) :
    Tendsto (fun n => h.solvableOperator.embed m (u n)) l
      (𝓝 (h.solvableOperator.embed m p)) := by
  refine tendsto_of_seq_tendsto fun s hs => ?_
  have hunif : ∀ c K, IsCompact K → K ⊆ X.domain c → ∀ j, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (X.read c (u (s n) - p)) x‖ < ε := by
    intro c K hK hKU j ε hε
    refine hK.induction_on (p := fun t => ∀ᶠ n in atTop, ∀ x ∈ t,
        ‖iteratedFDeriv ℝ j (X.read c (u (s n) - p)) x‖ < ε) (by simp)
      (fun t t' htt h' => h'.mono fun n hn x hx => hn x (htt hx))
      (fun t t' h1 h2 => (h1.and h2).mono fun n hn x hx => hx.elim (hn.1 x) (hn.2 x))
      fun x hx => ?_
    obtain ⟨V, hV, hxV, -, -, hd⟩ := hu c x (hKU hx)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV),
      (hs.eventually (hd j j le_rfl ε hε)).mono fun n hn y hy => by rw [map_sub]; exact hn y hy⟩
  obtain ⟨D, hD⟩ := h.exists_norm_pow_le_of_read (m := m + m) (p := fun n => u (s n) - p)
    fun c => isBddSobolev_of_bound (X.isOpen_domain c) (fun n => X.contDiffOn_read c _)
      fun K hK hKU j _ => by
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif c K hK hKU j 1 one_pos)
        choose M hM using fun n => hK.exists_bound_of_continuousOn
          ((((X.contDiffOn_read c (u (s n) - p)).continuousOn_iteratedFDerivWithin (m := j)
            (by exact_mod_cast le_top) (X.isOpen_domain c).uniqueDiffOn).congr fun y hy =>
              (iteratedFDerivWithin_of_isOpen j (X.isOpen_domain c) hy).symm).mono hKU)
        refine ⟨1 + ∑ i ∈ Finset.range N, |M i|, fun n x hx => ?_⟩
        have h0 : 0 ≤ ∑ i ∈ Finset.range N, |M i| := Finset.sum_nonneg fun i _ => abs_nonneg _
        rcases le_or_gt N n with hn | hn
        · linarith [hN n hn x hx]
        · have h1 := Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _)
            (Finset.mem_range.mpr hn)
          linarith [hM n x hx, le_abs_self (M n)]
  have hzero : Tendsto (fun n => ‖u (s n) - p‖) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := X.norm_sq_le
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    set L : ℝ := |C| * ∑ c, μ.real (X.core c)
    have hL : 0 ≤ L := mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun c _ => measureReal_nonneg)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_all.mpr fun c =>
      hunif c (X.core c) (X.isCompact_core c) (X.core_subset c) 0 (ε / √(L + 1)) (by positivity))
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_norm]
    refine lt_of_pow_lt_pow_left₀ 2 hε.le ((hC _).trans_lt ?_)
    have hc : ∀ c, ∫ x in X.core c, ‖X.read c (u (s n) - p) x‖ ^ 2 ∂μ ≤
        μ.real (X.core c) * (ε / √(L + 1)) ^ 2 := fun c => by
      refine (setIntegral_mono_on (integrableOn_norm_pow (X.contDiffOn_read c _).continuousOn 2
        (X.isCompact_core c) (X.core_subset c))
        (integrableOn_const (C := (ε / √(L + 1)) ^ 2) (hs := (X.isCompact_core c).measure_lt_top.ne))
        (X.isCompact_core c).measurableSet fun x hx => pow_le_pow_left₀ (norm_nonneg _)
          (by simpa using (hN n hn c x hx).le) 2).trans_eq ?_
      rw [setIntegral_const, smul_eq_mul]
    refine ((mul_le_mul_of_nonneg_right (le_abs_self C)
      (Finset.sum_nonneg fun c _ => integral_nonneg fun x => sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => hc c)
        (abs_nonneg C))).trans_lt ?_
    rw [← Finset.sum_mul, ← mul_assoc, div_pow, Real.sq_sqrt (by linarith), mul_div_assoc',
      div_lt_iff₀ (by linarith)]
    nlinarith [pow_pos hε 2]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
    (show Tendsto (fun n => √(D * ‖u (s n) - p‖)) atTop (𝓝 0) by
      simpa using (hzero.const_mul D).sqrt)
  rw [Function.comp_apply, ← map_sub, SpectralFlow.SolvableOperator.norm_embed]
  refine (Real.le_sqrt (norm_nonneg _) ?_).mpr ?_
  · exact mul_nonneg ((norm_nonneg _).trans (hD n)) (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq, SpectralFlow.SolvableOperator.inner_shiftEquiv_pow,
    ← LinearEquiv.mul_apply, ← pow_add, real_inner_comm]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hD n) (norm_nonneg _))

end Readings.IsDirac

end DiracSystem
