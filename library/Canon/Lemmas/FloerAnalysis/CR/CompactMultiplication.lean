/-
Compactness of multiplication by a decaying coefficient on a space of equicontinuous functions.
-/
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Function.SimpleFuncDense
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Compactness of multiplication by a decaying coefficient

A normed space `X` whose elements have representatives that are uniformly bounded, bounded in `L^p`
and equicontinuous, all by the norm, is mapped compactly to `L^p` by `x ↦ B · rep x` whenever the
bounded coefficient `B` is small outside totally bounded sets of finite measure.

## Main results

* `FloerAnalysis.isCompactOperator_of_equicontinuous_rep`: the compactness.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace FloerAnalysis

noncomputable section

variable {α X E F : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The map `x ↦ (z ↦ B z (rep x z))` into `L^p` is compact, when the representatives are bounded
pointwise and in `L^p` by the norm of `x` and are uniformly equicontinuous on `S`, and the bounded
coefficient `B` is small outside totally bounded subsets of `S` of finite measure. -/
theorem isCompactOperator_of_equicontinuous_rep (T : X →L[ℝ] Lp F p μ) (rep : X →ₗ[ℝ] α → E)
    (B : α → E →L[ℝ] F) (S : Set α) (M C : ℝ) (hBm : AEStronglyMeasurable B μ)
    (hBM : ∀ z ∈ S, ‖B z‖ ≤ M) (hS : ∀ᵐ z ∂μ, z ∈ S)
    (hT : ∀ x, (T x : α → F) =ᵐ[μ] fun z => B z (rep x z))
    (hsup : ∀ x, ∀ z ∈ S, ‖rep x z‖ ≤ C * ‖x‖)
    (hrepm : ∀ x, AEStronglyMeasurable (rep x) μ)
    (hLp : ∀ x, eLpNorm (rep x) p μ ≤ ENNReal.ofReal (C * ‖x‖))
    (hequi : ∀ ε > 0, ∃ δ > 0, ∀ x, ∀ z ∈ S, ∀ w ∈ S, dist z w < δ →
      ‖rep x z - rep x w‖ ≤ ε * ‖x‖)
    (htail : ∀ ε > 0, ∃ K ⊆ S, MeasurableSet K ∧ TotallyBounded K ∧ μ K ≠ ⊤ ∧
      ∀ z ∈ S, z ∉ K → ‖B z‖ ≤ ε) :
    IsCompactOperator T := by
  suffices H : ∀ ε > 0, ∃ G : X →L[ℝ] Lp F p μ, IsCompactOperator G ∧ ‖T - G‖ ≤ ε by
    choose G hG hTG using fun n : ℕ => H (1 / ((n : ℝ) + 1)) (by positivity)
    refine isCompactOperator_of_tendsto (F := G) (l := atTop) ?_ (Eventually.of_forall hG)
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun n => norm_nonneg _)
      (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [norm_sub_rev]
    exact hTG n
  intro ε hε
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · refine ⟨0, isCompactOperator_zero, ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun x => ?_
    have h0 : ((T - 0) x : α → F) =ᵐ[μ] 0 := by
      filter_upwards [hS] with z hz using absurd hz (Set.notMem_empty z)
    rw [Lp.norm_def, eLpNorm_congr_ae h0]
    simpa using by positivity
  -- the tail
  set η : ℝ := ε / (2 * (|C| + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨K, hKS, hKm, hKtb, hKfin, hKB⟩ := htail η hη0
  set m : ℝ := (μ K).toReal ^ (1 / p.toReal) with hm
  have hm0 : 0 ≤ m := by positivity
  set η' : ℝ := ε / (2 * ((|M| + 1) * (m + 1))) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨δ, hδ, hdelta⟩ := hequi η' hη'0
  obtain ⟨t, htK, htfin, htcov⟩ := finite_approx_of_totallyBounded hKtb δ hδ
  -- finitely many sample points in `S`
  classical
  set l : List α := htfin.toFinset.toList ++ [z₀] with hl
  set e : ℕ → α := fun k => l.getD k z₀ with he
  have heS : ∀ k, e k ∈ S := fun k => by
    simp only [he]
    rcases lt_or_ge k l.length with hk | hk
    · rw [List.getD_eq_getElem _ _ hk]
      rcases List.mem_append.1 (List.getElem_mem hk) with h | h
      · exact hKS (htK (by simpa using h))
      · rw [List.mem_singleton] at h
        rw [h]
        exact hz₀
    · rw [List.getD_eq_default _ _ hk]
      exact hz₀
  set N := l.length with hN
  set ind : α → ℕ := fun z => SimpleFunc.nearestPtInd e N z with hind
  have hind_le : ∀ z, ind z < N + 1 := fun z =>
    Nat.lt_succ_of_le (SimpleFunc.nearestPtInd_le e N z)
  have hnear : ∀ z ∈ K, dist z (e (ind z)) < δ := fun z hz => by
    obtain ⟨y, hyt, hy⟩ := Set.mem_iUnion₂.1 (htcov hz)
    have hyl : y ∈ l := List.mem_append_left _ (by simpa using hyt)
    obtain ⟨k, hk, hky⟩ := List.getElem_of_mem hyl
    have hek : e k = y := by simp only [he]; rw [List.getD_eq_getElem _ _ hk, hky]
    have h1 := SimpleFunc.edist_nearestPt_le e z (le_of_lt hk : k ≤ N)
    have h2 : SimpleFunc.nearestPt e N z = e (ind z) := rfl
    rw [h2, hek, edist_dist, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at h1
    rw [dist_comm]
    exact lt_of_le_of_lt h1 (by rw [dist_comm]; exact hy)
  -- the finite-rank approximation
  let g : (Fin (N + 1) → E) → α → F := fun v => K.indicator fun z => B z (v ⟨ind z, hind_le z⟩)
  have hgm : ∀ v, AEStronglyMeasurable (g v) μ := fun v => by
    have hs : StronglyMeasurable fun z => v ⟨ind z, hind_le z⟩ := by
      have := (((SimpleFunc.nearestPtInd e N).map
        fun k => if h : k < N + 1 then v ⟨k, h⟩ else 0)).stronglyMeasurable
      refine (congr_arg StronglyMeasurable ?_).mp this
      funext z
      simp [hind, SimpleFunc.nearestPtInd_le]
    exact ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).aestronglyMeasurable_comp₂ hBm
      hs.aestronglyMeasurable).indicator hKm
  have hgp : ∀ v, MemLp (g v) p μ := fun v => by
    refine (memLp_indicator_const p hKm (|M| * ‖v‖) (Or.inr hKfin)).mono (hgm v) ?_
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ K
    · simp only [g, Set.indicator_of_mem hz]
      refine ((B z).le_opNorm _).trans ?_
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul ((hBM z (hKS hz)).trans (le_abs_self M)) (norm_le_pi_norm v _)
        (norm_nonneg _) (abs_nonneg M)
    · simp [g, hz]
  let L : (Fin (N + 1) → E) →ₗ[ℝ] Lp F p μ :=
    { toFun := fun v => (hgp v).toLp (g v)
      map_add' := fun v w => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ K <;> simp [g, hz]
      map_smul' := fun c v => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ K <;> simp [g, hz] }
  let ev : X →L[ℝ] Fin (N + 1) → E :=
    ContinuousLinearMap.pi fun k => LinearMap.mkContinuous
      ((LinearMap.proj (e (k : ℕ))).comp rep) C (fun x => hsup x _ (heS _))
  have : ProperSpace (Fin (N + 1) → E) := FiniteDimensional.proper ℝ _
  refine ⟨(LinearMap.toContinuousLinearMap L).comp ev,
    (isCompactOperator_of_locallyCompactSpace_rng (LinearMap.toContinuousLinearMap L)).comp_clm ev,
    ContinuousLinearMap.opNorm_le_bound _ hε.le fun x => ?_⟩
  -- the error, on `K` and off it
  set u : α → ℝ := K.indicator fun _ => |M| * (η' * ‖x‖) with hu
  set v : α → E := fun z => η • rep x z with hv
  have hev : ∀ z, ev x ⟨ind z, hind_le z⟩ = rep x (e (ind z)) := fun z => rfl
  have hpt : ∀ᵐ z ∂μ, ‖(T - (LinearMap.toContinuousLinearMap L).comp ev) x z‖ ≤
      u z + ‖v z‖ := by
    filter_upwards [hS, hT x, Lp.coeFn_sub (T x) (L (ev x)),
      (hgp (ev x)).coeFn_toLp] with z hzS hzT hzsub hzL
    change ‖(T x - L (ev x) : Lp F p μ) z‖ ≤ _
    rw [hzsub, Pi.sub_apply, hzT,
      show (L (ev x) : Lp F p μ) z = g (ev x) z from hzL]
    simp only [hv, norm_smul, Real.norm_of_nonneg hη0.le]
    by_cases hz : z ∈ K
    · simp only [g, hu, Set.indicator_of_mem hz, hev]
      rw [← map_sub]
      refine ((B z).le_opNorm _).trans ((mul_le_mul ((hBM z hzS).trans (le_abs_self M))
        (hdelta x z hzS _ (heS _) (hnear z hz)) (norm_nonneg _) (abs_nonneg M)).trans ?_)
      exact le_add_of_nonneg_right (by positivity)
    · simp only [g, hu, Set.indicator_of_notMem hz, sub_zero, zero_add]
      exact ((B z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hKB z hzS hz) (norm_nonneg _))
  rw [Lp.norm_def]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  have hum : AEStronglyMeasurable u μ := aestronglyMeasurable_const.indicator hKm
  have hvm : AEStronglyMeasurable (fun z => ‖v z‖) μ := ((hrepm x).const_smul η).norm
  refine (eLpNorm_mono_ae_real hpt).trans ((eLpNorm_add_le hum hvm Fact.out).trans ?_)
  have h1 : eLpNorm u p μ ≤ ENNReal.ofReal (ε / 2 * ‖x‖) := by
    refine (eLpNorm_indicator_const_le _ _).trans ?_
    rw [Real.enorm_eq_ofReal (by positivity), ← ENNReal.ofReal_toReal hKfin,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hmle : |M| * m ≤ (|M| + 1) * (m + 1) :=
      mul_le_mul (by linarith) (by linarith) hm0 (by positivity)
    calc |M| * (η' * ‖x‖) * (μ K).toReal ^ (1 / p.toReal)
        = (|M| * m) * (η' * ‖x‖) := by rw [hm]; ring
      _ ≤ ((|M| + 1) * (m + 1)) * (η' * ‖x‖) := by gcongr
      _ = ε / 2 * ‖x‖ := by rw [hη']; field_simp
  have h2 : eLpNorm (fun z => ‖v z‖) p μ ≤ ENNReal.ofReal (ε / 2 * ‖x‖) := by
    rw [eLpNorm_norm, hv, show (fun z => η • rep x z) = η • rep x from rfl,
      eLpNorm_const_smul]
    refine (mul_le_mul_right (hLp x) _).trans ?_
    rw [Real.enorm_eq_ofReal hη0.le, ← ENNReal.ofReal_mul hη0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc η * (C * ‖x‖) ≤ η * ((|C| + 1) * ‖x‖) := by
          gcongr
          linarith [le_abs_self C]
      _ = ε / 2 * ‖x‖ := by rw [hη]; field_simp
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  ring_nf

end

end FloerAnalysis
