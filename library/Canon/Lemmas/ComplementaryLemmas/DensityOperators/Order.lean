/-
The order of the transposes of differential operators on densities.
-/
import Canon.DerivedGeometry.DifferentialOperator
import Canon.Lemmas.ComplementaryLemmas.DensityOperators.Transposition
import Mathlib.Analysis.Analytic.Uniqueness

/-!
# Transposes of differential operators are differential operators

On a connected open set the transpose of a differential operator is a differential operator of
finite order on densities, in Grothendieck's sense.
-/

universe u

open scoped Manifold Topology ContDiff
open TopologicalSpace Set Module MulOpposite DerivedGeometry

noncomputable section

namespace ComplementaryLemmas.DensityOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type u} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ω M] [I.Boundaryless]

/-- **The identity theorem for densities**: on a connected open set a density is determined by its
restriction to a smaller nonempty open set. -/
theorem densityRestrict_injective {U W : Opens M} (hU : IsPreconnected (U : Set M)) (h : W ≤ U)
    (hW : (W : Set M).Nonempty) : Function.Injective (densityRestrict I h) := by
  refine (injective_iff_map_eq_zero _).2 fun s hs => ?_
  obtain ⟨x, hx⟩ := hW
  let u : Set M := {y | ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ U, s.1 ⟨z, hz⟩ = 0}
  have hsub : (U : Set M) ⊆ u := by
    refine hU.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨x, h hx, ?_⟩ ?_
    · filter_upwards [W.isOpen.mem_nhds hx] with z hz _
      exact congrArg (fun s => s.1 ⟨z, hz⟩) hs
    rintro y ⟨hyc, hyU⟩
    let V : Opens M := U ⊓ ⟨_, (chartAt H y).open_source⟩
    have hV : (V : Set M) ⊆ (chartAt H y).source := inter_subset_right
    have hyV : y ∈ V := ⟨hyU, mem_chart_source H y⟩
    let c := chartCoeff I y hV (densityRestrict I inf_le_left s)
    obtain ⟨r, hr, hFr⟩ := (analyticAt_chartRep I c hyV (hV hyV)).exists_ball_analyticOnNhd
    have hN : (V : Set M) ∩ extChartAt I y ⁻¹' Metric.ball (extChartAt I y y) r ∈ 𝓝 y :=
      Filter.inter_mem (V.isOpen.mem_nhds hyV)
        (continuousAt_extChartAt y (Metric.ball_mem_nhds _ hr))
    obtain ⟨y', ⟨hy'V, hy'B⟩, hy'u⟩ := mem_closure_iff_nhds.1 hyc _ hN
    have hev : chartRep I y c.1 =ᶠ[𝓝 (extChartAt I y y')] 0 := by
      have hys : y' ∈ (extChartAt I y).source := by rw [extChartAt_source]; exact hV hy'V
      have hc := (continuousAt_extChartAt_symm'' ((extChartAt I y).map_source hys)).tendsto
      rw [(extChartAt I y).left_inv hys] at hc
      filter_upwards [hc.eventually hy'u] with z hz
      rw [chartRep]
      split_ifs with hzV
      · rw [chartCoeff_apply]
        change s.1 ⟨_, hzV.1⟩ * _ = 0
        rw [hz hzV.1, zero_mul]
      · rfl
    have hz := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hFr
      (convex_ball _ _).isPreconnected hy'B hev
    filter_upwards [hN] with z ⟨hzV, hzB⟩ hzU
    have h1 := hz hzB
    rw [chartRep_extChartAt I c.1 ⟨z, hzV⟩ (hV hzV), chartCoeff_apply, Pi.zero_apply] at h1
    exact (mul_eq_zero.1 h1).resolve_right
      (Complex.ofReal_ne_zero.2 (jacobian_ne_zero I (hV hzV) (mem_chart_source H z)))
  exact Subtype.ext (funext fun y => (hsub y.2).self_of_nhds y.2)

/-- The order of a differential operator on densities can be read on a smaller open set. -/
theorem isDifferentialOperatorLE_of_restrict {U W : Opens M} (hU : IsPreconnected (U : Set M))
    (h : W ≤ U) (hW : (W : Set M).Nonempty) (n : ℕ) :
    ∀ (P : Module.End ℂ (densitySections I M U)) (Q : Module.End ℂ (densitySections I M W)),
      (∀ s, densityRestrict I h (P s) = Q (densityRestrict I h s)) →
      IsDifferentialOperatorLE (realAnalyticSubalgebra I M W) n Q →
      IsDifferentialOperatorLE (realAnalyticSubalgebra I M U) n P := by
  induction n with
  | zero =>
    intro P Q hPQ hQ a s
    apply densityRestrict_injective I hU h hW
    rw [hPQ]
    exact (hQ (realAnalyticRestrict h a) _).trans
      (congrArg (realAnalyticRestrict h a • ·) (hPQ s)).symm
  | succ n ih =>
    intro P Q hPQ hQ a
    refine ih _ (scalarCommutator Q (realAnalyticRestrict h a)) (fun s => ?_) (hQ _)
    rw [scalarCommutator_apply, scalarCommutator_apply, map_sub, hPQ]
    exact congrArg (_ - realAnalyticRestrict h a • ·) (hPQ s)

/-- The transpose of a partial derivative applied to the product of a function and a density. -/
theorem transposeDeriv_smul (p : M) {V : Opens M} (hV : (V : Set M) ⊆ (chartAt H p).source)
    (i : Fin (finrank ℝ E)) (a : realAnalyticSubalgebra I M V) (s : densitySections I M V) :
    transposeDeriv I p hV i (a • s) =
      a • transposeDeriv I p hV i s - coordDeriv I p hV i a • s := by
  have h (b : realAnalyticSubalgebra I M V) (t : densitySections I M V) :
      chartCoeff I p hV (b • t) = b * chartCoeff I p hV t := map_smul _ b t
  apply (chartCoeff I p hV).injective
  rw [map_sub, h, h, chartCoeff_transposeDeriv, chartCoeff_transposeDeriv, h, Derivation.leibniz,
    smul_eq_mul, smul_eq_mul]
  ring

/-- The transpose of a partial derivative has order at most one. -/
theorem isDifferentialOperatorLE_transposeDeriv (p : M) {V : Opens M}
    (hV : (V : Set M) ⊆ (chartAt H p).source) (i : Fin (finrank ℝ E)) :
    IsDifferentialOperatorLE (realAnalyticSubalgebra I M V) 1 (transposeDeriv I p hV i) := by
  intro a b s
  change transposeDeriv I p hV i (a • b • s) - a • transposeDeriv I p hV i (b • s) =
    b • (transposeDeriv I p hV i (a • s) - a • transposeDeriv I p hV i s)
  have h : coordDeriv I p hV i a • b • s = b • coordDeriv I p hV i a • s :=
    Subtype.ext (funext fun y => mul_left_comm ((coordDeriv I p hV i a).1 y) (b.1 y) (s.1 y))
  rw [transposeDeriv_smul I p hV i a (b • s), transposeDeriv_smul I p hV i a s,
    sub_sub_cancel_left, sub_sub_cancel_left, smul_neg, h]

/-- In a chart, transposes have finite order. -/
theorem exists_isDifferentialOperatorLE_of_mem {p : M} {W : Opens M}
    (hW : (W : Set M) ⊆ (chartAt H p).source)
    {z : analyticEndomorphisms I M W × (densityEndomorphisms I W)ᵐᵒᵖ} (hz : z ∈ chartPairs I p hW) :
    ∃ n, IsDifferentialOperatorLE (realAnalyticSubalgebra I M W) n (z.2.unop.1 ⟨W, le_rfl⟩) := by
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    rcases hz with ⟨a, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨0, IsDifferentialOperatorLE.lsmul a⟩
    · exact ⟨1, isDifferentialOperatorLE_transposeDeriv I p hW i⟩
  | algebraMap c => exact ⟨0, fun a s => smul_comm c a s⟩
  | add z w _ _ hz hw =>
    obtain ⟨m, hm⟩ := hz
    obtain ⟨n, hn⟩ := hw
    exact ⟨max m n, (hm.mono (le_max_left m n)).add (hn.mono (le_max_right m n))⟩
  | mul z w _ _ hz hw =>
    obtain ⟨m, hm⟩ := hz
    obtain ⟨n, hn⟩ := hw
    exact ⟨n + m, hn.comp hm⟩

/-- **On a connected open set the transpose of a differential operator has finite order**, in
Grothendieck's sense. -/
theorem exists_isDifferentialOperatorLE_transpose {U : Opens M} (hU : IsPreconnected (U : Set M))
    (P : differentialOperatorSections I M U) : ∃ n, IsDifferentialOperatorLE
      (realAnalyticSubalgebra I M U) n ((transpose I U P).unop.1 ⟨U, le_rfl⟩) := by
  rcases (U : Set M).eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · exact ⟨0, fun a s => Subtype.ext (funext fun y => (h0.subset y.2).elim)⟩
  · obtain ⟨W, hW, hWx, hxW, h⟩ := isTransposed_transpose I P x hx
    obtain ⟨n, hn⟩ := exists_isDifferentialOperatorLE_of_mem I hWx h
    exact ⟨n, isDifferentialOperatorLE_of_restrict I hU hW ⟨x, hxW⟩ n _ _
      (fun s => ((transpose I U P).unop.2 ⟨U, le_rfl⟩ ⟨W, hW⟩ hW s).symm) hn⟩

end ComplementaryLemmas.DensityOperators
