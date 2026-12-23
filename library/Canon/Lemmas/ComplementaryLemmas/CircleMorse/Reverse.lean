/-
Morse–Smale pairs with the flow reversed, and the stratification with one stratum.
-/
import Canon.Geometry.Manifold.MorseTheory.Choices
import Mathlib.Geometry.Manifold.IntegralCurve.Transform

/-!
# Reversed flows and trivial stratifications

The condition of being Morse–Smale does not change if the function and its gradient change their
signs.  A manifold is a Whitney stratification of itself with one stratum.
-/

universe u

open Set Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.CircleMorse

section Reverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {p : M}

/-- The points that come from `p` flow to `p` along the opposite field. -/
theorem flowLimitSet_atBot_subset :
    flowLimitSet I v p atBot (Iic 0) ⊆ flowLimitSet I (-v) p atTop (Ici 0) := by
  rintro y ⟨γ, hγ, rfl, hlim⟩
  have h := hγ.comp_mul (-1)
  rw [neg_one_smul] at h
  refine ⟨_, h.mono fun t (ht : 0 ≤ t) => ?_, by simp, ?_⟩
  · simpa using ht
  · refine hlim.comp ?_
    simpa using tendsto_neg_atTop_atBot

/-- The points that flow to `p` come from `p` along the opposite field. -/
theorem flowLimitSet_atTop_subset :
    flowLimitSet I v p atTop (Ici 0) ⊆ flowLimitSet I (-v) p atBot (Iic 0) := by
  rintro y ⟨γ, hγ, rfl, hlim⟩
  have h := hγ.comp_mul (-1)
  rw [neg_one_smul] at h
  refine ⟨_, h.mono fun t (ht : t ≤ 0) => ?_, by simp, ?_⟩
  · simpa using ht
  · refine hlim.comp ?_
    simpa using tendsto_neg_atBot_atTop

theorem flowLimitSet_neg_atBot :
    flowLimitSet I (-v) p atBot (Iic 0) = flowLimitSet I v p atTop (Ici 0) :=
  (flowLimitSet_atBot_subset.trans_eq (by rw [neg_neg])).antisymm flowLimitSet_atTop_subset

theorem flowLimitSet_neg_atTop :
    flowLimitSet I (-v) p atTop (Ici 0) = flowLimitSet I v p atBot (Iic 0) :=
  (flowLimitSet_atTop_subset.trans_eq (by rw [neg_neg])).antisymm flowLimitSet_atBot_subset

/-- The opposite function with the opposite field is Morse–Smale too. -/
theorem isMorseSmaleOn_neg {K : Set M} {f : M → ℝ} (h : IsMorseSmaleOn I K f v) :
    IsMorseSmaleOn I K (-f) (-v) := by
  have hf (x : M) : mfderiv I 𝓘(ℝ, ℝ) (-f) x = 0 ↔ mfderiv I 𝓘(ℝ, ℝ) f x = 0 := by
    rw [mfderiv_neg]
    exact neg_eq_zero
  refine ⟨fun p hp hc => ?_, fun p hp q hq hpc hqc y hy hyp hyq => ?_⟩
  · have e : fderiv ℝ ((-f) ∘ (extChartAt I p).symm) = -fderiv ℝ (f ∘ (extChartAt I p).symm) :=
      funext fun x => fderiv_neg
    intro a b hab
    rw [e, fderiv_neg] at hab
    exact h.1 p hp ((hf p).1 hc) (neg_injective hab)
  · rw [flowLimitSet_neg_atBot] at hyp ⊢
    rw [flowLimitSet_neg_atTop] at hyq ⊢
    rw [sup_comm]
    exact h.2 q hq p hp ((hf q).1 hqc) ((hf p).1 hpc) y hy hyq hyp

end Reverse

section Stratum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]

/-- A manifold modelled on `E` keeps its charts when it is read as a space modelled on `E` anew. -/
theorem boundarylessCharts_eq [h : ChartedSpace E M] : boundarylessCharts 𝓘(ℝ, E) M = h := by
  have e (e : OpenPartialHomeomorph M E) : e.transHomeomorph (𝓘(ℝ, E)).toHomeomorph = e := by
    ext <;> rfl
  ext1
  · exact (image_congr fun e' _ => e e').trans (image_id' _)
  · exact funext fun x => e _

end Stratum

/-- The Whitney stratification of a manifold with one stratum. -/
def oneStratum (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Type u)
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M] [Nonempty M] :
    CpWhitneyStratification ℝ E 1 M PUnit.{u + 1} where
  strat _ := .unit
  surjective_strat _ := ⟨Classical.arbitrary M, rfl⟩
  locallyFinite := locallyFinite_of_finite _
  isLocallyClosed _ := by simpa using isClosed_univ.isLocallyClosed
  frontier_axiom _ := ⟨univ, by simp⟩
  isSubmanifold _ y _ := ⟨0, chartAt E y, IsManifold.chart_mem_maximalAtlas y, mem_chart_source E y,
    ⊤, by simp, by simpa using (chartAt E y).image_source_eq_target⟩
  one_le := le_rfl
  whitney _ _ h := (h rfl).elim

/-- The stratification with one stratum measures small levels for the empty set. -/
theorem isConormalOfStratification_empty {S : AnalyticManifoldSetSystem.{u}} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type u}
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ω M] [Nonempty M]
    (hS : univ ∈ S 𝓘(ℝ, E) M) : IsConormalOfStratification S 𝓘(ℝ, E) (∅ : Set M)
      (conicalLagrangian 𝓘(ℝ, E) fun α => (oneStratum E M).strat ⁻¹' {α}) := by
  unfold IsConormalOfStratification
  rw [boundarylessCharts_eq]
  exact ⟨PUnit, oneStratum E M, fun α => by simpa [oneStratum] using hS, ⟨∅, by simp⟩, rfl⟩

end ComplementaryLemmas.CircleMorse
