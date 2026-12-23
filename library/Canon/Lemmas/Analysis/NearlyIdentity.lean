/-
Surjectivity of open maps that tend to the identity at the edge of their domain.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Maps nearly the identity

A continuous map of a connected open set into itself with open image which moves each point by no
more than a bounded continuous function vanishing outside the set is onto: its image is closed in
the set.

## Main result

* `surjOn_of_nearly_id`: surjectivity.
-/

open Set Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An open continuous self-map of a connected open set which tends to the identity at the edge,
with bounded displacement, is onto. -/
theorem surjOn_of_nearly_id {U : Set E} (hU : IsPreconnected U) (hne : U.Nonempty) {f : E → E}
    (hmaps : MapsTo f U U) (hopen : IsOpen (f '' U)) (hc : ContinuousOn f U) (hUo : IsOpen U)
    {φ : E → ℝ} (hφ : Continuous φ) (hφ0 : ∀ x ∉ U, φ x = 0) {C : ℝ} (hC : ∀ x, φ x ≤ C)
    (hmove : ∀ x ∈ U, ‖f x - x‖ ≤ φ x) : SurjOn f U U := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  intro y hy
  by_contra hyn
  set A := f '' U
  have hclosed : ∀ y ∈ U, y ∈ closure A → y ∈ A := by
    intro y hy hyA
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hyA
    choose x hx hxu using hu
    have hb : Bornology.IsBounded (range x) := by
      obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto u hlim)
      refine isBounded_iff_forall_norm_le.2 ⟨R + C, ?_⟩
      rintro _ ⟨n, rfl⟩
      have := (norm_le_norm_sub_add (x n) (f (x n)))
      rw [norm_sub_rev, hxu n] at this
      have := hmove _ (hx n)
      rw [hxu n] at this
      linarith [hR _ (mem_range_self n), hC (x n)]
    obtain ⟨x₀, -, ψ, hψ, hψlim⟩ := tendsto_subseq_of_bounded hb (fun n => mem_range_self n)
    by_cases hx₀ : x₀ ∈ U
    · refine ⟨x₀, hx₀, tendsto_nhds_unique
        ((hc.continuousAt (hUo.mem_nhds hx₀)).tendsto.comp hψlim) ?_⟩
      simpa [Function.comp_def, hxu] using hlim.comp hψ.tendsto_atTop
    · have h1 : Tendsto (fun n => ‖f (x (ψ n)) - x (ψ n)‖) atTop (𝓝 ‖y - x₀‖) := by
        simp only [hxu]
        exact ((hlim.comp hψ.tendsto_atTop).sub hψlim).norm
      have h2 := le_of_tendsto_of_tendsto' h1 ((hφ.tendsto x₀).comp hψlim)
        fun n => hmove _ (hx (ψ n))
      rw [hφ0 x₀ hx₀] at h2
      exact absurd (sub_eq_zero.1 (norm_le_zero_iff.1 h2) ▸ hy) hx₀
  obtain ⟨x₁, hx₁⟩ := hne
  obtain ⟨p, hpU, hpA, hpc⟩ := hU A (closure A)ᶜ hopen isClosed_closure.isOpen_compl
    (fun z hz => (em (z ∈ closure A)).imp (hclosed z hz) id)
    ⟨f x₁, hmaps hx₁, x₁, hx₁, rfl⟩ ⟨y, hy, fun hcl => hyn (hclosed y hy hcl)⟩
  exact hpc (subset_closure hpA)
