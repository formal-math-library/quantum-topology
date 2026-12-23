/-
Heights in the coordinates near a closed orbit for a sequence of structures.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.VerticalCharts

/-!
# Heights near a closed orbit

In the coordinates near the cylinder over a closed orbit the height differs by a bounded amount from
a positive multiple of the first coordinate.  For a convergent sequence of structures the multiples
and the bounds do not depend on the structure.

## Main results

* `EmbeddedContact.Ends.TendstoChart.exists_forall_height`
-/

open Filter FarFloer.Taubes Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {σ : ℤˣ} {C U : Set M} {θ : ℝ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {K' : ℕ → ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}
  {Φ' : ℕ → ℝ × ℝ × ℂ → ℝ × M}

/-- **Heights in the coordinates** and in the product are large at the same time, uniformly. -/
theorem TendstoChart.exists_forall_height (h : TendstoChart α J σ C θ U K Φ α' X' K' Φ') (H : ℝ) :
    ∃ S : ℝ, ∀ᶠ n in atTop, ∀ p : ℝ × ℝ × ℂ, ‖p.2.2‖ < 1 / 2 →
      (S < p.1 → H < (σ : ℤ) * (Φ' n p).1) ∧ (S < (σ : ℤ) * (Φ' n p).1 → H < p.1) := by
  set c := (σ : ℤ) * (Φ (1, 0, 0)).1
  have hc : 0 < c := h.toIsFibredChart.map_add_height.1
  have h1 : Tendsto (fun n => (σ : ℤ) * (Φ' n (1, 0, 0)).1) atTop (𝓝 c) := by
    have h1 := (h.tendsto (1, 0, 0) (by simp)).comp (tendsto_id.prodMk tendsto_const_nhds)
    exact ((continuous_fst.tendsto _).comp h1).const_mul _
  -- a bound for the heights at the beginning of the chart
  set K₀ : Set (ℝ × ℝ × ℂ) := {0} ×ˢ Icc 0 1 ×ˢ closedBall 0 (1 / 2)
  have hK₀ : IsCompact K₀ :=
    isCompact_singleton.prod (isCompact_Icc.prod (isCompact_closedBall 0 _))
  obtain ⟨B, hB⟩ := hK₀.exists_bound_of_continuousOn (f := fun p => (Φ p).1)
    h.contMDiff.continuous.fst.continuousOn
  have h2 : ∀ᶠ q : ℕ × ℝ × ℝ × ℂ in atTop ×ˢ 𝓝ˢ K₀, |(Φ' q.1 q.2).1| < B + 1 := by
    refine hK₀.mem_prod_nhdsSet_of_forall fun p hp => ?_
    have hp1 : ‖p.2.2‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hp.2.2
    exact ((continuous_fst.tendsto _).comp (h.tendsto p (by linarith))).abs.eventually_lt_const
      ((hB p hp).trans_lt (lt_add_one B))
  have h3 := eventually_prod_principal_iff.1 (h2.filter_mono
    (prod_mono_right atTop principal_le_nhdsSet))
  refine ⟨2 * (|H| + |B + 1|) / c + (2 * c * |H| + |B + 1|), ?_⟩
  filter_upwards [h1.eventually_const_lt (half_lt_self hc), h1.eventually_lt_const
    (lt_two_mul_self hc), h3] with n hn1 hn2 hn3 p hp
  set c' := (σ : ℤ) * (Φ' n (1, 0, 0)).1
  have h4 : |(σ : ℤ) * (Φ' n p).1 - c' * p.1| < |B + 1| := by
    have h5 : Function.Periodic (fun t => (Φ' n (0, t, p.2.2)).1) 1 := fun t => by
      simpa using congrArg Prod.fst ((h.forall_isFibredChart n).map_add_one (0, t, p.2.2))
    obtain ⟨t, ht, h6⟩ := h5.exists_mem_Ico₀ one_pos p.2.1
    have h7 := hn3 (0, t, p.2.2) ⟨rfl, Ico_subset_Icc_self ht, mem_closedBall_zero_iff.2 hp.le⟩
    have h8 : (Φ' n p).1 = (Φ' n (0, p.2)).1 + (Φ' n (1, 0, 0)).1 * p.1 := by
      have h8 := congrArg Prod.fst ((h.forall_isFibredChart n).map_add_height.2 p.1 (0, p.2))
      rwa [show ((0 : ℝ), p.2) + (p.1, 0, 0) = p by ext <;> simp] at h8
    have h9 : |((σ : ℤ) : ℝ)| = 1 := by exact_mod_cast Int.isUnit_iff_abs_eq.1 σ.isUnit
    rw [h8, mul_add, ← mul_assoc, add_sub_cancel_right, abs_mul, h9, one_mul]
    exact (h6 ▸ h7).trans_le (le_abs_self _)
  obtain ⟨h5, h6⟩ := abs_lt.1 h4
  have h7 : 0 ≤ 2 * (|H| + |B + 1|) / c := by positivity
  have h8 : 0 ≤ 2 * c * |H| + |B + 1| := by positivity
  have h9 := le_abs_self H
  constructor
  · intro h10
    have h11 : 2 * (|H| + |B + 1|) / c < p.1 := by linarith
    rw [div_lt_iff₀ hc] at h11
    nlinarith
  · intro h10
    have h11 : 2 * c * |H| < c' * p.1 := by linarith
    by_contra! h12
    have h13 : c' * p.1 ≤ c' * |H| := mul_le_mul_of_nonneg_left (h12.trans h9) (by linarith)
    have h14 : c' * |H| ≤ 2 * c * |H| := mul_le_mul_of_nonneg_right hn2.le (abs_nonneg H)
    linarith

end EmbeddedContact.Ends
