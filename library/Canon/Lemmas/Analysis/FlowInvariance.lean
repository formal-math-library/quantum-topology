/-
Closed sets to which a Lipschitz vector field is tangent are invariant under its solutions.
-/
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Invariance of closed sets under subtangent vector fields

Let `v` be a Lipschitz vector field on a real normed space in which closed balls are compact, and
let `S` be a closed set such that through every point `q` of `S` a curve starts that stays in `S`
for a short time and has velocity `v q` (the field is *subtangent* to `S`).  Then a solution of
`v` that starts in `S` stays in `S` for all later times (theorems of Nagumo and of Bony and
Brezis).

The distance `d t` from the solution to `S` satisfies `d' ≤ K d` in the sense of the lower right
Dini derivative, where `K` is the Lipschitz constant, and Grönwall's inequality gives `d = 0`.

## Main result

* `FlowInvariance.mem_of_subtangent`: the invariance theorem.
-/

open Set Filter Topology Metric Asymptotics
open scoped NNReal

namespace FlowInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Invariance of a closed set under a subtangent Lipschitz field.**  Let `v` be a Lipschitz
vector field and `S` a closed set such that from every point `q` of `S` a curve starts that stays
in `S` for a short time and has velocity `v q` at `q`.  Then every solution `x` of the field on
`[0, T]` that starts in `S` stays in `S`. -/
theorem mem_of_subtangent [ProperSpace E] {v : E → E} {K : ℝ≥0} (hK : LipschitzWith K v)
    {S : Set E} (hS : IsClosed S)
    (htan : ∀ q ∈ S, ∃ γ : ℝ → E, γ 0 = q ∧ (∀ᶠ s in 𝓝[>] 0, γ s ∈ S) ∧
      HasDerivWithinAt γ (v q) (Ici 0) 0)
    {x : ℝ → E} {T : ℝ} (hxc : ContinuousOn x (Icc 0 T))
    (hx : ∀ t ∈ Ico 0 T, HasDerivWithinAt x (v (x t)) (Ici t) t) (h0 : x 0 ∈ S) :
    ∀ t ∈ Icc 0 T, x t ∈ S := by
  have hne : S.Nonempty := ⟨x 0, h0⟩
  set d : ℝ → ℝ := fun t => infDist (x t) S with hd
  have hdc : ContinuousOn d (Icc 0 T) :=
    (continuous_infDist_pt S).comp_continuousOn hxc
  have hd0 : d 0 ≤ 0 := by
    rw [hd]
    simp only
    rw [(hS.mem_iff_infDist_zero hne).1 h0]
  have key : ∀ t ∈ Ico 0 T, ∀ r, (K : ℝ) * d t < r →
      ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (d z - d t) < r := by
    intro t ht r hr
    obtain ⟨y, hyS, hy⟩ := hS.exists_infDist_eq_dist hne (x t)
    obtain ⟨γ, hγ0, hγS, hγ⟩ := htan y hyS
    set c : ℝ := (r - K * d t) / 2 with hc
    have hcpos : 0 < c := by rw [hc]; linarith
    -- the two error terms
    have h1 : ∀ᶠ z in 𝓝[>] t, ‖x z - x t - (z - t) • v (x t)‖ ≤ c / 2 * ‖z - t‖ := by
      have := (hx t ht).isLittleO.def (half_pos hcpos)
      exact nhdsWithin_mono t Ioi_subset_Ici_self this
    have htend : Tendsto (fun z : ℝ => z - t) (𝓝[>] t) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun z : ℝ => z - t) (𝓝 t) (𝓝 (t - t)) :=
          (continuous_id.sub continuous_const).tendsto t
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz
        exact sub_pos.2 (mem_Ioi.1 hz)
    have h2 : ∀ᶠ z in 𝓝[>] t, ‖γ (z - t) - γ 0 - (z - t - 0) • v y‖ ≤ c / 2 * ‖z - t - 0‖ := by
      have hlo := hγ.isLittleO.def (half_pos hcpos)
      exact htend.eventually (nhdsWithin_mono 0 Ioi_subset_Ici_self hlo)
    have h3 : ∀ᶠ z in 𝓝[>] t, γ (z - t) ∈ S := htend.eventually hγS
    refine Eventually.frequently ?_
    filter_upwards [h1, h2, h3, self_mem_nhdsWithin] with z hz1 hz2 hzS hzt
    have hh : 0 < z - t := sub_pos.2 hzt
    rw [sub_zero] at hz2
    rw [Real.norm_of_nonneg hh.le] at hz1 hz2
    have hdz : d z ≤ dist (x z) (γ (z - t)) := infDist_le_dist_of_mem hzS
    have hdt : d t = ‖x t - y‖ := by rw [← dist_eq_norm]; exact hy
    have hsplit : x z - γ (z - t) = (x z - x t - (z - t) • v (x t)) + (x t - y) +
        (z - t) • (v (x t) - v y) - (γ (z - t) - γ 0 - (z - t) • v y) := by
      rw [hγ0, smul_sub]
      abel
    have hv : ‖v (x t) - v y‖ ≤ K * d t := by
      rw [hdt, ← dist_eq_norm, ← dist_eq_norm]
      exact hK.dist_le_mul _ _
    have hbound : dist (x z) (γ (z - t)) ≤ c / 2 * (z - t) + d t + (z - t) * (K * d t) +
        c / 2 * (z - t) := by
      rw [dist_eq_norm, hsplit]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_add₃_le).trans
        (add_le_add (add_le_add hz1 hdt.ge) ?_)) hz2)
      rw [norm_smul, Real.norm_of_nonneg hh.le]
      exact mul_le_mul_of_nonneg_left hv hh.le
    have hfin : d z - d t ≤ (z - t) * (K * d t + c) := by
      have := hdz.trans hbound
      nlinarith
    calc (z - t)⁻¹ * (d z - d t) ≤ (z - t)⁻¹ * ((z - t) * (K * d t + c)) :=
          mul_le_mul_of_nonneg_left hfin (inv_nonneg.2 hh.le)
      _ = K * d t + c := by field_simp
      _ < r := by rw [hc]; linarith
  intro t ht
  have hle := le_gronwallBound_of_liminf_deriv_right_le (f := d) (f' := fun t => K * d t)
    (δ := 0) (K := K) (ε := 0) hdc key hd0 (fun s _ => by simp) t ht
  rw [gronwallBound_ε0_δ0] at hle
  exact (hS.mem_iff_infDist_zero hne).2 (le_antisymm hle infDist_nonneg)

end FlowInvariance
