/-
A Banach space covered by countably many ranges of Banach spaces is one of them.
-/
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Countable covers of a Banach space by ranges

If countably many continuous linear maps from Banach spaces have ranges that cover a Banach space,
one of them is onto, with preimages of controlled norm.  This is the factorisation theorem of
Grothendieck for maps into countable inductive limits, in the form of a lifting with bounds.

## Main results

* `BanachCover.exists_preimage_norm_le`: the controlled preimages.
-/

open Filter Metric Set
open scoped Topology

namespace BanachCover

variable {κ : Type*} [Countable κ] {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [CompleteSpace Z] {W : κ → Type*} [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
  [∀ j, CompleteSpace (W j)]

omit [CompleteSpace Z] [∀ j, CompleteSpace (W j)] [Countable κ] in
/-- If the closure of the image of a ball contains a ball, every point is half approximated by
the image of a controlled point. -/
theorem exists_approx_of_ball_subset {j : κ} (f : W j →L[ℝ] Z) {a : Z} {ε m : ℝ} (hε : 0 < ε)
    (h : ball a ε ⊆ closure (f '' ball 0 m)) :
    ∀ z, ∃ w, ‖f w - z‖ ≤ ‖z‖ / 2 ∧ ‖w‖ ≤ 4 * m / ε * ‖z‖ := by
  intro z
  rcases eq_or_ne z 0 with rfl | hz
  · exact ⟨0, by simp, by simp⟩
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  let d : ℝ := ε / (2 * ‖z‖)
  have hd : 0 < d := by positivity
  have hmem : a + d • z ∈ ball a ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hd.le]
    simp only [d]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hδ : 0 < ε / 8 := by linarith
  obtain ⟨_, ⟨x₁, hx₁, rfl⟩, h₁⟩ := Metric.mem_closure_iff.1 (h hmem) _ hδ
  obtain ⟨_, ⟨x₂, hx₂, rfl⟩, h₂⟩ := Metric.mem_closure_iff.1 (h (mem_ball_self hε)) _ hδ
  rw [mem_ball, dist_zero_right] at hx₁ hx₂
  refine ⟨d⁻¹ • (x₁ - x₂), ?_, ?_⟩
  · have e : f (d⁻¹ • (x₁ - x₂)) - z = d⁻¹ • ((f x₁ - (a + d • z)) - (f x₂ - a)) := by
      rw [map_smul, map_sub, smul_sub, smul_sub, smul_sub, smul_sub, smul_add, inv_smul_smul₀ hd.ne']
      abel
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hd.le]
    have hle : ‖(f x₁ - (a + d • z)) - (f x₂ - a)‖ ≤ ε / 4 :=
      (norm_sub_le _ _).trans (by
        rw [dist_comm, dist_eq_norm] at h₁ h₂
        linarith)
    refine (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hd.le)).trans (le_of_eq ?_)
    simp only [d]
    field_simp
    ring
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hd.le]
    refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith : ‖x₁‖ + ‖x₂‖ ≤ 2 * m))
      (inv_nonneg.2 hd.le)).trans (le_of_eq ?_)
    simp only [d]
    field_simp
    ring

/-- **Countably many ranges that cover a Banach space**: one map has preimages of controlled
norm. -/
theorem exists_preimage_norm_le (f : ∀ j, W j →L[ℝ] Z) (hf : ∀ z, ∃ j w, f j w = z) :
    ∃ (j : κ) (K : ℝ), 0 ≤ K ∧ ∀ z, ∃ w, f j w = z ∧ ‖w‖ ≤ K * ‖z‖ := by
  have hU : ⋃ p : κ × ℕ, closure (f p.1 '' ball (0 : W p.1) (p.2 : ℝ)) = univ := by
    refine eq_univ_of_forall fun z => ?_
    obtain ⟨j, w, rfl⟩ := hf z
    obtain ⟨m, hm⟩ := exists_nat_gt ‖w‖
    exact mem_iUnion.2 ⟨(j, m), subset_closure ⟨w, mem_ball_zero_iff.2 hm, rfl⟩⟩
  obtain ⟨⟨j, m⟩, a, ha⟩ := nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_closure) hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 ha)
  choose g hg1 hg2 using exists_approx_of_ball_subset (f j) hε hball
  let C : ℝ := 4 * m / ε
  have hC : 0 ≤ C := by positivity
  refine ⟨j, 2 * C, by positivity, fun z => ?_⟩
  let res : Z → Z := fun y => y - f j (g y)
  let r : ℕ → Z := fun i => res^[i] z
  have hr : ∀ i, ‖r i‖ ≤ ‖z‖ * (1 / 2) ^ i := fun i => by
    induction i with
    | zero => simp [r]
    | succ i ih =>
      simp only [r, Function.iterate_succ_apply', res] at ih ⊢
      rw [norm_sub_rev, pow_succ]
      exact (hg1 _).trans (by linarith)
  have hu : ∀ i, ‖g (r i)‖ ≤ C * ‖z‖ * (1 / 2) ^ i := fun i =>
    (hg2 _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hr i) hC)
  have hgs : HasSum (fun i => C * ‖z‖ * (1 / 2 : ℝ) ^ i) (C * ‖z‖ * 2) :=
    hasSum_geometric_two.mul_left _
  have hs : Summable fun i => g (r i) := Summable.of_norm_bounded hgs.summable hu
  refine ⟨∑' i, g (r i), ?_, (tsum_of_norm_bounded hgs hu).trans (le_of_eq (by ring))⟩
  have hpart : ∀ N, f j (∑ i ∈ Finset.range N, g (r i)) = z - r N := fun N => by
    induction N with
    | zero => simp [r]
    | succ N ih =>
      rw [Finset.sum_range_succ, map_add, ih]
      simp only [r, Function.iterate_succ_apply', res]
      abel
  have hlim : Tendsto r atTop (𝓝 0) := squeeze_zero_norm hr (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul ‖z‖)
  refine tendsto_nhds_unique (((f j).continuous.tendsto _).comp hs.hasSum.tendsto_sum_nat) ?_
  simpa [Function.comp_def, hpart] using tendsto_const_nhds.sub hlim

end BanachCover
