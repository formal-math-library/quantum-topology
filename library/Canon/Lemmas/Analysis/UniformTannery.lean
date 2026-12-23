/-
Tannery's theorem, uniformly in a parameter.
-/
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Tannery's theorem with a parameter

`tendstoUniformlyOn_tsum_of_dominated`: if the terms `F n x k` of a series converge as `n → ∞`,
uniformly for `x` in a set `S`, and are bounded there by a summable `bound k` that depends
neither on `n` nor on `x`, then the sums of the series converge uniformly on `S` to the sum of
the limits.
-/

open Filter Topology

/-- **Tannery's theorem, uniform version.** Let `F n x k` be a family in a complete normed group
such that, eventually in `n`, `‖F n x k‖ ≤ bound k` for all `x ∈ S` and all `k`, with `bound`
summable, and such that for every `k` the functions `x ↦ F n x k` tend to `x ↦ G x k` uniformly
on `S`. Then the sums `x ↦ ∑' k, F n x k` tend to `x ↦ ∑' k, G x k` uniformly on `S`. -/
theorem tendstoUniformlyOn_tsum_of_dominated {α β ι E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {F : ι → α → β → E} {G : α → β → E} {bound : β → ℝ} {S : Set α}
    {l : Filter ι} (hsum : Summable bound)
    (hF : ∀ᶠ n in l, ∀ x ∈ S, ∀ k, ‖F n x k‖ ≤ bound k)
    (hlim : ∀ k, TendstoUniformlyOn (fun n x => F n x k) (fun x => G x k) l S) :
    TendstoUniformlyOn (fun n x => ∑' k, F n x k) (fun x => ∑' k, G x k) l S := by
  rcases l.eq_or_neBot with rfl | hl
  · intro u _
    exact Filter.eventually_bot
  -- the limits obey the same bound
  have hG : ∀ x ∈ S, ∀ k, ‖G x k‖ ≤ bound k := by
    intro x hx k
    have h1 : Tendsto (fun n => F n x k) l (𝓝 (G x k)) := (hlim k).tendsto_at hx
    exact le_of_tendsto (tendsto_norm.comp h1) (hF.mono fun n h => h x hx k)
  -- the bounds hold along the product filter
  have hF' : ∀ᶠ q in l ×ˢ 𝓟 S, ∀ k, ‖F q.1 q.2 k‖ ≤ bound k ∧ ‖G q.2 k‖ ≤ bound k := by
    rw [Filter.eventually_prod_principal_iff]
    exact hF.mono fun n h x hx k => ⟨h x hx k, hG x hx k⟩
  -- Tannery's theorem for the differences, along the product filter
  have key : Tendsto (fun q : ι × α => ∑' k, (F q.1 q.2 k - G q.2 k)) (l ×ˢ 𝓟 S)
      (𝓝 (∑' _ : β, (0 : E))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k => 2 * bound k)
      (hsum.mul_left 2) ?_ ?_
    · intro k
      have h := tendstoUniformlyOn_iff_tendsto.mp (hlim k)
      have h2 : Tendsto (fun q : ι × α => F q.1 q.2 k - G q.2 k) (l ×ˢ 𝓟 S) (𝓝 0) := by
        have h3 := (uniformity_eq_comap_nhds_zero E) ▸ h
        rw [tendsto_comap_iff] at h3
        exact h3
      exact h2
    · exact hF'.mono fun q h k => by
        calc ‖F q.1 q.2 k - G q.2 k‖ ≤ ‖F q.1 q.2 k‖ + ‖G q.2 k‖ := norm_sub_le _ _
          _ ≤ bound k + bound k := add_le_add (h k).1 (h k).2
          _ = 2 * bound k := by ring
  rw [tsum_zero] at key
  rw [tendstoUniformlyOn_iff_tendsto, uniformity_eq_comap_nhds_zero E, tendsto_comap_iff]
  refine key.congr' ?_
  refine hF'.mono fun q h => ?_
  have s1 : Summable fun k => F q.1 q.2 k :=
    (hsum.of_norm_bounded fun k => (h k).1)
  have s2 : Summable fun k => G q.2 k :=
    (hsum.of_norm_bounded fun k => (h k).2)
  simp only [Function.comp_apply]
  rw [s1.tsum_sub s2]
