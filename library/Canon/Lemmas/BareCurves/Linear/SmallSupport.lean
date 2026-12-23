/-
Linear maps on spaces of fields and forms on a compact surface that vanish locally.
-/
import Canon.Lemmas.BareCurves.Linear.ChartForms
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Linear maps that vanish locally

A linear map on a space of functions on a compact surface that is closed under multiplication with
smooth functions vanishes if it vanishes on the functions with small support.

## Main results

* `BareCurves.exists_finset_sum_eq_one`: finitely many smooth functions with small supports add up
  to one on a closed set.
* `BareCurves.map_eq_zero_of_forall_exists_nhds`: linear maps that vanish locally vanish.
-/

open Manifold Set SkeinCount
open scoped ContDiff Topology

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [CompactSpace S]

/-- **A finite partition of unity.** Finitely many smooth functions with small supports add up to
one on a closed set. -/
theorem exists_finset_sum_eq_one {K : Set S} (hK : IsClosed K) {N : S → Set S}
    (hN : ∀ p ∈ K, N p ∈ 𝓝 p) : ∃ (t : Finset K) (χ : K → S → ℝ),
      (∀ p, ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ (χ p)) ∧ (∀ p, tsupport (χ p) ⊆ N p) ∧
        ∀ q ∈ K, ∑ p ∈ t, χ p q = 1 := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) hK
    (fun p : K => interior (N p)) (fun _ => isOpen_interior) fun p hp =>
      mem_iUnion.2 ⟨⟨p, hp⟩, mem_interior_iff_mem_nhds.2 (hN p hp)⟩
  have hfin := ρ.locallyFinite.finite_nonempty_of_compact
  refine ⟨hfin.toFinset, fun p => ρ p, fun p => (ρ p).contMDiff,
    fun p => (hρ p).trans interior_subset, fun q hq => ?_⟩
  rw [← ρ.sum_eq_one hq, finsum_eq_sum_of_support_subset (fun p => ρ p q)
    fun p hp => hfin.mem_toFinset.2 ⟨q, hp⟩]

/-- **Linear maps that vanish locally vanish.** -/
theorem map_eq_zero_of_forall_exists_nhds {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [AddCommGroup V] [Module ℝ V] {P : Submodule ℝ (S → F)}
    (hP : ∀ χ : S → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ χ → ∀ f ∈ P, (fun p => χ p • f p) ∈ P)
    {T : P →ₗ[ℝ] V} {f : P}
    (hf : ∀ p ∈ tsupport f.1, ∃ N ∈ 𝓝 p, ∀ g : P, tsupport g.1 ⊆ N → T g = 0) : T f = 0 := by
  choose! N hN hT using hf
  obtain ⟨t, χ, hχ, ht, hsum⟩ := exists_finset_sum_eq_one (isClosed_tsupport f.1) hN
  have h : f = ∑ p ∈ t, ⟨_, hP (χ p) (hχ p) f.1 f.2⟩ := by
    refine Subtype.ext (funext fun q => ?_)
    rw [Submodule.coe_sum, Finset.sum_apply, ← Finset.sum_smul]
    by_cases hq : q ∈ tsupport f.1
    · rw [hsum q hq, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hq, smul_zero]
  rw [h, map_sum]
  exact Finset.sum_eq_zero fun p _ => hT p p.2 _
    ((tsupport_smul_subset_left (χ p) f.1).trans (ht p))

end BareCurves
