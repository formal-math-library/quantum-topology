/-
Partitions of unity by squares on an open set.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Partitions by squares

An open cover of an open set in a finite-dimensional space has subordinate smooth functions whose
squares sum to one.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

/-- An open cover of an open set in a finite-dimensional space has subordinate smooth functions,
locally finite in number, whose squares sum to `1`. -/
theorem IsOpen.exists_square_partition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Set E} (hD : IsOpen D) {ι : Type*} {U : ι → Set E}
    (hU : ∀ a, IsOpen (U a)) (hDU : D ⊆ ⋃ a, U a) :
    ∃ σ : ι → E → ℝ, (∀ a, ContDiffOn ℝ ∞ (σ a) D) ∧ ∀ x ∈ D, ∃ F : Finset ι,
      (∀ a ∈ F, x ∈ U a) ∧ ∀ᶠ y in 𝓝 x, (∀ a ∉ F, σ a y = 0) ∧ ∑ a ∈ F, σ a y ^ 2 = 1 := by
  let M : TopologicalSpace.Opens E := ⟨D, hD⟩
  have : LocallyCompactSpace M := hD.locallyCompactSpace
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) (isClosed_univ (X := M))
    (fun a => Subtype.val ⁻¹' U a) (fun a => (hU a).preimage continuous_subtype_val)
    (fun x _ => by
      obtain ⟨a, ha⟩ := mem_iUnion.1 (hDU x.2)
      exact mem_iUnion.2 ⟨a, ha⟩)
  classical
  let r : ι → E → ℝ := fun a y => if h : y ∈ D then ρ a ⟨y, h⟩ else 0
  have hr : ∀ a (y : M), r a y = ρ a y := fun a y => dif_pos y.2
  have hrs : ∀ a, ∀ x ∈ D, ContDiffAt ℝ ∞ (r a) x := fun a x hx => by
    rw [← contMDiffAt_iff_contDiffAt]
    refine (contMDiffAt_subtype_iff (U := M) (x := ⟨x, hx⟩)).1 ?_
    simp only [hr]
    exact (ρ a).contMDiff.contMDiffAt
  have hF : ∀ x (hx : x ∈ D), ∀ᶠ y in 𝓝 x, (∀ a ∉ ρ.fintsupport ⟨x, hx⟩, r a y = 0) ∧
      ∑ a ∈ ρ.fintsupport ⟨x, hx⟩, r a y = 1 := fun x hx => by
    have h := ρ.eventually_finsupport_subset ⟨x, hx⟩
    rw [nhds_subtype_eq_comap, eventually_comap] at h
    filter_upwards [h, hD.mem_nhds hx] with y hy hyD
    have hs := hy ⟨y, hyD⟩ rfl
    refine ⟨fun a ha => ?_, ?_⟩
    · rw [hr a ⟨y, hyD⟩]
      by_contra h0
      exact ha (hs ((ρ.mem_finsupport _).2 h0))
    · rw [← ρ.sum_finsupport' ⟨y, hyD⟩ (mem_univ _) hs]
      exact Finset.sum_congr rfl fun a _ => hr a ⟨y, hyD⟩
  let N : E → ℝ := fun y => ∑ᶠ a, r a y ^ 2
  have hN : ∀ x (hx : x ∈ D), ∀ᶠ y in 𝓝 x, N y = ∑ a ∈ ρ.fintsupport ⟨x, hx⟩, r a y ^ 2 :=
    fun x hx => by
    filter_upwards [hF x hx] with y hy
    refine finsum_eq_sum_of_support_subset _ fun a ha => ?_
    by_contra h
    exact ha (show r a y ^ 2 = 0 by rw [hy.1 a h, zero_pow two_ne_zero])
  have hN0 : ∀ x ∈ D, 0 < N x := fun x hx => by
    rw [(hN x hx).self_of_nhds]
    have h1 := (hF x hx).self_of_nhds.2
    obtain ⟨a, ha, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
    exact Finset.sum_pos' (fun a _ => sq_nonneg _) ⟨a, ha, by positivity⟩
  refine ⟨fun a y => r a y / √(N y), fun a x hx => ContDiffAt.contDiffWithinAt ?_, fun x hx =>
    ⟨ρ.fintsupport ⟨x, hx⟩, fun a ha => hρ a ((ρ.mem_fintsupport_iff _ a).1 ha), ?_⟩⟩
  · have hNs : ContDiffAt ℝ ∞ N x :=
      (ContDiffAt.sum fun a _ => (hrs a x hx).pow 2).congr_of_eventuallyEq (hN x hx)
    exact (hrs a x hx).div (hNs.sqrt (hN0 x hx).ne') (Real.sqrt_pos.2 (hN0 x hx)).ne'
  · filter_upwards [hF x hx, hN x hx, hD.mem_nhds hx] with y hy hyN hyD
    refine ⟨fun a ha => by rw [hy.1 a ha, zero_div], ?_⟩
    simp only [div_pow, Real.sq_sqrt (hN0 y hyD).le]
    rw [← Finset.sum_div, ← hyN, div_self (hN0 y hyD).ne']
