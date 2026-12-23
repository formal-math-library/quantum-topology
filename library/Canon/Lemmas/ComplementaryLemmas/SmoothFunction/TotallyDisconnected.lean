import Canon.Lemmas.ComplementaryLemmas.Shimura.TotallyDisconnectedQuotient
import Canon.NumberTheory.Automorphic.ArthurClassification.SmoothFunction
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Smooth functions on totally disconnected groups

On a locally compact totally disconnected group, such as `GL(N, F)` for a non-archimedean local
field `F`, the smooth functions are those that are invariant under right translation by an open
subgroup.
-/

open scoped Topology ContDiff

namespace ComplementaryLemmas

variable {G V : Type*} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
  [TopologicalSpace V]

/-- A totally disconnected group has no non-trivial one-parameter subgroups. -/
theorem oneParameter_eq_one [TotallyDisconnectedSpace G] (X : Multiplicative ℝ →ₜ* G) (t : ℝ) :
    X (Multiplicative.ofAdd t) = 1 := by
  have h : (Set.range fun t : ℝ => X (Multiplicative.ofAdd t)).Subsingleton :=
    (isPreconnected_range (X.continuous_toFun.comp continuous_ofAdd)).subsingleton
  have h0 : X (Multiplicative.ofAdd 0) = 1 := map_one X
  exact (h ⟨t, rfl⟩ ⟨0, rfl⟩).trans h0

/-- On a totally disconnected group an invariant function is smooth. -/
theorem IsSmoothFunction.of_isOpen [TotallyDisconnectedSpace G] {f : G → V} {K : Subgroup G}
    (hK : IsOpen (K : Set G)) (hf : ∀ g, ∀ k ∈ K, f (g * k) = f g) : IsSmoothFunction f := by
  refine ⟨fun n X g l => ?_, K, hK.mem_nhds (one_mem K), fun L hL g k hk => hf g k (hL hk)⟩
  simpa only [oneParameter_eq_one] using contDiff_const

/-- On a locally compact totally disconnected group the smooth functions are the functions that are
invariant under right translation by an open subgroup. -/
theorem isSmoothFunction_iff_exists_isOpen [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] {f : G → V} :
    IsSmoothFunction f ↔
      ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ g, ∀ k ∈ K, f (g * k) = f g := by
  refine ⟨fun ⟨_, U, hU, h⟩ => ?_, fun ⟨K, hK, h⟩ => .of_isOpen hK h⟩
  obtain ⟨K, -, hK⟩ := TotallyDisconnected.exists_openSubgroup_subset hU
  exact ⟨K.toSubgroup, K.isOpen, h K.toSubgroup hK⟩

omit [AddCommGroup V] [Module ℂ V] in
/-- A function that is invariant under right translation by an open subgroup is continuous. -/
theorem continuous_of_isOpen [IsTopologicalGroup G] {f : G → V}
    (h : ∃ K : Subgroup G, IsOpen (K : Set G) ∧ ∀ g, ∀ k ∈ K, f (g * k) = f g) : Continuous f := by
  obtain ⟨K, hK, h⟩ := h
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open f).2 fun g =>
    ⟨(g⁻¹ * ·) ⁻¹' (K : Set G), hK.preimage (continuous_const_mul g⁻¹), ?_, fun x hx => ?_⟩)
  · simp [one_mem K]
  · rw [← h g _ hx, mul_inv_cancel_left]

end ComplementaryLemmas
