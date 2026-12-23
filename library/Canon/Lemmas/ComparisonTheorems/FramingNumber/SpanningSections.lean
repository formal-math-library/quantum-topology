/-
Finitely many sections that span a vector bundle over a compact space.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.VectorBundle.Basic

/-!
# Spanning sections

A real vector bundle with finite-dimensional fibres over a compact Hausdorff space has finitely many
continuous sections that span every fibre.

## Main results

* `ComparisonTheorems.FramingNumber.exists_spanning_sections`.
-/

open Bundle Module Set Filter
open scoped Topology

namespace ComparisonTheorems.FramingNumber

variable {X : Type} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type*} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- A constant vector of a trivialisation, multiplied by a function with support in the domain, is a
continuous section. -/
theorem continuous_smul_symm (e : Trivialization F (π F E)) [MemTrivializationAtlas e] (w : F)
    (ρ : C(X, ℝ)) (hρ : tsupport ρ ⊆ e.baseSet) :
    Continuous fun x => (⟨x, ρ x • e.symm x w⟩ : TotalSpace F E) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  by_cases hx : x₀ ∈ e.baseSet
  · have hmem : ∀ᶠ x in 𝓝 x₀, x ∈ e.baseSet := e.open_baseSet.mem_nhds hx
    have h : ContinuousAt (fun x => e.toOpenPartialHomeomorph.symm (x, ρ x • w)) x₀ :=
      ContinuousAt.comp (e.toOpenPartialHomeomorph.continuousAt_symm
        (e.mem_target.2 hx : (x₀, ρ x₀ • w) ∈ e.target)) (by fun_prop)
    refine h.congr (hmem.mono fun x hx => ?_)
    have h := (e.symmₗ ℝ x).map_smul (ρ x) w
    rw [e.coe_symmₗ hx] at h
    exact (e.mk_symm hx _).symm.trans (congrArg (TotalSpace.mk x) h)
  · have h0 : ∀ᶠ x in 𝓝 x₀, ρ x = 0 := by
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds fun h => hx (hρ h)] with x hx
      exact image_eq_zero_of_notMem_tsupport hx
    refine (Trivialization.continuous_zeroSection ℝ).continuousAt.congr (h0.mono fun x hx => ?_)
    change (⟨x, 0⟩ : TotalSpace F E) = ⟨x, ρ x • e.symm x w⟩
    rw [hx, zero_smul]

/-- **Finitely many continuous sections span a vector bundle over a compact Hausdorff space.** -/
theorem exists_spanning_sections [CompactSpace X] [T2Space X] [FiniteDimensional ℝ F] :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → ∀ x, E x),
      (∀ i, Continuous fun x => (⟨x, u i x⟩ : TotalSpace F E)) ∧
        ∀ x, Submodule.span ℝ (range fun i => u i x) = ⊤ := by
  have h : ∀ x : X, ∃ ρ : C(X, ℝ), tsupport ρ ⊆ (trivializationAt F E x).baseSet ∧ ρ x = 1 := by
    intro x
    obtain ⟨ρ, h1, h2, -⟩ := exists_tsupport_one_of_isOpen_isClosed
      (trivializationAt F E x).open_baseSet isClosed_closure.isCompact isClosed_singleton
      (singleton_subset_iff.2 (mem_baseSet_trivializationAt F E x))
    exact ⟨ρ, h1, h2 (mem_singleton x)⟩
  choose ρ hρ h1 using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => {y | ρ x y ≠ 0}) fun x _ =>
    (isOpen_ne.preimage (ρ x).continuous).mem_nhds (by simp [h1])
  refine ⟨t × Fin (finrank ℝ F), inferInstance,
    fun i x => ρ i.1 x • (trivializationAt F E i.1.1).symm x (finBasis ℝ F i.2),
    fun i => continuous_smul_symm _ _ _ (hρ _), fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht.2 (mem_univ x))
  set e := trivializationAt F E y
  have hx : x ∈ e.baseSet := hρ y (subset_tsupport _ hxy)
  refine eq_top_iff.2 fun v _ => ?_
  have hv : v = ∑ i, ((finBasis ℝ F).repr (e.linearEquivAt ℝ x hx v) i / ρ y x) •
      (ρ y x • e.symm x (finBasis ℝ F i)) := by
    apply (e.linearEquivAt ℝ x hx).injective
    rw [map_sum]
    conv_lhs => rw [← (finBasis ℝ F).sum_repr (e.linearEquivAt ℝ x hx v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, div_mul_cancel₀ _ hxy, map_smul]
    exact congrArg _ ((e.linearEquivAt ℝ x hx).apply_symm_apply _).symm
  rw [hv]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(⟨y, hy⟩, i), rfl⟩)

end ComparisonTheorems.FramingNumber
