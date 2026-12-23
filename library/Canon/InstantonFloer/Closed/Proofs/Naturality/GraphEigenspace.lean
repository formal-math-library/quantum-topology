/-
Eigenspaces of operators given by graphs, along linear equivalences.
-/
import Canon.Analysis.SpectralFlow
import Mathlib.LinearAlgebra.LinearPMap

/-!
# Eigenspaces of operators given by their graphs

* `FarTopology.InstantonClosed.eigenspace_toLinearPMap_map`: a linear equivalence which carries
  one graph to another carries the eigenspaces of the one operator to those of the other.
-/

noncomputable section

namespace FarTopology.InstantonClosed

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- No pair of the graph has first entry zero and second entry non-zero. -/
abbrev IsFunctional (g : Submodule ℝ (V × V)) : Prop :=
  ∀ (x : V × V), x ∈ g → x.1 = 0 → x.2 = 0

open Classical in
/-- The eigenvectors of the operator of a graph. -/
theorem mem_eigenspace_toLinearPMap (g : Submodule ℝ (V × V)) (μ : ℝ) (x : V) :
    x ∈ SpectralFlow.eigenspace g.toLinearPMap μ ↔
      x ∈ g.map (LinearMap.fst ℝ V V) ∧
        if IsFunctional g then (x, μ • x) ∈ g else μ • x = 0 := by
  simp only [SpectralFlow.eigenspace, Submodule.mem_map, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, Submodule.subtype_apply, sub_eq_zero]
  constructor
  · rintro ⟨⟨y, hy⟩, he, rfl⟩
    refine ⟨Submodule.mem_map.1 hy, ?_⟩
    split_ifs with hg
    · have h := Submodule.mem_graph_toLinearPMap hg ⟨y, hy⟩
      exact Eq.mp (congrArg (fun z => (y, z) ∈ g) he) h
    · have h0 : g.toLinearPMap.toFun = 0 := dif_neg hg
      rw [h0] at he
      exact he.symm
  · rintro ⟨hy, he⟩
    refine ⟨⟨x, Submodule.mem_map.2 hy⟩, ?_, rfl⟩
    split_ifs at he with hg
    · exact (Submodule.existsUnique_from_graph @hg (Submodule.mem_map.2 hy)).unique
        (Submodule.mem_graph_toLinearPMap hg ⟨x, Submodule.mem_map.2 hy⟩) he
    · rw [show g.toLinearPMap.toFun = 0 from dif_neg hg]
      exact he.symm

open Classical in
/-- **A linear equivalence carrying one graph to another carries the eigenspaces.** -/
theorem eigenspace_toLinearPMap_map (U : V ≃ₗ[ℝ] W) (g : Submodule ℝ (V × V))
    (g' : Submodule ℝ (W × W)) (hg : ∀ p : V × V, (U p.1, U p.2) ∈ g' ↔ p ∈ g) (μ : ℝ) :
    SpectralFlow.eigenspace g'.toLinearPMap μ =
      (SpectralFlow.eigenspace g.toLinearPMap μ).map (U : V →ₗ[ℝ] W) := by
  have hf : IsFunctional g' ↔ IsFunctional g := by
    refine ⟨fun h p hp hp1 => U.injective ?_, fun h p hp hp1 => ?_⟩
    · rw [map_zero]
      exact h (U p.1, U p.2) ((hg p).2 hp) (by simp [hp1])
    · have := h (U.symm p.1, U.symm p.2) ((hg _).1 (by simpa using hp)) (by simp [hp1])
      simpa using this
  ext y
  obtain ⟨x, rfl⟩ := U.surjective y
  rw [Submodule.mem_map_equiv, U.symm_apply_apply, mem_eigenspace_toLinearPMap,
    mem_eigenspace_toLinearPMap, ← map_smul]
  refine and_congr ?_ ?_
  · simp only [Submodule.mem_map, LinearMap.fst_apply]
    refine ⟨fun ⟨p, hp, hp1⟩ => ⟨(x, U.symm p.2), (hg _).1 ?_, rfl⟩,
      fun ⟨p, hp, hp1⟩ => ⟨(U p.1, U p.2), (hg p).2 hp, congrArg U hp1⟩⟩
    simpa [← hp1] using hp
  · by_cases h : IsFunctional g
    · rw [if_pos h, if_pos (hf.2 h)]
      exact hg (x, μ • x)
    · rw [if_neg h, if_neg (mt hf.1 h), LinearEquiv.map_eq_zero_iff]

end FarTopology.InstantonClosed
