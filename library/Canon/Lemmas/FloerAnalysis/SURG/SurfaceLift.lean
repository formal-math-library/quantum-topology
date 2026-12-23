/-
Circles of a three-manifold on the middle of a product neighbourhood, read on the surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.SmoothDiagram
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# Circles on the middle of a collar

A smooth circle of a three-manifold that lies on the middle of a product neighbourhood of a
surface is a smooth circle of that surface.

## Main results

* `FloerAnalysis.Surgery.exists_lift_of_range_subset_level`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FloerAnalysis.Surgery

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {C : X × ℝ → M}

omit [T2Space X] [T2Space M] [IsManifold (𝓡 2) ∞ X] [IsManifold (𝓡 3) ∞ M] in
/-- The middle of a product neighbourhood is smooth. -/
theorem contMDiff_level (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) :
    ContMDiff (𝓡 2) (𝓡 3) ∞ (Diag.level C) :=
  hC.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)

omit [T2Space X] [T2Space M] [IsManifold (𝓡 2) ∞ X] [IsManifold (𝓡 3) ∞ M] in
/-- A smooth map into the middle of a product neighbourhood is a smooth map into the surface. -/
theorem exists_contMDiff_lift (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C)
    (hinj : Injective C) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {γ : N → M} (hγ : ContMDiff I (𝓡 3) ∞ γ)
    (hsub : range γ ⊆ range (Diag.level C)) :
    ∃ a : N → X, ContMDiff I (𝓡 2) ∞ a ∧ ∀ u, Diag.level C (a u) = γ u := by
  choose a ha using fun u => hsub (mem_range_self u)
  refine ⟨a, fun u => ?_, ha⟩
  obtain ⟨Φ, hmem, heq⟩ := hC (a u, 0)
  have ht : Φ (a u, 0) ∈ Φ.target := Φ.toPartialEquiv.map_source hmem
  have hΦu : Φ (a u, 0) = γ u := (heq hmem).symm.trans (ha u)
  refine ContMDiffAt.congr_of_eventuallyEq
    (contMDiffAt_fst.comp u ((Φ.contMDiffOn_invFun.contMDiffAt
      (Φ.open_target.mem_nhds (hΦu ▸ ht))).comp u hγ.contMDiffAt)) ?_
  filter_upwards [hγ.continuous.continuousAt.preimage_mem_nhds
    (Φ.open_target.mem_nhds (hΦu ▸ ht))] with v hv
  refine (congrArg Prod.fst (hinj ?_ :
    Φ.toPartialEquiv.symm (γ v) = (a v, (0 : ℝ)))).symm
  rw [show C (a v, (0 : ℝ)) = γ v from ha v,
    heq (Φ.toPartialEquiv.map_target hv), PartialEquiv.right_inv _ hv]

omit [T2Space X] [T2Space M] [IsManifold (𝓡 2) ∞ X] [IsManifold (𝓡 3) ∞ M] in
/-- A map into the surface has injective differential where its composite with the middle does. -/
theorem injective_mfderiv_of_level (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {a : N → X} {γ : N → M} (ha : ∀ u, Diag.level C (a u) = γ u) {u : N}
    (had : MDifferentiableAt I (𝓡 2) a u) (h : Injective (mfderiv I (𝓡 3) γ u)) :
    Injective (mfderiv I (𝓡 2) a u) := by
  have hcomp : mfderiv I (𝓡 3) (Diag.level C ∘ a) u =
      (mfderiv (𝓡 2) (𝓡 3) (Diag.level C) (a u)).comp (mfderiv I (𝓡 2) a u) :=
    mfderiv_comp u ((contMDiff_level hC).mdifferentiable (by simp) _) had
  rw [show Diag.level C ∘ a = γ from funext ha] at hcomp
  rw [hcomp] at h
  exact Injective.of_comp (f := mfderiv (𝓡 2) (𝓡 3) (Diag.level C) (a u)) h

/-- **A smooth circle on the middle of a product neighbourhood is a smooth circle of the
surface.** -/
theorem exists_lift_of_range_subset_level
    (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C) (hinj : Injective C)
    {α : Circle → M} (hα : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ α)
    (hsub : range α ⊆ range (Diag.level C)) :
    ∃ a : Circle → X, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ a ∧
      ∀ u, Diag.level C (a u) = α u := by
  obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hα
  obtain ⟨a, hac, ha⟩ := exists_contMDiff_lift hC hinj h1 hsub
  exact ⟨a, (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨hac, fun u v e => h2 (by rw [← ha u, ← ha v, e]),
      fun u => injective_mfderiv_of_level hC ha (hac.mdifferentiable (by simp) _) (h3 u)⟩, ha⟩

end FloerAnalysis.Surgery
