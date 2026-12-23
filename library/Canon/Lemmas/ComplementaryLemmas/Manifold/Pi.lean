import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Smooth maps to a finite product of manifolds

A map to a finite product of manifolds is smooth exactly if its coordinates are.

## Main results

* `ComplementaryLemmas.contMDiff_pi`: smoothness is checked on coordinates.
* `ComplementaryLemmas.contMDiff_eval`: the coordinates of a point of a product depend smoothly on it.
-/

open Set Manifold
open scoped Manifold ContDiff Topology

namespace ComplementaryLemmas

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
  {K : ι → Type*} [∀ i, TopologicalSpace (K i)] {J : ∀ i, ModelWithCorners 𝕜 (F i) (K i)}
  {N : ι → Type*} [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace (K i) (N i)]
  {n : WithTop ℕ∞} {f : M → ∀ i, N i} {s : Set M} {x : M}

/-- A map to a product is smooth at a point within a set exactly if its coordinates are. -/
theorem contMDiffWithinAt_pi : ContMDiffWithinAt I (ModelWithCorners.pi J) n f s x ↔
    ∀ i, ContMDiffWithinAt I (J i) n (fun y ↦ f y i) s x := by
  simp only [contMDiffWithinAt_iff, continuousWithinAt_pi, forall_and]
  refine and_congr_right fun _ ↦ ?_
  rw [← contDiffWithinAt_pi]
  rfl

/-- A map to a product is smooth at a point exactly if its coordinates are. -/
theorem contMDiffAt_pi : ContMDiffAt I (ModelWithCorners.pi J) n f x ↔
    ∀ i, ContMDiffAt I (J i) n (fun y ↦ f y i) x :=
  contMDiffWithinAt_pi

/-- A map to a product is smooth exactly if its coordinates are. -/
theorem contMDiff_pi : ContMDiff I (ModelWithCorners.pi J) n f ↔
    ∀ i, ContMDiff I (J i) n fun y ↦ f y i :=
  ⟨fun h i x ↦ contMDiffAt_pi.1 (h x) i, fun h x ↦ contMDiffAt_pi.2 fun i ↦ h i x⟩

/-- The coordinates of a point of a product depend smoothly on it. -/
theorem contMDiff_eval (i : ι) :
    ContMDiff (ModelWithCorners.pi J) (J i) n fun y : ∀ i, N i ↦ y i :=
  contMDiff_pi.1 contMDiff_id i

end ComplementaryLemmas
