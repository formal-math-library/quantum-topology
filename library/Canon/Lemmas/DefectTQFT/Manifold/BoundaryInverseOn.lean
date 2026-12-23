/-
The inverse function theorem for maps of manifolds with boundary that are smooth on an open set.
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.Transport

/-!
# Local diffeomorphisms from bijective differentials on an open set

## Main results

* `Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_on`: a map of manifolds with boundary which
  is smooth on an open set, maps its boundary points there to boundary points and has bijective
  differential at a point of it is a local diffeomorphism there.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]

/-- **The inverse function theorem on an open set.** -/
theorem isLocalDiffeomorphAt_of_bijective_mfderiv_on {f : M → N} {U : Set M} (hU : IsOpen U)
    {x : M} (hx : x ∈ U) (hf : ∀ y ∈ U, ContMDiffAt (𝓡∂ n) (𝓡∂ n) ∞ f y)
    (hbij : Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) f x))
    (hbd : ∀ y ∈ U, y ∈ (𝓡∂ n).boundary M → f y ∈ (𝓡∂ n).boundary N) :
    IsLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ n) ∞ f x := by
  let U' : TopologicalSpace.Opens M := ⟨U, hU⟩
  have hval : IsLocalDiffeomorph (𝓡∂ n) (𝓡∂ n) ∞ (Subtype.val : U' → M) :=
    isLocalDiffeomorph_subtype_val U'
  have hg : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ (f ∘ (Subtype.val : U' → M)) := fun y =>
    (hf y.1 y.2).comp y contMDiff_subtype_val.contMDiffAt
  refine isLocalDiffeomorphAt_of_comp_right (j := (Subtype.val : U' → M)) (w := ⟨x, hx⟩)
    (hval _) (isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hg ?_ ?_)
  · rw [mfderiv_comp _ ((hf x hx).mdifferentiableAt (by simp))
      ((hval ⟨x, hx⟩).contMDiffAt.mdifferentiableAt (by simp))]
    exact hbij.comp ((hval ⟨x, hx⟩).bijective_mfderiv (by simp))
  · refine Eventually.of_forall fun y hy => hbd y.1 y.2 ?_
    exact ((hval y).isBoundaryPoint_iff (by simp)).1 hy

end Manifold

end
