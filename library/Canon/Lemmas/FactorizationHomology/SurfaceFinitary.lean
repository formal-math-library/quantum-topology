/-
Finitary surfaces are finitary manifolds with boundary.
-/
import Canon.FactorizationHomology.SurfaceFinitary
import Canon.Lemmas.FactorizationHomology.OrthantModels

/-!
# Finitary surfaces as finitary manifolds with boundary

The plane is `ℝ²`, and a half-plane and the quadrant are homeomorphic to the closed half-space.
So a finite good cover of a surface by disks, up to diffeomorphism, is one by planes and
half-planes up to homeomorphism: the space of a finitary surface is a finitary manifold with
boundary.

## Main results

* `FactorizationHomology.Surface.IsFinitary.isFinitaryManifoldWithBoundary`
-/

universe u

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace FactorizationHomology

namespace Surface

variable {s : Bool}

/-- The space of a finitary surface is a finitary manifold with boundary of dimension two. -/
theorem IsFinitary.isFinitaryManifoldWithBoundary {M : Surface.{u} s} (h : M.IsFinitary) :
    IsFinitaryManifoldWithBoundary 2 M := by
  obtain ⟨m, U, hU, hint⟩ := h
  refine ⟨inferInstance, m, U, hU, fun t ht hne => ?_⟩
  have hset : (⋂ i ∈ t, (U i : Set M)) = ((t.inf U : Opens M) : Set M) := by
    rw [Opens.coe_finset_inf, Finset.inf_eq_iInf]
    simp
  obtain ⟨σ, ⟨Φ⟩⟩ := hint t ht (hset ▸ hne)
  have e : (⋂ i ∈ t, (U i : Set M) : Set M) ≃ₜ
      {y : EuclideanSpace ℝ (Fin 2) // ∀ i ∈ σ, 0 ≤ y i} :=
    (Homeomorph.setCongr hset).trans (Φ.toHomeomorph.trans ModelDisk.homeomorph)
  exact (nonempty_orthant_homeomorph σ).imp (fun ⟨φ⟩ => ⟨e.trans φ⟩) fun ⟨φ⟩ => ⟨e.trans φ⟩

end Surface

end FactorizationHomology
