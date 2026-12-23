/-
A sphere with exactly one marked point leaves the skein algebra without a basis.
-/
import Canon.Lemmas.MarkedSurface.Basis.SphereComponents
import Canon.Lemmas.MarkedSurface.SkeinBasic
import Canon.Manifold.Orientation.Sphere
import Canon.MarkedSurface.Lamination
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The bases of the skein algebra and the once punctured sphere

The bangles, the bands and the bracelets of the integer laminations are bases of the skein algebra
of a compact oriented marked surface when no component is a sphere with exactly one marked point.
This condition cannot be dropped.  On such a component there is a loop that bounds a disc without
marked points on one side and a disc with one marked point on the other.  Its class is `-2` and it
is `2`, so that `4 = 0` in the skein algebra, which then has no basis over `ℤ`.

## Main statements

* `MarkedSurface.SkeinAlgebra.four_eq_zero`: the relation `4 = 0`, whenever some component is a
  sphere with exactly one marked point.
* `MarkedSurface.not_free_skeinAlgebra`: the skein algebra of such a surface is not free over `ℤ`.
* `MarkedSurface.ncard_ne_one_of_linearIndepOn`: if the bangles, the bands or the bracelets are
  linearly independent, no component is a sphere with exactly one marked point.
* `MarkedSurface.not_forall_free_skeinAlgebra`: the skein algebra is not free for every compact
  oriented marked surface.
-/

open Metric Module
open scoped Manifold ContDiff

namespace MarkedSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace H S]
  {M : Set S} {x : S}

include I

/-- **A once punctured sphere makes four vanish.**  If a connected component of a marked surface is
a sphere with exactly one marked point, then `4 = 0` in the skein algebra. -/
theorem SkeinAlgebra.four_eq_zero
    (hx : Nonempty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hM : (connectedComponent x ∩ M).ncard = 1) : (4 : SkeinAlgebra M) = 0 := by
  obtain ⟨p, hp⟩ := Set.ncard_eq_one.1 hM
  have hpx : p ∈ connectedComponent x ∩ M := hp ▸ Set.mem_singleton p
  rw [connectedComponent_eq hpx.1] at hx hp
  obtain ⟨L, hL, hU, hP⟩ := exists_isLoopRemoval_pair I (isCurveDiagram_empty M) hx hp
    (Set.empty_disjoint _)
  have h1 := SkeinAlgebra.mk_eq_two_mul_of_isLoopRemoval hL (isCurveDiagram_empty _) hP
  have h2 := SkeinAlgebra.mk_eq_neg_two_mul_of_isLoopRemoval hL (isCurveDiagram_empty _) hU
  rw [SkeinAlgebra.mk_empty, mul_one] at h1 h2
  linear_combination h2 - h1

/-- The skein algebra of a marked surface is not free over `ℤ` if a connected component is a sphere
with exactly one marked point. -/
theorem not_free_skeinAlgebra
    (hx : Nonempty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hM : (connectedComponent x ∩ M).ncard = 1) : ¬ Module.Free ℤ (SkeinAlgebra M) := by
  intro h
  have h4 : (4 : ℤ) • (1 : SkeinAlgebra M) = 0 := by
    rw [zsmul_one]
    exact_mod_cast SkeinAlgebra.four_eq_zero I hx hM
  exact (smul_eq_zero.1 h4).elim (by norm_num) (SkeinAlgebra.one_ne_zero M)

/-- **The condition on spheres is necessary.**  If the bangles, the bands or the bracelets of the
integer laminations of a marked surface are linearly independent over `ℤ`, then no connected
component is a sphere with exactly one marked point. -/
theorem ncard_ne_one_of_linearIndepOn {F : (Set S →₀ ℕ) → SkeinAlgebra M}
    (hF : F ∈ ({bangle M, band M, bracelet M} : Set ((Set S →₀ ℕ) → SkeinAlgebra M)))
    (h : LinearIndepOn ℤ id (F '' {μ | IsIntegerLamination M μ}))
    (hx : Nonempty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    (connectedComponent x ∩ M).ncard ≠ 1 := by
  intro hM
  have h0 : F 0 = 1 := by
    rcases hF with rfl | rfl | rfl <;> exact Finsupp.prod_zero_index
  have h1 : (1 : SkeinAlgebra M) ∈ F '' {μ | IsIntegerLamination M μ} :=
    ⟨0, by simp [IsIntegerLamination], h0⟩
  have h4 : (4 : ℤ) • (1 : SkeinAlgebra M) = 0 := by
    rw [zsmul_one]
    exact_mod_cast SkeinAlgebra.four_eq_zero I hx hM
  have h2 : LinearIndepOn ℤ id (({1} : Finset (SkeinAlgebra M)) : Set (SkeinAlgebra M)) :=
    h.mono (by rwa [Finset.coe_singleton, Set.singleton_subset_iff])
  have h3 := linearIndepOn_finset_iff.1 h2 (fun _ => 4)
    (by rwa [Finset.sum_singleton]) 1 (Finset.mem_singleton_self 1)
  exact absurd h3 (by norm_num)

omit I

/-- **Not every skein algebra has a basis.**  The skein algebra of a compact oriented marked surface
is not always free over `ℤ`: it is not for the sphere with one marked point. -/
theorem not_forall_free_skeinAlgebra :
    ¬ ∀ (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S] [CompactSpace S]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
      (_ : Manifold.Orientation (𝓡 2) S) (M : Set S), IsMarkedSurface (𝓡 2) S M →
        Module.Free ℤ (SkeinAlgebra M) := by
  intro h
  have hfin : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hconn : connectedComponent p = Set.univ := by
    have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [← finrank_eq_rank, hfin.out]
      norm_num
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Subtype.connectedSpace (isConnected_sphere hrank 0 zero_le_one)
    exact PreconnectedSpace.connectedComponent_eq_univ p
  refine not_free_skeinAlgebra (𝓡 2) (M := {p}) (x := p) ⟨?_⟩ ?_
    (h _ (Manifold.sphereOrientation 2) {p} ⟨finrank_euclideanSpace_fin, Set.finite_singleton p⟩)
  · exact (Homeomorph.setCongr hconn).trans (Homeomorph.Set.univ _)
  · rw [hconn, Set.univ_inter, Set.ncard_singleton]

end MarkedSurface
