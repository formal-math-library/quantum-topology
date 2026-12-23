/-
Small 3-manifolds: the ball, the 3-sphere and its quotients by finite groups.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.HakenBoundary
import Canon.Lemmas.Checks.Manifold3.Proofs.SufficientlyLarge
import Canon.Lemmas.Manifold3.BoundaryIncompressible
import Canon.Lemmas.Manifold3.CompactOrientableModels
import Canon.Lemmas.Manifold3.IrreducibleHandlebody
import Canon.Manifold3.Small

/-!
# Examples of small 3-manifolds

Bullock (p. 16) shows that the skein algebra of a small 3-manifold has finite dimension at `A = -1`.
Here are 3-manifolds to which this applies, for `Manifold3.IsSmall`.

## Main results

* `Checks.SmallManifolds.isSmall_closedBall`: the ball is small.
* `Checks.SmallManifolds.isSmall_of_finite_fundamentalGroup`: an irreducible 3-manifold without
  boundary is small if its fundamental group is finite.
* `Checks.SmallManifolds.isSmall_sphere`: the 3-sphere is small.
* `Checks.SmallManifolds.isSmall_sphereQuotient`: so are its quotients by finite groups of unit
  quaternions, among them the Poincaré sphere.
-/

open Metric Manifold3
open scoped Manifold Quaternion

namespace Checks.SmallManifolds

variable {M : Type*} [TopologicalSpace M]

/-- An irreducible 3-manifold is small if it contains no incompressible surface at all. -/
theorem isSmall_of_forall_not_isIncompressible (hM : Manifold3.IsIrreducible M)
    (h : ∀ S : Set M, IsCompact S → IsConnected S → TopManifold.IsProperSubmanifold 3 2 S →
      IsTwoSided S → ¬ IsIncompressible S) : IsSmall M := by
  rintro ⟨S, hp, hc, hcon, h2, hi | ⟨⟨e⟩, hn⟩, -⟩
  · exact h S hc hcon hp h2 hi
  · exact hn (hM.boundsBall_of_isTwoSided h2 e)

/-- **The closed ball is small.** -/
theorem isSmall_closedBall : IsSmall (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hirr : Manifold3.IsIrreducible (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    fun _ hc => exists_ball_of_bicollar_closedBall finrank_euclideanSpace_fin hc
  obtain ⟨h1, h2, h3⟩ := CompactOrientableModels.of_homeomorph_ball
    (.refl (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))
  have h4 : ConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_iff_connectedSpace.1 ((convex_closedBall _ _).isConnected ⟨0, by simp⟩)
  exact isSmall_of_forall_not_isIncompressible hirr fun S _ _ hp ht hi =>
    (Export.isEmpty_homeomorph_closedBall_of_isTopologicalHaken
      ⟨h1, h4, h2, h3, hirr, S, hp, ht, hi⟩).false (.refl _)

/-- **An irreducible 3-manifold without boundary whose fundamental group is finite is small.** -/
theorem isSmall_of_finite_fundamentalGroup (hM : Manifold3.IsIrreducible M)
    (hB : TopManifold.boundary 3 M = ∅) (h : ∀ x : M, Finite (FundamentalGroup M x)) :
    IsSmall M := by
  refine isSmall_of_forall_not_isIncompressible hM fun S hc hcon hp ht hi => ?_
  obtain ⟨x, hx⟩ := SufficientlyLarge.exists_infinite_fundamentalGroup hB
    ⟨S, hc, hcon, hp, ht, hi, isBoundaryIncompressible_of_boundary_eq_empty hB S⟩
  exact hx.not_finite (h x)

/-- **The 3-sphere is small.** -/
theorem isSmall_sphere : IsSmall (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  exact isSmall_of_finite_fundamentalGroup (fun _ hc => exists_ball_of_bicollar_sphere hc)
    (TopManifold.boundary_eq_empty_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanSpace ℝ (Fin 3)) x, mem_chart_source _ x⟩) fun _ => inferInstance

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.connectedSpace_sphere

/-- **The quotients of the 3-sphere by finite groups of unit quaternions are small.** -/
theorem isSmall_sphereQuotient (G : Subgroup (sphere (0 : ℍ[ℝ]) 1)) [Finite G] :
    IsSmall (SphereQuotient G) := by
  obtain ⟨-, -, hirr, -⟩ := SufficientlyLarge.not_isHaken_sphereQuotient G
  exact isSmall_of_finite_fundamentalGroup
    (forall_bicollar_exists_ball_of_homeomorph
      (Manifold.OverHalfSpace.diffeomorph 3 (SphereQuotient G) 1).toHomeomorph.symm hirr)
    (TopManifold.boundary_eq_empty_of_forall_exists_chart fun x =>
      ⟨chartAt _ x, mem_chart_source _ x⟩) (SphereQuotient.finite_fundamentalGroup G)

end Checks.SmallManifolds
