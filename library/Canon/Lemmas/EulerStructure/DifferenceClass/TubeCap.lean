/-
The cap product of the fundamental cycle with a cochain carried by a solid torus.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.CapResidue
import Canon.Lemmas.EulerStructure.DifferenceClass.TubeLocalCycle
import Canon.Lemmas.Manifold.InteriorEuclidean
import Canon.Lemmas.Manifold.LocalCycleConstancy

/-!
# Cochains carried by a solid torus

A closed two-cochain of an oriented three-manifold which vanishes off a solid torus is dual to a
multiple of the knot: its cap product with a fundamental cycle is homologous to the knot, with the
value of the cochain on a meridian disc as coefficient.

## Main results

* `SpinorCocycle.isLocalCycleAt_tubePrism_of_mem`: the prism represents the orientation on the whole
  solid torus.
* `SpinorCocycle.capChain_sub_tubeLoop_mem`: the cap product.
-/

open CategoryTheory Simplicial Opposite Set Metric AlgebraicTopology SingularSimplex PoleDegree
  Module FurtherTheory.IsEulerChernClass
open scoped Real Manifold ContDiff Topology

noncomputable section

namespace SpinorCocycle

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {V : ℝ × ℂ → M}

/-- The points outside the disc of radius two are off the solid torus of that radius. -/
theorem notMem_image_ball (hV : IsSolidTorus (𝓡 3) V) (t : ℝ) (z : ℂ) (hz : 2 ≤ ‖z‖) :
    V (t, z) ∉ V '' (univ ×ˢ ball (0 : ℂ) 2) := by
  rintro ⟨p, hp, h⟩
  have h2 := mem_ball_zero_iff.1 hp.2
  rw [((hV.2 _ _).1 h).1] at h2
  exact hz.not_gt h2

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (F : InstantonFloer.Closed.OrientedFrame o) (hV : IsSolidTorus (𝓡 3) V)
  (hp : 0 < det₃ (tubeFrame F.isFrame V (π, 0) (1, 0)) (tubeFrame F.isFrame V (π, 0) (0, 1))
    (tubeFrame F.isFrame V (π, 0) (0, Complex.I)))

include hp in
/-- **The prism represents the orientation** on the solid torus. -/
theorem isLocalCycleAt_tubePrism_of_mem {x : M} (hx : x ∈ V '' (univ ×ˢ ball (0 : ℂ) 2)) :
    Manifold.IsLocalCycleAt o (tubePrism ⟨V, hV.continuous⟩) x := by
  have h1 : IsOpen (V '' (univ ×ˢ ball (0 : ℂ) 2)) :=
    hV.1.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have h2 : IsPreconnected (V '' (univ ×ˢ ball (0 : ℂ) 2)) :=
    (isPreconnected_univ.prod (convex_ball 0 2).isPreconnected).image V hV.continuous.continuousOn
  have h3 : V (π, 0) ∈ V '' (univ ×ˢ ball (0 : ℂ) 2) :=
    mem_image_of_mem V ⟨mem_univ _, mem_ball_self two_pos⟩
  have h4 := singularChainBoundary_tubePrism_mem (V := ⟨V, hV.continuous⟩) hV.apply_add
    (notMem_image_ball hV)
  exact Manifold.IsLocalCycleAt.of_isPreconnected (I := 𝓡 3) finrank_euclideanSpace_fin h1 h2
    (fun _ _ => BoundarylessManifold.isInteriorPoint) h4 h3 hx (isLocalCycleAt_tubePrism F hV hp)

include hp in
/-- **The cap product with the fundamental cycle** of a closed cochain which vanishes off a solid
torus is the knot, times the value on a meridian disc. -/
theorem capChain_sub_tubeLoop_mem {μ : singularChain M 3} (hμ : Manifold.IsFundamentalCycle o μ)
    {α : singularCochain M ℤ 2} (hα : singularCoboundary ℤ M ℤ 2 α = 0)
    (h0 : ∀ τ, (∀ t, toMap τ t ∉ V '' (univ ×ˢ closedBall (0 : ℂ) 1)) → α τ = 0) :
    capChain 1 2 3 α μ - Finsupp.single (tubeLoop ⟨V, hV.continuous⟩ 0)
      (α (meridianTriangle ⟨V, hV.continuous⟩)) ∈ LinearMap.range (singularChainBoundary M 2) := by
  set K := V '' (univ ×ˢ closedBall (0 : ℂ) 1)
  set P := tubePrism ⟨V, hV.continuous⟩
  have hKΩ : K ⊆ V '' (univ ×ˢ ball (0 : ℂ) 2) :=
    image_mono (prod_mono_right (closedBall_subset_ball one_lt_two))
  have hKc : IsCompact K := by
    have h : K = V '' (Icc 0 (2 * π) ×ˢ closedBall (0 : ℂ) 1) := by
      refine Subset.antisymm (image_subset_iff.2 fun p hp => ?_)
        (image_mono (prod_mono_left (subset_univ _)))
      exact hV.mem_image (mem_closedBall_zero_iff.1 hp.2)
    rw [h]
    exact (isCompact_Icc.prod (isCompact_closedBall _ _)).image hV.continuous
  have hK : ∀ t z, 2 ≤ ‖z‖ → V (t, z) ∉ K := fun t z hz h => notMem_image_ball hV t z hz (hKΩ h)
  -- the fundamental cycle is the prism, near the solid torus
  obtain ⟨w, u, hu, hw⟩ := (Manifold.isLocallyDetected_of_isInteriorPoint (I := 𝓡 3)
    finrank_euclideanSpace_fin hKc fun _ _ => BoundarylessManifold.isInteriorPoint).2 (μ - P) (by
      rw [map_sub, hμ.boundary_eq_zero, zero_sub]
      exact neg_mem (singularChainBoundary_tubePrism_mem hV.apply_add hK)) fun x hx => by
        have h := (Manifold.IsLocalCycleAt.homologousRel finrank_euclideanSpace_fin
          BoundarylessManifold.isInteriorPoint (hμ.2.2 x BoundarylessManifold.isInteriorPoint)
          (isLocalCycleAt_tubePrism_of_mem F hV hp (hKΩ hx))).add (HomologousRel.refl _ (-P))
        simpa [P, sub_eq_add_neg] using h
  have hu0 : capChain 1 2 3 α u = 0 := by
    rw [capChain, Finsupp.linearCombination_apply]
    refine Finset.sum_eq_zero fun σ hσ => Eq.trans (congrArg _ ?_) (smul_zero _)
    rw [h0 _ (toMap_map_mem ((mem_singularChainsIn_iff u).1 hu σ hσ) _), Finsupp.single_zero]
  have h1 : capChain 1 2 3 α P - capChain 1 2 3 α μ ∈
      LinearMap.range (singularChainBoundary M 2) := by
    refine ⟨_, (capChain_singularChainBoundary 1 2 4 rfl α hα w).symm.trans ?_⟩
    rw [hw, zero_sub, map_sub, map_neg, map_sub, hu0, sub_zero, neg_sub]
  have h2 := Submodule.smul_mem (LinearMap.range (singularChainBoundary M 2))
    (α (meridianTriangle ⟨V, hV.continuous⟩))
    (tubeLoop_sub_mem (V := ⟨V, hV.continuous⟩) hV.apply_add (corner 0) 0)
  rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one,
    ← capChain_tubePrism hV.apply_add hK h0] at h2
  have h3 := sub_mem h2 h1
  rwa [sub_sub_sub_cancel_left] at h3

end SpinorCocycle
