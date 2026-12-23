import Canon.Lemmas.ComplementaryLemmas.Clutching.Degree
import Canon.Lemmas.ComplementaryLemmas.Clutching.HopfBundle
import Canon.Lemmas.Geometry.Manifold.SmoothHomology

/-!
# The transgression of the first Chern class

The class on the loops in the circle that is given by the first Chern class of the glued bundles
over the two-sphere is not zero: its value at the loop of degree one is minus the total curvature of
the Hopf bundle.
-/

open Set MulOpposite CategoryTheory Simplicial AlgebraicTopology Manifold CircleLevel Metric
  FurtherTheory.FirstChernClass
open scoped Real ContDiff

noncomputable section

namespace ComplementaryLemmas.Clutching

/-- The product of the two-sphere with a vector space of dimension zero has a smooth fundamental
cycle. -/
theorem exists_isFundamentalCycle_sphere_prod {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Subsingleton F] (o : Orientation 𝓘(ℝ, F) F) :
    ∃ z : SmoothSimplex ((𝓡 2).prod 𝓘(ℝ, F)) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × F) 2 →₀ ℤ,
      IsFundamentalCycle ((sphereOrientation 2).prod o) (toSingularChain 2 z) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hS : CompactSpace F := Finite.compactSpace
  let v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 : ContMDiff ((𝓡 2).prod 𝓘(ℝ, F)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × F) ∞
      fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × F => (p.1.1, p.2) :=
    (contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space contMDiff_snd
  have h2 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × F) ((𝓡 2).prod 𝓘(ℝ, F)) ∞
      (fun p : EuclideanSpace ℝ (Fin 3) × F => (SphereCone.radial v p.1, p.2)) {p | p.1 ≠ 0} :=
    ((SphereCone.contMDiffOn_radial v).comp contDiff_fst.contMDiff.contMDiffOn
      fun p hp => hp).prodMk contDiff_snd.contMDiff.contMDiffOn
  obtain ⟨c, -, hc⟩ := exists_isFundamentalCycle_toSingularChain (n := 1) h1
    (isOpen_ne_fun continuous_fst continuous_const) h2 (fun p => ne_zero_of_mem_unit_sphere p.1)
    (fun p => Prod.ext (SphereCone.radial_coe v p.1) rfl) ((sphereOrientation 2).prod o)
    (by simp [Module.finrank_zero_of_subsingleton])
  exact ⟨c, hc⟩

/-- The sum of the coefficients of a fundamental cycle of a point is not zero. -/
theorem sum_ne_zero_of_subsingleton {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Subsingleton F] {o : Orientation 𝓘(ℝ, F) F} {y : singularChain F 0}
    (hy : IsFundamentalCycle o y) : (y.sum fun _ k => (k : ℝ)) ≠ 0 := by
  have : DiscreteTopology F := discreteTopology_of_subsingleton 𝓘(ℝ, F)
  obtain ⟨a, b, t₀, τ, w, u, k, hb, hor, ht₀, hsum, hτ, hu, hw⟩ :=
    hy.2.2 (0 : F) BoundarylessManifold.isInteriorPoint
  have hu0 : u = 0 := by
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ => ?_)
    exact (mem_singularChainsIn_iff u).1 hu σ hσ default (Subsingleton.elim _ _)
  rw [singularChainBoundary_one_eq_zero, hu0, sub_zero, eq_comm, sub_eq_zero] at hw
  rw [hw, Finsupp.sum_single_index Int.cast_zero]
  rcases hor with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp

attribute [local instance] finrank_complexPlane

/-- **The transgression of the first Chern class is not zero.** -/
theorem transgression_chernForm_ne_zero (D : Representation.LoopGroupChernWeil (𝓡 1) Circle) :
    D.transgression 0 chernForm ≠ 0 := by
  intro h0
  let F := EuclideanSpace ℝ (Fin (2 * 0))
  have : Subsingleton F := Module.finrank_zero_iff.1 (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have : CompactSpace F := Finite.compactSpace
  let o : Orientation (𝓡 (2 * 0)) F := .ofModel _ (Module.finBasis ℝ F).orientation
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_sphere_prod o
  obtain ⟨y, hy⟩ := exists_isFundamentalCycle_of_compactSpace o (n := 2 * 0) (by simp)
  have hΘ := isConnection_hopfBundle (M := F) (IM := 𝓡 (2 * 0))
  obtain ⟨Ω, -, hΩ⟩ := FurtherTheory.ChernWeil.exists_baseForm hΘ chernForm
  have h1 := D.chainIntegral_eq 0 chernForm o (.const F idLoop) ((𝓡 3).prod (𝓡 (2 * 0)))
    (hopfBundle F) (isSmooth_hopfBundle F _) _ Ω z y 0 isGluedAlong_hopfBundle hΘ hΩ hz hy
    (by rw [h0, map_zero]; rfl)
  have h2 := chainIntegral_eq_sum_degree isGluedAlong_hopfBundle hΘ hΩ hz hy
  refine sum_ne_zero_of_subsingleton hy (neg_eq_zero.1 (Eq.trans ?_ (h2.symm.trans (h1.trans ?_))))
  · refine congrArg Neg.neg (Finsupp.sum_congr fun σ _ => ?_)
    rw [ContinuousMap.const_apply, idLoop, Circle.degree_id, Int.cast_one, mul_one]
  · exact Finset.sum_eq_zero fun σ _ => mul_zero _

end ComplementaryLemmas.Clutching
