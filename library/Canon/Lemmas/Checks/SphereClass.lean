/-
The class of a map of the Riemann sphere by fundamental cycles.
-/
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.LocalCycleConstancy
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.FurtherProofs.SkeinCount.Zeros
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.DiscClass
import Canon.Lemmas.TopManifold.OrientationTransport

/-!
# The class of a sphere

The chain with which `JHolomorphic.sphereClass` is defined, a simplex that runs once over the
Riemann sphere less a constant one, is a fundamental cycle for the complex orientation.  So the
class of a continuous map of the sphere is the image of the fundamental class.

## Main results

* `Checks.SphereClass.isFundamentalCycle_sphereChain`
* `Checks.SphereClass.sphereClass_eq_push_fundamentalCycle`
-/

open AlgebraicTopology JHolomorphic Manifold Metric Module Set SkeinCount
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

universe u

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace Checks.SphereClass

/-- The simplex that runs once over the sphere, less the constant one at infinity. -/
def sphereChain : singularChain (OnePoint ℂ) 2 :=
  Finsupp.single (SingularSimplex.ofMap
    ⟨fun t => discCollapse (discSimplex t), continuous_discCollapse_discSimplex⟩) 1 -
      Finsupp.single (SingularSimplex.ofMap (ContinuousMap.const _ OnePoint.infty)) 1

/-- The chain has no boundary. -/
theorem singularChainBoundary_sphereChain :
    singularChainBoundary (OnePoint ℂ) 2 sphereChain = 0 := by
  rw [sphereChain, map_sub, singularChainBoundary_single_eq_sum_single,
    singularChainBoundary_single_eq_sum_single, sub_eq_zero]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun σ => Finsupp.single σ _) ?_
  rw [SingularSimplex.δ_ofMap, SingularSimplex.δ_ofMap]
  refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => ?_)
  refine if_neg (not_lt.2 (norm_discSimplex_eq_one ⟨i, ?_⟩).ge)
  show stdSimplex.map i.succAbove t i = 0
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun x hx => (Fin.succAbove_ne i x (Finset.mem_filter.1 hx).2).elim

variable {o : Manifold.Orientation 𝓘(ℝ, ℂ) (OnePoint ℂ)}

/-- The plane in the sphere. -/
private def incl : C(ℂ, OnePoint ℂ) := ⟨OnePoint.some, OnePoint.continuous_coe⟩

/-- The derivative of the inclusion of the plane at zero. -/
private theorem hasMFDerivAt_incl :
    HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) incl 0 (ContinuousLinearMap.id ℝ ℂ) := by
  refine ⟨incl.continuous.continuousAt, ?_⟩
  refine ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_).hasFDerivWithinAt
  exact Filter.Eventually.of_forall fun z => chartZero_coe z

/-- The inclusion of the plane preserves the complex orientation at zero. -/
private theorem preservesAt_incl (ho : ∀ x, o.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) :
    planeOrientation.PreservesAt o incl 0 := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos Complex.finrank_real_complex
    Complex.finrank_real_complex Complex.basisOneI Complex.basisOneI rfl (ho _) ?_
  rw [hasMFDerivAt_incl.mfderiv]
  exact zero_lt_one.trans_eq Complex.basisOneI.det_self.symm

/-- **The chain is a fundamental cycle** of the Riemann sphere with its complex orientation. -/
theorem isFundamentalCycle_sphereChain (ho : ∀ x, o.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation) :
    Manifold.IsFundamentalCycle o sphereChain := by
  have h0 : Manifold.IsLocalCycleAt o (singularChainPush 2 incl (Finsupp.single
      (SingularSimplex.ofMap ⟨discSimplex, continuous_discSimplex⟩) 1)) (incl 0) :=
    Manifold.IsLocalCycleAt.push Complex.finrank_real_complex incl
      BoundarylessManifold.isInteriorPoint BoundarylessManifold.isInteriorPoint
      hasMFDerivAt_incl.mdifferentiableAt (preservesAt_incl ho)
      (fun y h => OnePoint.coe_injective h) isLocalCycleAt_discSimplex
  have h1 : HomologousRel ({incl 0}ᶜ : Set (OnePoint ℂ)) (singularChainPush 2 incl (Finsupp.single
      (SingularSimplex.ofMap ⟨discSimplex, continuous_discSimplex⟩) 1)) sphereChain := by
    rw [singularChainPush_single, ← sub_zero (Finsupp.single _ _), sphereChain, sub_eq_add_neg,
      sub_eq_add_neg]
    refine HomologousRel.add ?_ (HomologousRel.neg (HomologousRel.symm (HomologousRel.of_mem
      (single_mem_singularChainsIn_of_forall_mem _ (fun t => ?_) 1))))
    · let H : C(stdSimplex ℝ (Fin 3) × unitInterval, OnePoint ℂ) :=
        ⟨fun p => collapseAt p.2 (discSimplex p.1),
          continuousOn_collapseAt.comp_continuous
            ((continuous_subtype_val.comp continuous_snd).prodMk
              (continuous_discSimplex.comp continuous_fst))
            fun p => ⟨p.2.2, discSimplex_mem_closedBall _⟩⟩
      refine Manifold.homologousRel_single_ofMap_of_homotopy {incl 0}ᶜ H (fun t ht s h => ?_)
        (σ₀ := incl.comp ⟨discSimplex, continuous_discSimplex⟩) (fun t => (collapseAt_zero _).symm)
        fun t => (collapseAt_one _).symm
      rcases collapseAt_of_norm_eq_one s.2.1 (norm_discSimplex_eq_one ht) with h' | ⟨w, hw, h'⟩
      · exact OnePoint.infty_ne_coe _ (h'.symm.trans h)
      · rw [OnePoint.coe_injective (h'.symm.trans h), norm_zero] at hw
        exact absurd hw (by norm_num)
    · exact OnePoint.infty_ne_coe _
  refine ⟨Complex.finrank_real_complex, ?_, fun x _ => ?_⟩
  · rw [singularChainBoundary_sphereChain]
    exact Submodule.zero_mem _
  · refine Manifold.IsLocalCycleAt.of_isPreconnected Complex.finrank_real_complex isOpen_univ
      isPreconnected_univ (fun x _ => BoundarylessManifold.isInteriorPoint) ?_ (mem_univ (incl 0))
      (mem_univ x) (h0.of_homologousRel h1)
    rw [singularChainBoundary_sphereChain]
    exact Submodule.zero_mem _

variable {M : Type u} [TopologicalSpace M]

/-- **The class of a sphere is the image of the fundamental class.** For the complex orientation of
the Riemann sphere, that of the frames `(1, i)`, and any fundamental cycle `z` of it, the class of a
continuous map `v` of the sphere is that of the cycle `v_* z`. -/
theorem sphereClass_eq_push_fundamentalCycle (ho : ∀ x, o.toFun x =
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {z : singularChain (OnePoint ℂ) 2} (hz : Manifold.IsFundamentalCycle o z)
    (v : C(OnePoint ℂ, M)) :
    sphereClass v = relChainClass (∅ : Set M) 2 (singularChainTransport v 2 z) := by
  obtain ⟨w, hw⟩ := (isFundamentalCycle_sphereChain ho).exists_boundary_eq_sub hz
  have h : HomologousRel (∅ : Set (OnePoint ℂ)) sphereChain z :=
    ⟨w, 0, Submodule.zero_mem _, by rw [hw, sub_zero]⟩
  rw [← relChainClass_eq_of_homologousRel (n := 2) ?_ (h.transport (f := v) (mapsTo_empty _ _))]
  · have hv : Continuous fun t => v (discCollapse (discSimplex t)) :=
      v.continuous.comp continuous_discCollapse_discSimplex
    refine (dif_pos hv).trans (congrArg (cycleClass ℤ _ 2) ?_)
    rw [sphereChain, map_sub, map_sub, map_sub, singularChainTransport, Finsupp.lmapDomain_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
      toRelativeChain_single, toRelativeChain_single, one_smul, one_smul]
    rfl
  · rw [singularChainBoundary_transport, singularChainBoundary_sphereChain, map_zero]
    exact Submodule.zero_mem _

end Checks.SphereClass
