/-
Closed hyperbolic 3-manifolds by metrics and by quotients of hyperbolic space.
-/
import Canon.Lemmas.Hyperbolic.StructureHausdorff
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Riemannian.Geometrisation.HyperbolicQuotient

/-!
# Closed hyperbolic 3-manifolds: metrics and quotients

A closed 3-manifold is hyperbolic when it has a complete Riemannian metric of constant sectional
curvature `-1`. This is the same as being homeomorphic to the orbit space of a free and properly
discontinuous group of isometries of hyperbolic 3-space.

* `Hyperbolic.CompleteStructure.exists_chartedSpace`: the orbit space is a smooth manifold on
  which the projection of hyperbolic space is a local diffeomorphism.
* `Hyperbolic.nonempty_completeStructure_iff_exists_metric`: the two forms of the definition.
-/

open Function Set Filter
open scoped Topology Manifold ContDiff

noncomputable section

namespace Hyperbolic

variable {N : Type*} [TopologicalSpace N]

/-- A space with a complete hyperbolic structure is a smooth 3-manifold for which the projection
of hyperbolic space is a local diffeomorphism. -/
theorem CompleteStructure.exists_chartedSpace (S : CompleteStructure N) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N),
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (S.proj ∘ upperHalfSpacePoint) := by
  have hl : IsLocalHomeomorph (S.proj ∘ upperHalfSpacePoint) :=
    S.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.comp
      upperHalfSpacePoint.isLocalHomeomorph
  have hs : Surjective (S.proj ∘ upperHalfSpacePoint) :=
    (S.homeomorph.symm.surjective.comp Quotient.mk_surjective).comp upperHalfSpacePoint.surjective
  have ht : Manifold.HasContMDiffTransitions (𝓡 3) ∞ (S.proj ∘ upperHalfSpacePoint) := by
    intro a b hab
    obtain ⟨γ, hγ⟩ : ∃ γ : S.Γ, γ.1 (upperHalfSpacePoint a) = upperHalfSpacePoint b :=
      MulAction.mem_orbit_iff.1 (Quotient.exact (S.homeomorph.symm.injective hab.symm))
    obtain ⟨F, hF, hFc, -⟩ := isModel_upperHalfSpaceCoord.exists_contDiff_apply γ.1
    have hFp : ∀ z, upperHalfSpacePoint (F z) = γ.1 (upperHalfSpacePoint z) := fun z => by
      have := hFc (upperHalfSpacePoint z)
      rw [upperHalfSpaceCoord_point] at this
      rw [this, upperHalfSpacePoint_coord]
    exact ⟨F, hF.contMDiff.contMDiffAt, upperHalfSpacePoint.injective ((hFp a).trans hγ),
      .of_forall fun z => congrArg S.homeomorph.symm (by
        rw [hFp]
        exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨γ, rfl⟩))⟩
  exact ⟨hl.chartedSpace hs, Manifold.isManifold_chartedSpace hl hs ht,
    Manifold.isLocalDiffeomorph_chartedSpace hl hs ht⟩

/-- **Closed hyperbolic 3-manifolds.** A compact connected space is the orbit space of a free and
properly discontinuous group of isometries of hyperbolic 3-space if and only if it is a smooth
Hausdorff 3-manifold with a complete metric of constant sectional curvature `-1`. -/
theorem nonempty_completeStructure_iff_exists_metric [CompactSpace N] [ConnectedSpace N] :
    Nonempty (CompleteStructure N) ↔
      T2Space N ∧ ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
        (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
          (fun x : N => TangentSpace (𝓡 3) x)),
        Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1) := by
  refine ⟨fun ⟨S⟩ => ?_, fun ⟨_, _, _, hg⟩ => ?_⟩
  · obtain ⟨_, _, h⟩ := S.exists_chartedSpace
    have := S.t2Space_and_secondCountableTopology.1
    exact ⟨this, _, _, CompleteStructure.exists_smooth_iff_of_compactSpace.1 ⟨S, h⟩⟩
  · exact (CompleteStructure.exists_smooth_iff_of_compactSpace.2 hg).nonempty

end Hyperbolic

end
