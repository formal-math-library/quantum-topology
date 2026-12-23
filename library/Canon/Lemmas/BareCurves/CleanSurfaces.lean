/-
Surfaces near a clean holomorphic curve.
-/
import Canon.Lemmas.BareCurves.CleanPart
import Canon.Lemmas.FurtherProofs.SkeinCount.SignComp

/-!
# Surfaces near a clean curve

## Main result

* `BareCurves.IsClean.eventually_isClean`: surfaces near a clean holomorphic curve are clean.
-/

open Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- **Surfaces near a clean holomorphic curve** are clean, in all parametrisations. -/
theorem IsClean.eventually_isClean {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
    {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X} {u : BareMap (range i)} (hu : IsClean E u)
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (huJ : u.IsHolomorphic fun _ => J) :
    ∀ᶠ w in nearTangent E u.toFun, ∀ (v : BareMap (range i))
      (e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun →
        v.toFun ∘ e = w → IsClean E v := by
  filter_upwards [eventually_injOn_and_mem_boundary hi hc hJ hσ hu.1 (fun p _ => huJ.2 p) hu.2.2.1
    isClosed_univ hu.2.1.injOn fun p _ hp => not_not.1 fun h =>
      hu.2.2.2 p ((𝓡∂ 2).compl_boundary.le h) hp]
  rintro _ h v e hv rfl
  obtain ⟨h1, h2, h3⟩ := h (hv.comp e.contMDiff) fun p hp =>
    v.mapsTo_boundary ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp)
  refine ⟨hv, fun x y hxy => ?_, e.surjective.forall.2 fun a => ?_,
    e.surjective.forall.2 fun a ha haL => ?_⟩
  · obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    exact congrArg e (h1 trivial trivial hxy)
  · have h4 : Injective (curveDeriv (E := E) (v.toFun ∘ e) a) := h2 a
    rw [curveDeriv_comp] at h4
    exact Injective.of_comp_right (g := surfaceDeriv e a) h4
      (e.mfderivToContinuousLinearEquiv (by simp) a).surjective
  · exact (𝓡∂ 2).compl_boundary.symm.le ((BorderedRiemannSurface.apply_mem_interior_iff e a).1 ha)
      (h3 a trivial haL)

end BareCurves
