/-
Oriented homology spheres over any model as oriented homology spheres of the other part of the library.
-/
import Canon.Bridge.Proofs.Manifold.HomologySphereBundled
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# Integral homology spheres over any model and in any universe

An oriented smooth 3-manifold that is an integral homology sphere, charted over the half-space or
over any other model, is diffeomorphic, preserving orientation, to an oriented homology sphere of
the other part of the library.

## Main results

* `Manifold3.IsIntegralHomologySphere.of_homeomorph_model`: the notion passes along homeomorphisms,
  between models and between universes.
* `Manifold.Orientation.exists_orientedHomologySphere_other`: the copy in the other part of the library.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

universe u v

namespace Manifold3

/-- Being an integral homology sphere passes along a homeomorphism to a manifold without
boundary of dimension three over any model and in any universe. -/
theorem IsIntegralHomologySphere.of_homeomorph_model {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type u}
    [TopologicalSpace M] [ChartedSpace H M] (h : IsIntegralHomologySphere I M)
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {N : Type v} [TopologicalSpace N] [ChartedSpace H' N]
    [BoundarylessManifold J N] (hE' : finrank ℝ E' = 3) (e : M ≃ₜ N) :
    IsIntegralHomologySphere J N := by
  obtain ⟨-, h2, hc, -, hcon, hs⟩ := h
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  have hNc : ConnectedSpace N := connectedSpace_iff_univ.2 (by
    simpa [e.surjective.range_eq] using isConnected_range e.continuous)
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners J N
  obtain ⟨x⟩ := hcon.toNonempty
  have hx : Subsingleton (Abelianization (FundamentalGroup M x)) :=
    (_root_.Hurewicz.subsingleton_homology_one_iff (B₀ := ModuleCat.of ℤ (ULift.{u} ℤ))
      ULift.moduleEquiv x).1 hs
  refine ⟨hE', e.t2Space, e.compactSpace, inferInstance, hNc,
    (_root_.Hurewicz.subsingleton_homology_one_iff (B₀ := ModuleCat.of ℤ (ULift.{v} ℤ))
      ULift.moduleEquiv (e x)).2 ?_⟩
  exact (MulEquiv.ofBijective _
    (FundamentalGroup.map_homeomorph_bijective e x)).abelianizationCongr.symm.toEquiv.subsingleton

end Manifold3

namespace Manifold

/-- An oriented smooth integral homology sphere over any model and in any universe is
diffeomorphic, preserving orientation, to an oriented homology sphere of the other part of the library. -/
theorem Orientation.exists_orientedHomologySphere_other {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] (o : Orientation I M) (hM : Manifold3.IsIntegralHomologySphere I M) :
    ∃ (T : Canon.OrientedHomologySphere) (Φ : M ≃ₘ^∞⟮I, 𝓡 3⟯ T.carrier),
      o.Preserves (Orientation.ofOther T.orientation) Φ := by
  have := hM.2.1
  have := hM.2.2.1
  have := hM.2.2.2.1
  obtain ⟨T, Φ, hΦ⟩ := o.exists_closedOrientedManifold_other hM.1
  exact ⟨Canon.OrientedHomologySphere.ofBundled (BordismB.ClosedOrientedManifold.ofOther T)
    (hM.of_homeomorph_model (by simp) Φ.toHomeomorph), Φ, hΦ⟩

end Manifold
