import Canon.Bridge.Proofs.Manifold.OrientedHomeomorph
import Canon.Bridge.Proofs.Surgery.HalfSpaceModel
import Canon.Lemmas.Kirby.SurgeryOriented
import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt.Sides
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# The result of surgery up to orientation-preserving homeomorphism

Two results of surgery on one framed link are related by a homeomorphism that is smooth and
preserves orientation on an open set; as they are connected it preserves orientation everywhere.
This is proved over `ℝ³` and carried to manifolds without boundary over the half-space, the form
of the surgery theorems.
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Kirby

variable {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M'] {o' : Manifold.Orientation (𝓡 3) M'}

/-- Two results of surgery on the same framed link are orientation-preservingly homeomorphic, in
the sense of local degrees. -/
theorem IsSurgery.areOrientedHomeomorphic (h : IsSurgery L M o) (h' : IsSurgery L M' o') :
    Canon.AreOrientedHomeomorphic o.toOther o'.toOther := by
  have := h.connectedSpace
  obtain ⟨e, U, hU, ⟨x, hx⟩, hsm, hpr⟩ := h.exists_homeomorph_contMDiffOn_preservesAt h'
  refine ⟨e, (Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation isOpen_univ
    (Set.mem_univ x) e.continuous.continuousOn e.injective.injOn
    ((hsm.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
    ((o.preservesAt_iff_other o' e x).1 (hpr x hx))).isTopologicallyOrientationPreserving
    e.continuous e.injective⟩

/-- Two results of surgery on the same framed link are related by an orientation-preserving
homeomorphism. -/
theorem IsSurgery.exists_homeomorphPreserves (h : IsSurgery L M o) (h' : IsSurgery L M' o') :
    ∃ f : M ≃ₜ M', o.HomeomorphPreserves o' f := by
  obtain ⟨f, hf⟩ := h.areOrientedHomeomorphic h'
  exact ⟨f, (o.homeomorphPreserves_toOther_iff o' f).1 hf⟩

section HalfSpace

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [BoundarylessManifold (𝓡∂ 3) N] [IsManifold (𝓡∂ 3) ∞ N] {p : Manifold.Orientation (𝓡∂ 3) N}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace (EuclideanHalfSpace 3) N']
  [BoundarylessManifold (𝓡∂ 3) N'] [IsManifold (𝓡∂ 3) ∞ N'] {p' : Manifold.Orientation (𝓡∂ 3) N'}

/-- A result of surgery over the half-space is one over `ℝ³`. -/
theorem IsSurgery.overEuclidean (h : IsSurgery L N p) :
    IsSurgery L (Manifold.OverEuclidean 3 N) (Manifold.OverEuclidean.orientation 3 p) :=
  h.of_diffeomorphic ⟨Manifold.OverEuclidean.diffeomorph 3 N ∞,
    Manifold.ModelChange.preserves_equiv (Manifold.contMDiffOn_halfSpaceInterior 3 1)
      (Manifold.contMDiffOn_halfSpaceInterior_symm 3 1) p⟩

/-- Two results of surgery on the same framed link over the half-space are related by an
orientation-preserving homeomorphism. -/
theorem IsSurgery.exists_homeomorphPreserves_halfSpace (h : IsSurgery L N p)
    (h' : IsSurgery L N' p') : ∃ f : N ≃ₜ N', p.HomeomorphPreserves p' f := by
  obtain ⟨f, hf⟩ := h.overEuclidean.exists_homeomorphPreserves h'.overEuclidean
  let f' : N ≃ₜ N' := ((Manifold.ModelChange.homeomorph _ N _).trans f).trans
    (Manifold.ModelChange.homeomorph _ N' _).symm
  exact ⟨f', (Manifold.OverEuclidean.homeomorphPreserves_iff (h := f') (h' := f)
    fun _ => rfl).1 hf⟩

end HalfSpace

end Kirby
