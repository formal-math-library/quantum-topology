import Canon.Bridge.Proofs.Manifold.HomologySphereModel
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Kirby.Admissible
import Canon.Other.Proofs.Lemmas.Manifold.Casson.DiagonalPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Diffeomorph

/-!
# Homology spheres as surgeries on admissible framed links

The older part of the library proves that every oriented homology sphere is surgery on a link with diagonal
unit linking matrix. Here this is read as `DehnSurgery.IsAdmissible` and `Kirby.IsSurgery`, for
manifolds over any model and in any universe. Two results of surgery on one framed link are
diffeomorphic, preserving orientation, as homeomorphic smooth 3-manifolds are.

## Main results

* `Export.exists_isAdmissible_isSurgery`;
* `Export.diffeomorphic_of_isSurgery`.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace Export

/-- An oriented smooth integral homology sphere is surgery on an algebraically split framed link
of the sphere with framings `±1`. -/
theorem exists_isAdmissible_isSurgery {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M) (hM : Manifold3.IsIntegralHomologySphere I M) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      DehnSurgery.IsAdmissible L ∧ Kirby.IsSurgery L M o := by
  have := FiniteDimensional.of_finrank_eq_succ hM.1
  obtain ⟨T, Φ, hΦ⟩ := o.exists_orientedHomologySphere_other hM
  obtain ⟨K, f, hlk, hf, hK⟩ :=
    Canon.OrientedHomologySphere.exists_splitLink_integralSurgery T
  refine ⟨K.numComponents,
    ⟨(Knot.Link.ofPeriodOne K (Equiv.refl _)).toSphere, fun i => f (Equiv.refl _ i)⟩, ⟨?_, ?_⟩,
    (Kirby.isSurgery_of_isIntegralSurgery hK (Equiv.refl _)).of_diffeomorphic
      ⟨Φ.symm, hΦ.diffeomorph_symm⟩⟩
  · intro i j hij
    rw [Knot.Link.sphereLinkingNumber_toSphere_ofPeriodOne K (Equiv.refl _) hij]
    exact hlk _ _ _
  · exact fun i => Int.isUnit_iff.1 (hf i)

/-- Two results of surgery on one framed link are diffeomorphic, preserving orientation. -/
theorem diffeomorphic_of_isSurgery {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'}
    (h : Kirby.IsSurgery L M o) (h' : Kirby.IsSurgery L M' o') : o.Diffeomorphic o' := by
  have := h.connectedSpace
  have := h'.connectedSpace
  obtain ⟨g, hg⟩ := h.areOrientedHomeomorphic h'
  obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_homeomorph _ _ g hg
  exact ⟨Φ, (o.preserves_toOther_iff o' Φ).1 hΦ⟩

end Export

end
