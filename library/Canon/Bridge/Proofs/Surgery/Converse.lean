import Canon.Bridge.Proofs.Surgery.Framing
import Canon.Bridge.Proofs.Surgery.Gluing
import Canon.Bridge.Proofs.Surgery.Presentation
import Canon.Lemmas.Kirby.SurgeryIsotopy
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence

/-!
# Surgery on framed links and surgery presentations

A manifold presented by a framed link `F` of period one is the result of surgery on the
integer-framed link `Knot.IntFramedLink.ofPeriodOne F e` in the sphere. Conversely, as every
framed link of the sphere is isotopic to one of these, every one has a result of surgery, and all
its results of surgery are orientation-preservingly homeomorphic to presented manifolds.

## Main results

* `Knot.IntFramedLink.IsotopicB.symm`.
* `Canon.SpatialFramedLink.IsSurgeryPresentation.isSurgery_ofPeriodOne`.
* `Kirby.exists_isSurgery_and_isSurgeryPresentation`.
* `Kirby.IsSurgery.exists_presented_areOrientedHomeomorphic`.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Real

namespace Knot.IntFramedLink

variable {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [Fact (IsSphereOrSpace I M)] {m n : ℕ}

/-- Isotopy of unordered unoriented framed links is symmetric. -/
theorem IsotopicB.symm {L : IntFramedLink I M m} {L' : IntFramedLink I M n}
    (h : L.IsotopicB L') : L'.IsotopicB L := by
  obtain ⟨e, ε, hiso, hfr⟩ := h
  refine ⟨e.symm, fun k => ε (e.symm k), ?_,
    fun k => by rw [hfr (e.symm k), e.apply_symm_apply]⟩
  have h1 := (hiso.symm.sublink e.symm.toEmbedding).reorient fun k => ε (e.symm k)
  convert h1 using 1
  ext k t
  simp [Link.flip_flip]

end Knot.IntFramedLink

namespace Canon.SpatialFramedLink

/-- A manifold presented by a framed link is the result of surgery on its integer-framed link in
the sphere. -/
theorem IsSurgeryPresentation.isSurgery_ofPeriodOne {n : ℕ} {F : SpatialFramedLink} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] {o : ManifoldOrientation (𝓡 3) M} (h : F.IsSurgeryPresentation o)
    (e : Fin n ≃ Fin F.numComponents) :
    Kirby.IsSurgery (Knot.IntFramedLink.ofPeriodOne F e).toSphere M
      (Manifold.Orientation.ofOther o) := by
  obtain ⟨G, hG, hI⟩ := h
  exact Kirby.IsSurgery.of_isotopicB (Kirby.isSurgery_of_isIntegralSurgery hI (Equiv.refl _))
    ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere e (Equiv.refl _)).1 hG).symm

end Canon.SpatialFramedLink

namespace Kirby

variable {n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F : Canon.SpatialFramedLink} {e : Fin n ≃ Fin F.numComponents}

/-- A framed link of the sphere isotopic to that of a framed link of period one has a result of
surgery that this link presents. -/
theorem exists_isSurgery_and_isSurgeryPresentation
    (hL : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere) :
    ∃ N : Canon.ClosedOrientedManifold 3, F.IsSurgeryPresentation N.orientation ∧
      IsSurgery L N.carrier (Manifold.Orientation.ofOther N.orientation) := by
  obtain ⟨N, hN⟩ := F.exists_isSurgeryPresentation
  exact ⟨N, hN, IsSurgery.of_isotopicB (hN.isSurgery_ofPeriodOne e) hL.symm⟩

/-- A result of surgery on a framed link of the sphere isotopic to that of a framed link of
period one is orientation-preservingly homeomorphic to every manifold this link presents. -/
theorem IsSurgery.areOrientedHomeomorphic_of_isSurgeryPresentation {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (h : IsSurgery L M o) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    {o' : Canon.ManifoldOrientation (𝓡 3) N} (h' : F.IsSurgeryPresentation o')
    (hL : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F e).toSphere) :
    Canon.AreOrientedHomeomorphic o.toOther o' :=
  (IsSurgery.of_isotopicB h hL).areOrientedHomeomorphic (h'.isSurgery_ofPeriodOne e)

/-- Every result of surgery on a framed link of the sphere is orientation-preservingly
homeomorphic to a manifold presented by a framed link of period one. -/
theorem IsSurgery.exists_presented_areOrientedHomeomorphic {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (h : IsSurgery L M o) :
    ∃ (F : Canon.SpatialFramedLink) (N : Canon.ClosedOrientedManifold 3),
      F.IsSurgeryPresentation N.orientation ∧
      Canon.AreOrientedHomeomorphic o.toOther N.orientation := by
  obtain ⟨F, e, hL⟩ := L.exists_isotopicB_ofPeriodOne
  obtain ⟨N, hN⟩ := F.exists_isSurgeryPresentation
  exact ⟨F, N, hN, h.areOrientedHomeomorphic_of_isSurgeryPresentation hN hL⟩

end Kirby
